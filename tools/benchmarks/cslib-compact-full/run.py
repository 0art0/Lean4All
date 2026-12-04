import argparse
from datetime import datetime, timezone
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import time


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def read_memory(pid_file):
    try:
        pid = pid_file.read_text().strip()
        status = Path("/proc", pid, "status").read_text()
    except FileNotFoundError:
        return {}
    return dict(re.findall(r"^(VmRSS|VmHWM|RssAnon|RssFile):\s+(\d+)", status, re.M))


def main():
    parser = argparse.ArgumentParser(description="Run the native Template-first CSLib checker.")
    parser.add_argument("checker", type=Path)
    parser.add_argument("input", type=Path)
    parser.add_argument("output", type=Path, help="A new directory for the run artifacts.")
    parser.add_argument("--sample", action="store_true", help="Collect 10 ms CPU samples on Linux x86-64.")
    args = parser.parse_args()
    checker, source, root = (path.resolve() for path in (args.checker, args.input, args.output))
    if not os.access(checker, os.X_OK) or not checker.is_file():
        parser.error(f"not an executable file: {checker}")
    if not source.is_file():
        parser.error(f"not an NDJSON file: {source}")
    root.mkdir()

    binary = root / "fast_checker"
    shutil.copy2(checker, binary)
    (root / "checker.sha256").write_text(f"{digest(binary)}  {binary}\n")
    (root / "input.sha256").write_text(f"{digest(source)}  {source}\n")
    experiment = {
        key: os.environ[key]
        for key in (
            "CSLIB_MARK_ANNOTATION",
            "CSLIB_SKIP_ANNOTATION",
            "CSLIB_RELEVANCE",
            "CSLIB_RELEVANCE_STATS",
            "CSLIB_TRANSFORM",
            "CSLIB_LOOKUP",
        )
        if key in os.environ
    }
    (root / "config").write_text(
        f"OCAMLRUNPARAM=o=120\n--lean --template-first\nsample_10ms={args.sample}\n"
        + "".join(f"{key}={value}\n" for key, value in experiment.items())
    )
    env = {
        "PATH": os.environ["PATH"],
        "OCAMLRUNPARAM": "o=120",
        "ROCQ4ALL_PROGRESS_FILE": str(root / "cslib_full.progress.jsonl"),
        "ROCQ4ALL_FAST_LOG": str(root / "cslib_full.constants.tsv"),
        **experiment,
    }
    command = [str(binary), "--lean", "--template-first", str(source)]
    if args.sample:
        sampler = root / "sample.so"
        subprocess.run(["cc", "-O2", "-fPIC", "-shared", "-o", str(sampler),
                        str(Path(__file__).with_name("sample.c"))], check=True)
        command = ["env", f"LD_PRELOAD={sampler}", f"SAMPLE_IP_FILE={root / 'samples.bin'}",
                   f"SAMPLE_MAP_FILE={root / 'samples.maps'}", *command]

    pid_file = root / "cslib_full.pid"
    log = root / "cslib_full.log"
    verdict = root / "cslib_full.verdict"
    (root / "cslib_full.started").write_text(datetime.now(timezone.utc).isoformat() + "\n")
    start = time.monotonic()
    with verdict.open("wb") as stdout, log.open("wb") as stderr, (root / "rss.tsv").open("w", buffering=1) as rss:
        process = subprocess.Popen(
            ["/usr/bin/time", "-v", "-o", str(root / "cslib_full.time"),
             "/bin/sh", "-c", 'printf "%s\\n" "$$" > "$1"; shift; exec "$@"', "checker",
             str(pid_file), *command],
            env=env, stdout=stdout, stderr=stderr,
        )
        rss.write("elapsed_seconds\tphase\trss_kib\thwm_kib\tanonymous_kib\tfile_kib\n")
        while process.poll() is None:
            memory = read_memory(pid_file)
            if memory:
                phases = re.findall(r"^template-first (\S+)", log.read_text(errors="replace"), re.M)
                phase = phases[-1] if phases else "parsing"
                readings = "\t".join(memory.get(key, "") for key in ("VmRSS", "VmHWM", "RssAnon", "RssFile"))
                rss.write(f"{time.monotonic() - start:.2f}\t{phase}\t{readings}\n")
            try:
                process.wait(timeout=20)
            except subprocess.TimeoutExpired:
                continue
    (root / "cslib_full.exit").write_text(f"{process.returncode}\n")
    return process.returncode


if __name__ == "__main__":
    raise SystemExit(main())
