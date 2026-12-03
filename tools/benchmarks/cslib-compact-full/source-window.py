import argparse
import json
from pathlib import Path

parser = argparse.ArgumentParser(description="Find source declarations in an NDJSON ordinal range.")
parser.add_argument("input", type=Path)
parser.add_argument("first", type=int)
parser.add_argument("last", type=int)
args = parser.parse_args()
source, first, last = args.input, args.first, args.last
if not 1 <= first <= last:
    parser.error("expected 1 <= first <= last")
declarations = (b'{"def":', b'{"thm":', b'{"opaque":', b'{"axiom":', b'{"inductive":', b'{"quot":')
names = {0: ""}
previous = 0
ordinal = 0
print("source_ordinal\texport_line\tpreceding_records\tkind\tname")
with source.open("rb") as stream:
    for line_no, line in enumerate(stream, 1):
        if line.startswith(b'{"in":'):
            record = json.loads(line)
            if "str" in record:
                segment, label = record["str"], "str"
            else:
                segment, label = record["num"], "i"
            prefix = names[segment["pre"]]
            names[record["in"]] = f'{prefix}{"." if prefix else ""}{segment[label]}'
        elif line.startswith(declarations):
            ordinal += 1
            if ordinal >= first:
                tag, record = json.loads(line).popitem()
                name = names.get(record.get("name"), tag) if isinstance(record, dict) else tag
                print(f"{ordinal}\t{line_no}\t{line_no - previous - 1}\t{tag}\t{name}")
                if ordinal == last:
                    break
            previous = line_no
if ordinal != last:
    raise ValueError(f"Only {ordinal:,} source declarations available")
