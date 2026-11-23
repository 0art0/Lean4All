#!/usr/bin/env python3
"""Emit a matched lean4export driver for original timed-out proof declarations."""
from pathlib import Path
import json

records = json.loads(Path(__file__).with_name('classification.json').read_text())['declarations']
names = list(dict.fromkeys(row['source_name'] for row in records))
assert len(names) == 22

def lean_name(encoded):
    result = 'Name.anonymous'
    for component in json.loads(encoded):
        if isinstance(component, str):
            result = f'(Name.str {result} {json.dumps(component, ensure_ascii=False)})'
        elif isinstance(component, int) and component >= 0:
            result = f'(Name.num {result} {component})'
        else:
            raise ValueError(component)
    return result

print('import Export\nopen Lean\ndef main : IO Unit := do\n  initSearchPath (← findSysroot)\n  let env ← importModules #[{ module := `Cslib }] {} 0\n  let targets : List Name := [')
print(',\n'.join('    ' + lean_name(name) for name in names))
print('  ]\n  for name in targets do\n    unless (env.find? name).isSome do\n      throw <| IO.userError s!"Missing original declaration: {name}"\n  M.run env do\n    initState env\n    dumpMetadata\n    for name in targets do dumpConstant name')
