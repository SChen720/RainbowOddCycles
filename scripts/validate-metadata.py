#!/usr/bin/env python3
"""Validate using the pinned official v0.4 schema; never accept blank provenance."""
from pathlib import Path
import json, sys
import yaml
from jsonschema import Draft7Validator
ROOT=Path(__file__).resolve().parents[1]
schema=json.loads((ROOT/'verification/policy/formalization-v0.4.schema.json').read_text())
Draft7Validator.check_schema(schema)
data=yaml.safe_load((ROOT/'formalization.yaml').read_text())
errors=sorted(Draft7Validator(schema).iter_errors(data),key=lambda e:list(map(str,e.path)))
for e in errors: print('SCHEMA ERROR: '+'.'.join(map(str,e.path))+': '+e.message)
policy=[]
if not data['project'].get('responsible_maintainers'):policy.append('No confirmed responsible human maintainer.')
if 'PENDING AUTHOR CONFIRMATION' in (ROOT/'LICENSE').read_text():policy.append('No authorized SPDX license / license text.')
for e in policy:print('POLICY BLOCKER: '+e)
result={'schema':'v0.4','schema_errors':[{'path':list(e.path),'message':e.message} for e in errors],'policy_blockers':policy,'exit_code':int(bool(errors or policy))}
(ROOT/'verification/metadata-result.json').write_text(json.dumps(result,indent=2)+'\n')
if not errors:print('Official JSON Schema: PASS')
sys.exit(result['exit_code'])
