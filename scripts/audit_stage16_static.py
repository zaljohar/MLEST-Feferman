#!/usr/bin/env python3
"""Static checks only. NOT Lean elaboration or kernel verification."""
import re
from pathlib import Path

root = Path(__file__).resolve().parents[1]
files = [
  'ChangeOfSiteSliceEquivalence',
  'ChangeOfSiteMatchingTransport',
  'ChangeOfSiteMatchingReverse',
  'ChangeOfSiteSheafIso',
  'ChangeOfSiteSheafEquivalence',
]
required = {
 'ChangeOfSiteSliceEquivalence': ['representedPresheafSliceEquivalence', 'total_fiber_triangle'],
 'ChangeOfSiteMatchingTransport': ['sheaf_total_of_sheaf'],
 'ChangeOfSiteMatchingReverse': ['sheaf_element_of_sheaf_total', 'represented_sheaf_condition_iff'],
 'ChangeOfSiteSheafIso': ['represented_sheaf_iso_iff'],
 'ChangeOfSiteSheafEquivalence': [
   'sheafTotalFunctor', 'sheafFiberFunctor', 'sheafUnitNatIso',
   'sheafCounitNatIso', 'sheaf_triangle', 'representedSheafSliceEquivalenceAt',
 ],
}
count = 0
for name in files:
    p = root/'MLEST'/'HUInfinity'/f'{name}.lean'
    text = p.read_text()
    # Exclude ordinary comments from a minimal forbidden-term check.
    no_block_comments = re.sub(r'/\-.*?\-/', '', text, flags=re.S)
    actual = '\n'.join(line.split('--')[0] for line in no_block_comments.splitlines())
    assert not re.search(r'(?m)^\s*(?:sorry|admit|axiom)\b', actual), p
    for decl in required[name]:
       assert re.search(r'(?m)^\s*(?:theorem|noncomputable\s+def|def)\s+'+decl+r'\b', text), (p,decl)
    for import_name in re.findall(r'(?m)^import\s+(\S+)', text):
       if import_name.startswith('MLEST.'):
           assert (root/(import_name.replace('.','/')+'.lean')).is_file(), (p,import_name)
    assert text.count('namespace MLEST.HUInfinity.ChangeOfSite') == text.count('end MLEST.HUInfinity.ChangeOfSite')
    declarations=len(re.findall(r'(?m)^\s*(?:theorem|noncomputable\s+def|def|abbrev|structure)\s+\w+',text))
    print(f'PASS: {name}: {len(text.splitlines())} lines, {declarations} declarations')
    count += declarations
assert (root/'AuditChangeOfSiteStage16.lean').is_file()
print(f'PASS: {count} top-level declarations across five core files; imports and omissions checked.')
print('NOT CHECKED: Lean syntax, elaboration, kernel, mathlib API, typeclass resolution.')
