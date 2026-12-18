"""Check the generic deployment reports and inventory exactly one video ELF."""
import hashlib
import json
from pathlib import Path
import sys


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def main(original, image, report, windows, items):
    directory = image.parent
    data = json.loads(report.read_text())
    zones = [window.split(':') for window in windows]
    layout = data['in_place']
    require(layout['theorem'] == 'RelCheck.in_place' and layout.get('axioms'),
            'missing layout proof or audit')
    left, right = digest(original), digest(image)
    require(data['images']['left']['sha256'] == left and data['images']['right']['sha256'] == right,
            'layout proof names different files')
    experimental = len(zones) == 22
    diagnostics = []
    if experimental:
        require(data['status'] == 'layout-checked' and layout['zone'] == zones and len(items) == 15,
                'wrong experimental layout')
        for i, (start, size, candidate) in enumerate(zip(items[::3], items[1::3], items[2::3])):
            window = [hex(int(start, 0)), hex(int(start, 0) + int(size, 0))]
            require(window == zones[17 + i], 'unexpected experimental edit')
            prefix = directory / f'edit-{i}'
            rc = int(prefix.with_suffix('.exit').read_text())
            attempt = json.loads(prefix.with_suffix('.json').read_text())
            binding = dict(left=left, right=digest(prefix.with_suffix('.so')))
            if rc == 0:
                require(attempt.get('status') == 'function-proved'
                        and attempt.get('theorem') == 'RelCheck.contextual_equiv'
                        and attempt.get('entry_and_live_out_verified') is True
                        and attempt.get('elf_binding') == binding,
                        'unexpected checker success for isolated edit')
            diagnostics.append(dict(candidate=Path(candidate).name, window=window, exit_code=rc,
                                    status=attempt.get('status'), isolated_sha256=binding['right']))
    else:
        records = data['functions']
        require(data['status'] in ('region-proved', 'verified-l2') and len(zones) == len(items) == 17
                and [r['function'] for r in records] == items
                and [r['region'] for r in records] == layout['zone']
                and all(r['theorem'] == 'RelCheck.deployed_equiv' and r['status'] == 'verified-l2'
                        for r in records), 'missing linked L2 region')
        for edit, covered in zip(zones, layout['zone']):
            require(int(covered[0], 0) <= int(edit[0], 0) < int(edit[1], 0) <= int(covered[1], 0),
                    'edit outside the linked proof')
    manifest = dict(status='artifact-checked', image=image.name, sha256=right,
                    original_sha256=left, layout_report=report.name, layout_sha256=digest(report),
                    windows=zones, layout_regions=layout['zone'], isolated_replays=diagnostics,
                    linked_regions=0 if experimental else 17,
                    artifact_classification='experimental-only' if experimental else 'linked-l2',
                    semantic_composition_verified=False, fixed_contract_verifications=0,
                    redistribution_verified=False, optimization_verified=False)
    (directory / 'manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')


if __name__ == '__main__':
    split = sys.argv.index('--', 4)
    main(*map(Path, sys.argv[1:4]), sys.argv[4:split], sys.argv[split + 1:])
