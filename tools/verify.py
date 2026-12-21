"""Verify the catalog and all release bytes offline without executing research code."""
import hashlib
import json
import re
import sys
import zipfile
from datetime import date
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def files(root):
    for p in root.rglob('*'):
        require(not p.is_symlink(), f'Symbolic link in release tree: {p}')
        if p.is_file():
            yield p.relative_to(root).as_posix()


def checksums(path):
    result = {}
    for line in path.read_text(encoding='utf8').splitlines():
        digest, name = line.split('  ', 1)
        require(name not in result and re.fullmatch(r'[A-Za-z0-9_.-]+', name), path)
        result[name] = digest
    return result


def check_proofs(bundle, path, toolchain):
    with zipfile.ZipFile(bundle) as archive:
        names = archive.namelist()
        require(len(names) == len(set(names)), f'Duplicate archive entry in {bundle}')
        expected = {'lean/' + name for name in files(path)}
        require(set(names) == expected, f'Proof inventory differs from {bundle}')
        for name in names:
            require(re.fullmatch(r'lean/([A-Za-z0-9_]+\.lean|build\.sh|sources\.sha256|lean-toolchain)', name), name)
            require(archive.read(name) == (path / Path(name).name).read_bytes(), name)
    require((path / 'lean-toolchain').read_text().strip() == toolchain, path)
    sources = {p.name: sha(p.read_bytes()) for p in path.glob('*.lean')}
    require(sources and sources == checksums(path / 'sources.sha256'), path)


def verify(root=ROOT):
    inventory = {}
    for folder in ['proofs', 'releases']:
        base = root / folder
        require(base.is_dir() and not base.is_symlink(), base)
        inventory[folder] = {base / name for name in files(base)}
    catalog = json.loads((root / 'catalog.json').read_bytes())
    require(catalog['schema'] == 'hopper-math.catalog.v1' and catalog['releases'], 'Unknown or empty catalog')
    expected = set()
    proofs = set()
    for release in catalog['releases']:
        version = release['version']
        require(type(version) is int and version > 0, 'Invalid revision')
        suffix = f"{date.fromisoformat(release['date'])}/v{version}"
        require(release['path'] == 'releases/' + suffix and release['proofs'] == 'proofs/' + suffix, suffix)
        base = root / release['path']
        require(release['manifest'] == 'results.json', 'Unexpected manifest path')
        for name, digest in release['sha256'].items():
            require(re.fullmatch(r'([a-z0-9-]+/)?[A-Za-z0-9_-]+(\.[A-Za-z0-9]+)?', name), name)
            path = base / name
            require(path not in expected and sha(path.read_bytes()) == digest, path)
            expected.add(path)
        record = json.loads((base / release['manifest']).read_bytes())
        require(record['posted'] == release['date'] and record['section'] == release['source'], suffix)
        require(record['status']['peerReview'] == release['peerReview'], 'Review status mismatch')
        published = {}
        for item in record['results']:
            key = item['id']
            require(re.fullmatch('[a-z0-9-]+', key) and key not in published, key)
            require(item['url'] == release['source'] + key + '/', key)
            downloads = {}
            for asset in item['files']:
                name = asset['name']
                require(name not in downloads and Path(name).name == name, name)
                path = base / key / name
                require(path in expected and path.stat().st_size == asset['bytes'], path)
                require(release['sha256'][key + '/' + name] == asset['sha256'], path)
                downloads[name] = asset['sha256']
            downloads.pop('SHA256SUMS')
            require(checksums(base / key / 'SHA256SUMS') == downloads, key)
            published[key] = downloads['paper.pdf']
            path = root / release['proofs'] / key
            check_proofs(base / key / 'lean.zip', path, item['lean']['toolchain'])
            proofs.update(path / n for n in files(path))
        mapped = {}
        for paper in release['papers']:
            require(paper['file'] in [key + '/paper.pdf' for key in paper['results']], paper['id'])
            for key in paper['results']:
                require(key not in mapped, key)
                mapped[key] = paper['sha256']
        require(mapped == published and len(set(mapped.values())) == len(release['papers']), suffix)
    for folder, paths in [('releases', expected), ('proofs', proofs)]:
        actual = inventory[folder]
        require(actual == paths, f'Unexpected or missing files: {actual ^ paths}')
    return len(expected), sum(p.suffix == '.lean' for p in proofs)


if __name__ == '__main__':
    try:
        count, modules = verify()
        print(f'OK · {count} publication files and {modules} Lean modules match the catalog and proof archives.')
    except (KeyError, OSError, TypeError, ValueError, zipfile.BadZipFile) as error:
        sys.exit(f'Verification failed: {error}')
