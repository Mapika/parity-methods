"""Replay all arithmetic experiments for Local correction at every query count."""

import json
from pathlib import Path

from .cases import witnesses


def main():
    if not __debug__:
        raise RuntimeError("Run this replay with Python assertions enabled")
    archived = json.loads(Path(__file__).with_name("witnesses.json").read_text())
    actual = witnesses()
    assert actual == archived, (archived, actual)
    for name, result in actual.items():
        print(name, result)


if __name__ == "__main__":
    main()
