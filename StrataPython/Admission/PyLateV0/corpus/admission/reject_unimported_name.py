"""`unimported-name`: `dataclass` used without its import.

CPython raises `NameError`; the analysis knows `dataclass` without the import.
"""


@dataclass(frozen=True)
class Point:
    x: int
