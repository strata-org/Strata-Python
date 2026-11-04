"""`unimported-name`: dataclass used before its import.

CPython raises NameError at the decorator.
"""
@dataclass(frozen=True)
class P:
    x: int


from dataclasses import dataclass

p = P(1)
