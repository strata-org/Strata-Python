# Each read of a name gets the binding that its own scope sees, as in CPython 3.12. The function
# unused imports dataclass as value, but the module-level read of value gets the int 7, so this
# module and other_spelling.py, where only the local alias differs, get the same verdict.
value = 7
print(value)


def unused() -> None:
    from dataclasses import dataclass as value
