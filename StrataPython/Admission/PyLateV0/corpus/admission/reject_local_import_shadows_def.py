"""`duplicate-def`: a function-local import that binds a def's name.

`run` calls the imported `Optional`, not the def, so CPython raises TypeError.
"""
def Optional() -> int:
    return 1


def run() -> int:
    from typing import Optional
    return Optional()


r = run()
