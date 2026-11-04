"""`unbound-annotation`: an annotation names a name that only a function binds.
"""
def f() -> int:
    Foo = 1
    return Foo


x: Foo = 1
