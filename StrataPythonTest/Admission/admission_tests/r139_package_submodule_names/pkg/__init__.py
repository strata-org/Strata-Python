# Importing the submodule pkg.sub binds sub in pkg, and importing pkg.len binds len, so neither
# name means what this module's code says once main imports them.
sub = 5


def twice() -> int:
    return sub + sub


def size(x: list) -> int:
    return len(x)
