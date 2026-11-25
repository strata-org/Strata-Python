# Code that runs after the module's own statements may not change its set of globals (POMAD
# §4.9): it may not bind a global that the module's own statements don't bind, nor delete one.
g = 0


def bound_at_module() -> None:
    global g
    g = 1


def under_if() -> None:
    if True:
        global h1
        h1 = 1


def under_while() -> None:
    while True:
        global h2
        h2 = 1
        break


def under_try() -> None:
    try:
        global h3
        h3 = 1
    finally:
        pass


def in_class() -> None:
    class K:
        global h4
        h4 = 1


async def in_async() -> None:
    global h5
    h5 = 1


def deletes() -> None:
    global g
    del g


def except_as() -> None:
    global g
    try:
        pass
    except ValueError as g:
        pass
