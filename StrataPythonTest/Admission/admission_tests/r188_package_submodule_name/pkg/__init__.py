def f() -> int:
    try:
        sub
        return 1
    except NameError:
        return 2
