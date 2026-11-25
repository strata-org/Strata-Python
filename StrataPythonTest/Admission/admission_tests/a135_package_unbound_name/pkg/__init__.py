def f() -> int:
    try:
        nosuch
        return 1
    except NameError:
        return 2
