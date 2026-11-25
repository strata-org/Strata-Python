# A bare raise in a function that an except body defines raises again the exception that the
# function's caller handles, not the except body's.
def outer() -> int:
    try:
        raise ValueError
    except ValueError:
        def g() -> None:
            raise
    return 1
