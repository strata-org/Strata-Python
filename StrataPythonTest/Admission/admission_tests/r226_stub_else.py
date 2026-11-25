# A body of `...` and an `if False:` block with an `else` or an `elif` is no stub's: CPython runs
# that branch at each call, so the `...` is a constant that no rule admits there (VALS-1). Each
# call prints 1.
def with_else(c: int) -> int:
    ...
    if False:
        pass
    else:
        print(c)
        return 0


def with_elif(c: int) -> int:
    ...
    if False:
        pass
    elif c > 0:
        print(c)
        return 0


print(with_else(1), with_elif(1))
