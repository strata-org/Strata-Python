"""`assert-message`: an assert whose message isn't a literal.

The analysis doesn't evaluate the message, which may run code and becomes the AssertionError's
argument.
"""


def message() -> str:
    return "failed"


def check(n: int) -> None:
    assert n > 0, message()
    assert n < 10, "too big"


check(1)
