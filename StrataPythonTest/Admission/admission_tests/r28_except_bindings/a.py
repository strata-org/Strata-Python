c = len([]) > 0
if c:
    Cond = ValueError
Spoiled = ValueError


def spoil() -> None:
    global Spoiled
    Spoiled = 5
