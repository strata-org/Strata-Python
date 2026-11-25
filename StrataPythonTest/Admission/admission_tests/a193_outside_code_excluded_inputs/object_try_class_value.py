# As in valueerror_try, with x annotated object: a class that outside code defines, e.g.
# class Cfg: stop = 1, gives 2 in CPython, where the rules read x.stop as raising. The trusted
# assumption about outside code excludes a class that outside code defines.
def f(x: object) -> int:
    try:
        return x.stop + 1
    except AttributeError:
        return -1
