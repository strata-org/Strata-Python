# An except type other than an exception class's name, or a tuple of them, is rejected by design:
# evaluating it when the clause is tested could raise (POMAD §5.2).
class E(Exception):
    pass


class NotExc:
    pass


def pick():
    return ValueError


handlers = (KeyError, IndexError)
for f in [1]:
    try:
        f = 2
    except pick():
        pass
    except (E, pick()):
        pass
    except E if f else KeyError:
        pass
    except handlers:
        pass
    except NotExc:
        pass
    except (E, ValueError):
        pass
