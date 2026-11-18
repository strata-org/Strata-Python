# An exception instance has BaseException's attributes, such as args.
class E(Exception):
    pass


def first_arg() -> object:
    try:
        raise E("boom")
    except E as e:
        return e.args
