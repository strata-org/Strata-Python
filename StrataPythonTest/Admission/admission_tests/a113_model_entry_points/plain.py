# No function, lambda or class here may get a model value, so model-special-methods stays checked.
class P:
    pass


def zero() -> int:
    return len([P()])
