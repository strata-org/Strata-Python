# A bare raise in an except body of its own scope, also in a finally body there, raises again that
# body's exception, so model-special-methods stays checked.
def again() -> int:
    try:
        raise ValueError
    except ValueError:
        raise


def own() -> int:
    try:
        raise ValueError
    except ValueError:
        try:
            pass
        finally:
            raise
