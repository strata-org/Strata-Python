# The list holds no member of a traceback, so tb.tb_lineno in __exit__, on a value whose type the
# syntax doesn't show, is rejected (unmodelled-member).
class CM:
    def __enter__(self):
        return self

    def __exit__(self, t, v, tb):
        if tb is not None:
            print(tb.tb_lineno)
        return True


with CM():
    raise ValueError("x")
