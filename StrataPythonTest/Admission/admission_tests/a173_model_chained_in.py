# In a chain of in and not in, a list passed by name stays a pure read where the operand after it
# is a display, whose __contains__ is a builtin's (a173_model_chained_in.specs).
import lib


def main() -> int:
    xs = ["a"]
    r = lib.send(xs)
    if "a" in xs in [["a"], ["b"]]:
        return r
    return r + lib.flush()
