# A model call that passes only constants and displays of constants where a parameter may hold a
# callable is admitted (a167_model_callback_constants.specs), and so is any value at a scalar
# parameter, which the IR's requires clause tests.
import lib


def main(name: str) -> int:
    a = lib.upload(name, 1)
    b = lib.upload("f", [1, ("a", None)])
    c = lib.take([3, 1])
    return a + b + c
