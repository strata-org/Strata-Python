# An exception carries any objects in its args and its attributes, so a parameter of a model
# callable whose type is Exception takes only constants and displays of constants
# (r287_model_callback_exceptions.specs): the library may call what the exception carries.
import lib


class Hook(Exception):
    def __init__(self, f: object) -> None:
        super().__init__()
        self.f = f


def progress(n: int) -> None:
    print(n)


def main() -> None:
    lib.report(Exception(progress))
    lib.report(Hook(progress))
