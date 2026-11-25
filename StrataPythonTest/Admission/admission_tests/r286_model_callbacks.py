# A value that may be a program callable, passed to a PySpec model call at a parameter that may
# hold a callable or is a container, is rejected (r286_model_callbacks.specs): the library may
# call it, which runs program code. Such a parameter takes only constants and displays of
# constants, also through an imported name, by keyword, in a starred argument, at a Callable
# parameter and at a class's __init__.
import lib
from lib import upload

sent = []


def progress(n: int) -> None:
    sent.append(n)


def main() -> int:
    xs = [3, 1]
    a = lib.upload("f", progress)
    b = lib.upload("f", xs.append)
    c = lib.upload("f", lambda n: None)
    d = upload("f", progress)
    e = lib.upload("f", [progress])
    args = ("f", progress)
    g = lib.upload(*args)
    h = lib.upload(name="f", cb=progress)
    k = lib.each([1, 2], progress)
    lib.Job(progress)
    m = lib.take(xs)
    return a + b + c + d + e + g + h + k + m
