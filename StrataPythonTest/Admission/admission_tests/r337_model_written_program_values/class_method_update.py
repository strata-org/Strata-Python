# As class_method_append.py, with dict.update and dict.setdefault on a model dict (model-callbacks).
import lib


def f() -> None:
    pass


def g() -> None:
    page = lib.page()
    dict.update(page, k=f)
    dict.setdefault(page, "j", f)
    total = lib.count()
    total += page["k"]
