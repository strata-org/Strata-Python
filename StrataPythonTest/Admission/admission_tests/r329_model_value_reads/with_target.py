# A with statement's target may hold the model value that its context manager gives, so the
# write of f into c is rejected (model-callbacks).
import lib


def f() -> None:
    pass

with lib.mk() as c:
    c.a = f
