# Nothing imports this module, so a global that only its function binds is admitted; deleting a
# global is rejected in every module.
import a

v = 0


def setup() -> None:
    global w
    w = 1


def deletes() -> None:
    global v
    del v


a.bound_at_module()
setup()
