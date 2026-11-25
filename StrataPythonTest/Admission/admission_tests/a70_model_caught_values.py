# The values of a caught model exception that the syntactic rules don't check, here e.args, the
# result of e.get(), and e passed on, also when except Exception catches it: the analysis-based
# rule model-special-methods covers them, and the verdict lists it as unchecked.
import lib


def keep(x: object) -> None:
    pass


try:
    lib.go()
except lib.E2 as e:
    a = e.args
    b = e.get()
    keep(e)

try:
    lib.go()
except Exception as x:
    keep(x)
