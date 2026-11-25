# A use of a PySpec model function, method or class is admitted when the value that it gives the
# program has a closed type; a string argument picks one of a function's overloads, also before a
# starred argument. A call of a declared __init__ whose value the program discards is admitted too,
# and so is a TypedDict whose values are closed, also with a key that may be missing.
import lib


d = lib.ok_fn()
g = lib.Good()
n = g.get()
s = lib.pick("closed")
k = lib.pick(service="closed")
xs = ["x"]
t = lib.sel("p", "x", *xs)
lib.D.__init__(lib.D())
td = lib.td_ok()
name = td["Name"]
partial = lib.td_partial()
in_list = lib.Eq() in [1, 2]


def returns_open(x: lib.A) -> int: ...


try:
    lib.ok_fn()
except lib.E2 as e2:
    c = e2.code
