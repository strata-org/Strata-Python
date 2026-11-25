# A return type that is None once its type alias is resolved, type N = None: the IR states nothing
# about the value, as for -> None, so the calls whose value the program keeps are rejected.
import lib

r = lib.f()
c = lib.C()
s = c.m()
