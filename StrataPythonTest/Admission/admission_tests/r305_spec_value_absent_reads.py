# A read of a name that no type and no program class has, on a value that a PySpec spec gives: a
# spec doesn't say what attributes its values have, so the read may succeed. The member rules
# reject it, also as a getattr with a literal name and no default, instead of reading it as one
# that raises AttributeError.
import lib

o = lib.make()
v = o.nosuch
w = getattr(o, "nosuch")
