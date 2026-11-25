# A call of a PySpec model function that returns None, whose value the program discards, and a
# call of one that returns int | None, a union that the IR states.
import lib

lib.f()
r = lib.g()
