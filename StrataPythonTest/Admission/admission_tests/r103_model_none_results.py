# A value of a PySpec model function or method that returns None: the IR states nothing about it,
# so a call whose value the program keeps is rejected, directly and through the class.
import lib

r = lib.f()
c = lib.C()
s = lib.C.m(c)
