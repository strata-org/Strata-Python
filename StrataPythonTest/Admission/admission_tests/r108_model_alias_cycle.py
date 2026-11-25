# A cycle of type aliases never reaches a type, e.g. type N = N, or type A = B and type B = A: the
# IR states nothing about the value, so the calls whose value the program keeps are rejected.
import lib

n = lib.f()
a = lib.g()
c = lib.h()
