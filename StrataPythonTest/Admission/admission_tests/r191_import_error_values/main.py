# A program that imports in a cycle may raise ImportError, whose name the list doesn't hold, so a
# read of name on a receiver whose type the syntax doesn't show is rejected (unmodelled-member), as
# the cycle is (import-cycle).
import a

try:
    print(a.f())
except Exception as e:
    print(e.name)
