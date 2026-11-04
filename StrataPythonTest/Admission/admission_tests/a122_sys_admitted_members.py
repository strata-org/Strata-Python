# A model of sys admits the members of sys that read a fact about the interpreter and change
# nothing (sysAdmittedMembers), here the two functions that read a limit of CPython.
import sys

depth = sys.getrecursionlimit()
digits = sys.get_int_max_str_digits()
print(depth, digits)
