# A member of sys that sysAdmittedMembers doesn't hold is rejected by design, also when a model of
# sys declares it: an unknown member, foo, getsizeof, which calls the object's __sizeof__, and
# intern, which changes the table of interned strings.
import sys
from sys import foo

sys.foo()
n = sys.getsizeof([1])
s = sys.intern("a")
