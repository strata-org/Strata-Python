# Return types about which the IR states nothing, as its returnTypeTest decides
# (StrataPython/Dyn/PySpec/Check.lean): an atom that it has no test for, such as datetime.datetime,
# builtins.list or typing.Optional, makes the whole union untestable; so does a name that is no
# model class; and None alone gives no test. The calls whose value the program keeps are rejected.
import lib

a = lib.f_union_datetime()
b = lib.f_unresolved()
c = lib.f_none()
d = lib.f_list()
e = lib.f_opt()
