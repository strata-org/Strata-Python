# Every position of the AST that holds an identifier, under every holder. AdmissionWalkTest checks
# the identifier list on this file; removing a case leaves that position untested.
import a.b.c as d
from .x.y import z as w
from . import q
try:
    pass
except* ValueError as star_err:
    pass
match v:
    case C(pos_cap, kw=kw_cap):
        pass
    case C(D(inner_cap)):
        pass
    case [first, *rest_star] | [first, rest_star]:
        pass
    case {"k": map_val, **map_rest}:
        pass
    case (as_inner as as_outer):
        pass
def f[T: int, *Ts, **P](a, /, b, *c, d, **e) -> T:
    global g
    def h():
        nonlocal a
    return lambda la, /, lb, *lc, ld, **le: f"{la!r:{lb}}"
async def af[T2](a2, /, *b2, c2, **d2): ...
class K[T3, *Ts3, **P3](B, metaclass=M, x=1): ...
type Alias[T4, *Ts4, **P4] = list[T4]
ｃａｌｌ_boto3 = 1
ﬁle = 2
match v:
    case [C(seq_attr=1)]:
        pass
    case {"k": C(map_attr=1)}:
        pass
    case C(D(pos_attr=1), k=E(kw_attr=1)):
        pass
    case (C(as_attr=1) as as_name):
        pass
    case C(or_attr=1) | D(or_attr2=1):
        pass
try:
    pass
except ValueError as plain_err:
    pass
async def af2(plain_param): ...
x = o.attr_name
g(call_kw=1)
