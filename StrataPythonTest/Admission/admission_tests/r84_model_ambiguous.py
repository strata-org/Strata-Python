# A name whose bindings don't agree on whether it stands for a model module or class: a second
# binding at module level, a store through global, a local import, and an import through global
# with no binding at module level. Two imports that bind lib to the model module lib agree, so
# lib.C.nope is checked against C. lib.other is a model module that the module doesn't import, so
# lib may have no attribute other. The model of lib binds K, and lib.K is a model module too, so
# lib.K may be either, also after import lib.K. The package nomodel has no model, so it may bind
# sub itself, and nomodel.sub may not be the model submodule: unmodelled-member rejects each such
# read or import once, and this rule doesn't reject it again.
import lib
import lib.sub
import lib.K
import lib.K as k_alias
import nomodel.sub
from nomodel2 import sub
import nomodel2.sub as nm_alias
from lib import C
from lib import D

c = lib.C.nope

C = 5
a = C.nope


def g():
    global D
    D = 5


b = D.nope


def h():
    from lib import C as F
    return F.nope


def k():
    global E
    from lib import E


k()
e = E.nope
sub_unimported = lib.other.f()
bound = lib.K.K()
aliased = k_alias.K()
no_model_package = nomodel.sub.C()
from_no_model = sub.C()
alias_no_model = nm_alias.C()
