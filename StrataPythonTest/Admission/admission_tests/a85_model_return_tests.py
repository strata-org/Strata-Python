# Return types that the IR's returnTypeTest tests: the scalars, dict, typing.List and typing.Dict,
# a model class, also with None, a TypedDict and the literals. The IR also tests bytes,
# bytearray, Exception and typing's Sequence, Mapping, MutableSequence, MutableMapping and
# Generator, which the pass counts as open, more strictly.
import lib

d = lib.f_int()
e = lib.f_float()
g = lib.f_complex()
i = lib.f_str()
j = lib.f_bool()
l = lib.f_dict()
m = lib.f_list()
n = lib.f_tdict()
u = lib.f_class_or_none()
v = lib.f_lit()
w = lib.f_intlit()
x = lib.f_td()
