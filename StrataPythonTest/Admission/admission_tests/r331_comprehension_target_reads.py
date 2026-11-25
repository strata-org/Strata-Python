# A comprehension's target binds only the names that it stores: the subscript target d[...] reads
# d, dc and K in the enclosing scope, so dc(K, eq=True, unsafe_hash=True) calls the module's
# dataclass, as a value and not as a class decorator (hashing, class-decorator).
from dataclasses import dataclass as dc


class K:
    pass


d = {}
ys = [0 for d[dc(K, eq=True, unsafe_hash=True)] in [1]]
