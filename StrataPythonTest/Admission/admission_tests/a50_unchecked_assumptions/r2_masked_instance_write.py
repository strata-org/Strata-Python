# PyLate v0 models a store to a class object only as a raise. In the call that passes the
# class, that raise is the store's only outcome, so the run has no state after it, and no
# rule is checked.
class K:
    def __init__(self):
        self.x = 0
        self.z = 0
class L:
    def __init__(self):
        self.y = 0
def f(k, o):
    k.x = 1
    o.z = 2
f(K(), K())
f(K, L())
