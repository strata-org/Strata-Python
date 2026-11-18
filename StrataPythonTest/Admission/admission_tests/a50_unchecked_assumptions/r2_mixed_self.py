# PyLate v0 models a store to a class object only as a raise. In the call that passes the
# class, that raise is the store's only outcome, so the run has no state after it, and no
# rule is checked.
class K:
    def __init__(self):
        self.x = 0
    def setx(self):
        self.x = 5
K().setx()
K.setx(K)
