# A program object that the program stores in a model list may run the program's code: c.xs,
# declared List[int], would end with an E, whose real adds a key to d while the loop iterates over
# d. A mutating call on a value that the models give takes only constants, so the call that
# stores E(d) is rejected (model-callbacks).
import lib


class E:
    def __init__(self, d):
        self.d = d

    @property
    def real(self):
        self.d["z"] = 0
        return 1


d = {"a": 1}
c = lib.mk()
c.xs.append(E(d))
for k in d:
    c.get_xs()[-1].real
