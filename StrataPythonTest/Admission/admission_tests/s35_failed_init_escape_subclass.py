# The base's __init__ stores self in a list, and the subclass's __init__ raises before it sets z:
# the later store to o.z may be a first write, and first-write-after-init isn't checked.
class B:
    def __init__(self, sink: list) -> None:
        sink.append(self)
        self.x = 1


class D(B):
    def __init__(self, sink: list, fail: bool) -> None:
        super().__init__(sink)
        if fail:
            raise ValueError("no")
        self.z = 2


sink: list = []
for fail in [True, False]:
    try:
        D(sink, fail)
    except ValueError:
        pass
o = sink[0]
o.z = 5
