# __init__ stores self in a list and then raises, before it sets x: the object stays reachable,
# so the later store to o.x may be a first write, and first-write-after-init isn't checked.
class C:
    def __init__(self, sink: list, fail: bool) -> None:
        sink.append(self)
        if fail:
            raise ValueError("no")
        self.x = 1


sink: list = []
for fail in [True, False]:
    try:
        C(sink, fail)
    except ValueError:
        pass
o = sink[0]
o.x = 5
