# No argument satisfies the annotation, so the run continues from nothing.
class A:
    def __init__(self, v: int) -> None:
        self.v = v


a = A("s")
d = {"a": 1}
for k in d:
    d["z"] = 1
