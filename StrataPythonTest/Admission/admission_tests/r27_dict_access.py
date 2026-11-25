# Reading an object's __dict__ isn't modelled yet; writing it, also through a subscript or a dict
# method, is rejected by design.
class P:
    def __init__(self) -> None:
        self.x = 1


p = P()
d = p.__dict__
v = vars(p)
p.__dict__["y"] = 2
vars(p)["z"] = 3
p.__dict__.update({"w": 4})
vars(p).setdefault("u", 5)
args = [p]
s = vars(*args)
