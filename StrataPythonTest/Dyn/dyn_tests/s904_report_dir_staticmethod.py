# As s903_report_dir_classmethod, for a staticmethod.
class S(str):
    def __lt__(self, o):
        print("S.__lt__ runs")
        return str.__lt__(self, o)
    def __gt__(self, o):
        print("S.__gt__ runs")
        return str.__gt__(self, o)
    __hash__ = str.__hash__
def f():
    pass
f.x = 0
f.__dict__[S("zz")] = 1
sm = staticmethod(f)
print("before")
sm.colour
