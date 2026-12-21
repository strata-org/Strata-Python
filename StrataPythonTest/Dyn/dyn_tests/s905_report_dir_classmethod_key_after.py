# As s903_report_dir_classmethod, with the str-subclass key added to the function's __dict__ after
# classmethod(f).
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
cm = classmethod(f)
f.__dict__[S("zz")] = 1
print("before")
cm.colour
