class S(str):
    def __lt__(self, o):
        print("S.__lt__")
        return str.__lt__(self, o)
    def __gt__(self, o):
        print("S.__gt__")
        return str.__gt__(self, o)
    __hash__ = str.__hash__
e = ValueError("v")
e.x = 0
e.__dict__[S('zz')] = 1
e.colour
