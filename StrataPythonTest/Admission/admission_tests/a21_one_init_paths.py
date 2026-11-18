# One __init__ whose paths set different attributes is admitted: the analysis decides what is
# maybe present.
class Conn:
    def __init__(self, fast: bool) -> None:
        if fast:
            self.buf = 1
        else:
            self.lines = 2


c = Conn(True)
