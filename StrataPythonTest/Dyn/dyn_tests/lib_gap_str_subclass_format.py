# A str subclass formatted with a spec that changes nothing gives the object itself, as CPython 3.12
# does, so its own __str__ runs; its % format still stops with a gap.
class S(str):
    def __str__(self):
        return "STR"


x = S("abc")
print(f"{x:s}", type(x % ()).__name__)
