# The Python semantics has no body yet for these builtins and members, so the pass rejects them as
# not yet: a call of map, filter, delattr and UnicodeError, which stays admitted as a type, an
# exception's with_traceback, and an OSError's characters_written.
class C:
    def __init__(self) -> None:
        self.a = 1


xs = [1, 2]
c = C()
print(list(map(str, xs)), list(filter(None, xs)))
delattr(c, "a")
try:
    raise UnicodeError("u")
except UnicodeError as e:
    print(e.with_traceback(None))
except OSError as e:
    print(e.characters_written)
