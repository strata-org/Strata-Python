# print runs __str__, which PyLate v0 doesn't follow there, so the module gets only its verdict.
class S:
    def __str__(self) -> str:
        return "s"


print(S())
