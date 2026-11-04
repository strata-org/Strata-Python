"""`user-equality`: a class that defines `__ne__`.

User equality and hashing are not modelled yet.
"""


class C:
    def __ne__(self, other: object) -> bool:
        return True


c = C()
