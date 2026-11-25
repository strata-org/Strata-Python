# The trust excludes a call of obj.m from outside code; model-special-methods is unchecked anyway.
class K:
    def m(self, a: dict, b: dict) -> None:
        for k in a:
            b["new"] = 1


obj = K()
