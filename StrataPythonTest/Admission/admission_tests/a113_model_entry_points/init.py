# The trust excludes a call of K from outside code; model-special-methods is unchecked anyway.
class K:
    def __init__(self, a: dict, b: dict) -> None:
        for k in a:
            b["new"] = 1
