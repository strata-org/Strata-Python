# Each loop below may leave the dict's size as it was, so CPython doesn't certainly raise
# RuntimeError, and mutation-during-iteration is left unchecked, not rejected.
def in_branch(d: dict) -> None:
    for k in d:
        if k == "a":
            d["b"] = 2


def after_break(d: dict) -> None:
    for k in d:
        if k == "a":
            break
        d["b"] = 2


def undone(d: dict) -> None:
    for k in d:
        d["b"] = 2
        d.pop("b")


def swapped(d: dict) -> None:
    for k in d:
        d.pop("b", None)
        d["c"] = 3


in_branch({"a": 1})
after_break({"a": 1})
undone({"a": 1})
swapped({"a": 1, "b": 2})
