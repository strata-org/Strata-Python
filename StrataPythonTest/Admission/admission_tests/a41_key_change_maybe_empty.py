# The loop changes the dict's keys whenever it runs its body, but d may be empty, and then CPython
# raises nothing: mutation-during-iteration is left unchecked, not rejected.
def grow(d: dict[str, int]) -> int:
    for k in d:
        d["b"] = 2
    return 0
