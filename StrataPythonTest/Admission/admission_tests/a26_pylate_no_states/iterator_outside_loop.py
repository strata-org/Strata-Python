# An iterator over a dict made outside a for loop: mutation-during-iteration is unchecked.
def peek(d) -> int:
    it = iter(d)
    return 0


r = peek({"a": 1})
