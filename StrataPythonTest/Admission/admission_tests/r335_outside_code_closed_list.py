# x annotated list[int], a closed annotation. Outside code passes a list of ints, and no instance
# of a subclass of int that outside code defines, which may override bit_length: the trusted
# assumption about outside code (docs/PythonToDyn.md §6.10, Outside code) excludes it. The rules
# reject x[0].bit_length() since the list doesn't hold int.bit_length, and the test pins that.
def f(x: list[int]) -> int:
    return x[0].bit_length()
