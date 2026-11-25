# As in r308_root_object_param_try, with x annotated int: outside code passes h only an int or a
# bool, which has no attribute indices, so x.indices raises AttributeError and the program is
# admitted.
def h(x: int) -> int:
    try:
        return x.indices(3)[0]
    except AttributeError:
        return -1
