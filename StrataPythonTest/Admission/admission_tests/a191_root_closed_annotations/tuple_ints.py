# As in a185_root_int_param_absent, with x annotated tuple[int, ...], a closed annotation: outside code
# passes h only values of the program's types, none of which has indices.
from typing import Optional


def h(x: tuple[int, ...]) -> int:
    try:
        return x.indices(3)[0]
    except AttributeError:
        return -1
