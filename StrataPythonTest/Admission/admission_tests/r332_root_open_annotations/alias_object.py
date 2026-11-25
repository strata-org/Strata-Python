# As in r306_root_object_param_absent, with x annotated by an alias of object.
T = object


def h(x: T) -> int:
    return x.indices(3)[0]
