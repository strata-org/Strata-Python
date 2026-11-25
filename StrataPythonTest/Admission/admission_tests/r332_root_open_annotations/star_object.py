# As in r306_root_object_param_absent, with *args annotated object: the extra rejection covers
# every read in the program, also x.indices on the int x.
def h(x: int, *args: object) -> int:
    return x.indices(3)[0]
