# As in r306_root_object_param_absent, with x annotated dict[str, object], an open annotation: it
# admits values of builtin types that the set lacks, e.g. a slice, which has indices.
def h(x: dict[str, object]) -> int:
    return x.indices(3)[0]
