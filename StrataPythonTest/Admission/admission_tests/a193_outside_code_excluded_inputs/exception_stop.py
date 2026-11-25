# As in object_stop, with x annotated Exception: e = ValueError() with e.stop = 1 gives 2 in
# CPython. The trusted assumption about outside code excludes an exception with an attribute of
# its own.
def f(x: Exception) -> int:
    return x.stop + 1
