# As in exception_stop, with x annotated ValueError, inside a try that handles AttributeError: the
# rules read x.stop as raising, so f gives -1, but e = ValueError() with e.stop = 1 gives 2 in
# CPython. The trusted assumption about outside code excludes such an exception.
def f(x: ValueError) -> int:
    try:
        return x.stop + 1
    except AttributeError:
        return -1
