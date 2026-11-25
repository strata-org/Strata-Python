# A read of a field that the model declares, on a value that the syntax doesn't resolve: the model
# class C declares zzz, so the member rules count x.zzz as a read that may succeed, as it does in
# CPython with a library that the model describes.
import lib


def g(x):
    return x.zzz


print(g(lib.make()))
