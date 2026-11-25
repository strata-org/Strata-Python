# A % with a constant format and a tuple display, which CPython 3.12 rewrites so that it formats
# A() before it calls g: only the KeyError handler, which makes a slice, runs. The test that
# inventory_coverage.py reports the slice checks that its instruments keep that order
# (AdmissionTest).
class A:
    def __str__(self):
        raise KeyError("k")


def g():
    raise ValueError("v")


try:
    x = "%s %s" % (A(), g())
except KeyError:
    print(slice(1, 2))
except ValueError:
    pass
