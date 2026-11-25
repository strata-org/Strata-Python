# A program that makes a generator at each step of a recursion, on one line: the plain run raises
# its RecursionError when it makes the generator, which runs a frame for which the limit leaves no
# room but which the trace function doesn't see, and the traced run when it calls down on that
# line. For the test that inventory_coverage.py reports a traced run that may not raise
# RecursionError where the plain run does (AdmissionTest).
def gen():
    yield 1


def down(n):
    return gen(), down(n + 1)


down(0)
