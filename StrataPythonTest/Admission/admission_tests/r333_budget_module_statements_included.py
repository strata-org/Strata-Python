# PyLate v0 spends its step budget in the module's statements, in r = g0(), whose calls double at
# each level: the loop before it, which changes its dict's keys, is part of that same part, so its
# finding doesn't count, and every analysis-based rule of the module is unchecked.
def h(x):
    return x


def g0():
    return g1() + g1()


def g1():
    return g2() + g2()


def g2():
    return g3() + g3()


def g3():
    return g4() + g4()


def g4():
    return g5() + g5()


def g5():
    return g6() + g6()


def g6():
    return g7() + g7()


def g7():
    return g8() + g8()


def g8():
    return g9() + g9()


def g9():
    return g10() + g10()


def g10():
    return g11() + g11()


def g11():
    return g12() + g12()


def g12():
    return g13() + g13()


def g13():
    return g14() + g14()


def g14():
    return g15() + g15()


def g15():
    return g16() + g16()


def g16():
    return g17() + g17()


def g17():
    return g18() + g18()


def g18():
    return 0


d = {"a": 1}
for k in d:
    d["b"] = 2
r = g0()
