# PyLate v0 finds that the loop of the root function f certainly changes the keys of the dict that
# it iterates, then spends its budget in the same root, in the 2^18 calls of g18 that g0 makes:
# nothing of that root counts, so every analysis-based rule is unchecked, as in
# s92_budget_before_root_finding.


def f(x: int) -> int:
    d = {"a": 1}
    for k in d:
        d["b"] = 2
    return g0()


def g0() -> int:
    return g1() + g1()


def g1() -> int:
    return g2() + g2()


def g2() -> int:
    return g3() + g3()


def g3() -> int:
    return g4() + g4()


def g4() -> int:
    return g5() + g5()


def g5() -> int:
    return g6() + g6()


def g6() -> int:
    return g7() + g7()


def g7() -> int:
    return g8() + g8()


def g8() -> int:
    return g9() + g9()


def g9() -> int:
    return g10() + g10()


def g10() -> int:
    return g11() + g11()


def g11() -> int:
    return g12() + g12()


def g12() -> int:
    return g13() + g13()


def g13() -> int:
    return g14() + g14()


def g14() -> int:
    return g15() + g15()


def g15() -> int:
    return g16() + g16()


def g16() -> int:
    return g17() + g17()


def g17() -> int:
    return g18() + g18()


def g18() -> int:
    return 0
