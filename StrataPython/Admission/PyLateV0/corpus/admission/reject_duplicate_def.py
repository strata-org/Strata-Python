"""`duplicate-def`: a function defined twice.

CPython keeps the second definition; the analysis would keep the first.
"""


def answer() -> int:
    return 1


def answer() -> int:
    return 2


x = answer()
