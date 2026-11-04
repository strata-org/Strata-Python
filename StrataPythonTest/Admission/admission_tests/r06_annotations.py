# Python 3.12 evaluates annotations, so only types are admitted.
def f(a: next_annotation()) -> (lambda: int):
    pass


x: "not a dotted name" = 1
