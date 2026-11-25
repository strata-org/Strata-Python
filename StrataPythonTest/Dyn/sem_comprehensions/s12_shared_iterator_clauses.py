# Two clauses draw from one iterator: the inner clause takes what the outer one hasn't.
def f():
    d = {(a, b): 1 for it in [iter([1, 2, 3, 4])] for a in it for b in it}
    print(d)

f()
