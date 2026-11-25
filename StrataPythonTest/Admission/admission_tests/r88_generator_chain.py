# The chain of generators that the validity case generator_chain_recursion_gap pins as a known
# gap of PyLate v0: the pass rejects it by the rule "generator", so no admitted program reaches the gap.
def g(src):
    for x in src:
        yield x


s = [1]
for i in range(2000):
    s = g(s)
r = 0
try:
    v = list(s)
except RecursionError:
    r = "s"
