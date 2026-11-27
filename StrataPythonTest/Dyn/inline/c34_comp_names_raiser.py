# g returns and h only raises, in one for clause's source: the refusal names h, whose continuation the
# splice pruned, not g.
def g(x):
    return x

def h(x):
    raise ValueError()

def main():
    try:
        return [y for x in [1] for y in [g(x), (1 if h(x) else 2)]]
    except ValueError:
        return []

main()
