# boom always raises, so the block after its call is pruned with the comprehension that it holds, and with
# the copy of g there: refused.
def boom():
    raise ValueError()

def g(x):
    return [x]

def main():
    try:
        boom()
        return [z for x in [1] for z in g(x)]
    except ValueError:
        return 0

main()
