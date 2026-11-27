# As c32, with an if clause after the target.
def key(x):
    raise ValueError()

def main():
    d = {}
    try:
        return [1 for d[key(1)] in [2] if True]
    except ValueError:
        return []

main()
