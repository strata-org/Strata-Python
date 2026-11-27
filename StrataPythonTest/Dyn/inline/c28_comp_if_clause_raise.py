# As c26, with the helper's call after an if clause: nothing reaches the second for clause.
def items(x):
    raise ValueError()

def main():
    try:
        return [y for x in [1] if x for y in items(x)]
    except ValueError:
        return []

main()
