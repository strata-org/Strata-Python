# c26 with a helper that returns: the stage inlines it into the comprehension's first for clause.
def items(x):
    return [x]

def main():
    try:
        return {y: True for x in [1] for y in items(x)}
    except ValueError:
        return {}

main()
