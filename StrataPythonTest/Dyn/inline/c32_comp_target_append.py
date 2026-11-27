# The helper's call is in a for clause's target, just before the comprehension's addition: once it is
# inlined, nothing reaches the addition, so the stage refuses the script.
def key(x):
    raise ValueError()

def main():
    d = {}
    try:
        return [x for d[key(1)] in [2]]
    except ValueError:
        return []

main()
