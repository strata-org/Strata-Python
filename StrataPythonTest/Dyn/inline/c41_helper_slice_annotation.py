# c40 with a slice annotation: CPython never evaluates it, but its declaration names the slice
# that the store would build, and the slice is not on the list of the comprehension-effects check.
def items(x):
    ys: list = [x]
    ys[0:1]: list
    return ys

def main():
    try:
        return {y: True for x in [1] for y in items(x)}
    except ValueError:
        return {}

main()
