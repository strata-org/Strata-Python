# The inner for clause's iterator would be used up by the first outer element, so (2, 1) is never made. Refused:
# the inner clause's source is a call of iter, read through a variable.
def main():
    it = iter([1, 2, 3])
    pairs = {(x, y): True for x in [1, 2] for y in it}
    print(pairs[(2, 1)])

main()
