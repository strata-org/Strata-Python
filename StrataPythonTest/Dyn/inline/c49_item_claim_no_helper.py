# A declaration of an item whose key the stage can't read stops only the inlining of a helper:
# the stage accepts a script without helpers.
def main():
    d = {}
    k = "a"
    d[k]: int
    return d

main()
