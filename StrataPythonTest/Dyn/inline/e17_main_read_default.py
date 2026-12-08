# A read of main, which has a default, inside a comprehension: refused, as for a main without one.
def main(x=0):
    fs = [main for y in [x]]
    print(len(fs))

main()
