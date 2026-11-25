# A read of main inside a comprehension: refused.
def main():
    fs = [main for x in [0]]
    print(len(fs))

main()
