# A helper with no parameter and nothing that raises: its error block is pruned from the copy.
def h():
    return 1

def main():
    print(h())

main()
