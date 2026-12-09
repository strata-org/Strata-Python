# Only main, which imports a name from the script's own module: refused by both passes.
x = 1
def main():
    from __main__ import x as y
    print(y)

main()
