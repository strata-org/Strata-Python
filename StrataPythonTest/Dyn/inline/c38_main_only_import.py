# Only main, which imports the script's own module: refused by both passes.
x = 1
def main():
    import __main__
    print(__main__.x)

main()
