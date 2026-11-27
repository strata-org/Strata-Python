# The script imports itself: refused.
def h(x):
    return "helper"

def main():
    import __main__
    print(__main__.h(1))

main()
