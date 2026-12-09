# The script imports a name from itself: refused.
def h(x):
    return "helper"

def main():
    from __main__ import h as g
    print(g(1))

main()
