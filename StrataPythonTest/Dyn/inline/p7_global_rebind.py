# main rebinds the helper's global through a global statement: refused.
def h(x):
    return "helper"

def g(x):
    return "other"

def main():
    global h
    h = g
    print("report", h(1))

main()
