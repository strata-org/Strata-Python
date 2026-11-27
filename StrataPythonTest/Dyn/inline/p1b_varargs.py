# A helper with *rest: refused.
def h(x, *rest):
    return len(rest)

def main():
    print("report", h(1))

main()
