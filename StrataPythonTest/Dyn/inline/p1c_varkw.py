# A helper with **kw: refused.
def h(x, **kw):
    return len(kw)

def main():
    print("report", h(1))

main()
