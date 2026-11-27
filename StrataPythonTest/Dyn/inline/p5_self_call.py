# A helper that calls itself: refused, since it has more than one call.
def h(n):
    if n == 0:
        return "done"
    return h(n - 1)

def main():
    print("report", h(2))

main()
