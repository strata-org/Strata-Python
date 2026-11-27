# A helper that returns from a finally clause: inlined; the finally's pending push is not on the
# comprehension-effects check's list, so the pop that matches it is refused.
def h(x):
    try:
        y = {}[x]
    finally:
        return 1

def main():
    z = [h(k) for k in ["a", "b"]]
    print(z)

main()
