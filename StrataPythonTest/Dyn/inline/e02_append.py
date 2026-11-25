# A list's append called inside a comprehension changes an object that the comprehension didn't make: refused.
def main():
    xs = []
    ys = [xs.append(k) for k in ["a"]]
    zs = [len(k) for k in ["a"]]
    print(xs, zs)

main()
