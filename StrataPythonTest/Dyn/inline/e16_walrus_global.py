# The same with a global variable: the comprehension takes the global's cell, which is refused.
g = 0

def main():
    global g
    out = [(g := v) for v in [1, 2]]
    print(out, g)

main()
