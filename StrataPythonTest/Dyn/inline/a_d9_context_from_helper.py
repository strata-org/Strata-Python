# A helper that raises inside its handler, so the exception's context is the handled one: inlined; its call
# of ValueError is not on the comprehension-effects check's list.
def h(x):
    try:
        y = {}[x]
    except KeyError:
        raise ValueError("v")

def main():
    try:
        try:
            y = [1][5]
        except IndexError:
            z = [h(k) for k in ["a"]]
    except ValueError as e:
        print("context", type(e.__context__).__name__)

main()
