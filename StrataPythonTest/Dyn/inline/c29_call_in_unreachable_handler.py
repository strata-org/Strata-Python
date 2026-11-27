# The helper's only call is in a handler that no exception reaches: the translator drops it, so the stage finds
# no read of the helper.
def h(x):
    return x

def main():
    try:
        y = 1
    except Exception:
        z = h(1)
    return y

main()
