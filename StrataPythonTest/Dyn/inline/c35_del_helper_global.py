# main deletes the helper's global after its call, so the stage refuses the script.
def h(x):
    return x

def main():
    global h
    y = h(1)
    del h
    return y

main()
