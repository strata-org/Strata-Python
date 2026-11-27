# main deletes the helper's global after its call: the deletion takes the global's cell a second time,
# which the stage counts as a second write, so it refuses the script.
def h(x):
    return x

def main():
    global h
    y = h(1)
    del h
    return y

main()
