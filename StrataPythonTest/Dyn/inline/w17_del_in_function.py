# Another function deletes the helper's global through a global statement: refused.
def helper(x):
    return x + 1

def main():
    try:
        return helper(1)
    except NameError:
        return -1

def drop():
    global helper
    del helper

drop()
print(main())
