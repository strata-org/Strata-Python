# The module body deletes the helper's global before main runs, so main's call raises NameError:
# refused.
def helper(x):
    return x + 1

def main():
    try:
        return helper(1)
    except NameError:
        return -1

try:
    del helper
except NameError:
    pass
print(main())
