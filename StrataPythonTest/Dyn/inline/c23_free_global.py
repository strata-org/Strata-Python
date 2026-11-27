# The helper's free name y stays a read of the module's global after inlining, so main's local y
# isn't read, and the run raises NameError as in CPython. Inlined.
def h():
    return y

def main():
    y = 1
    try:
        print(h())
    except NameError:
        print("NameError", y)

main()
