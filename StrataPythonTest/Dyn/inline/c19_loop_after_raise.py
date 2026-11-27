# fail always raises, so the loop after its call can't be reached once fail is inlined.
def fail():
    raise ValueError("x")

def main():
    try:
        fail()
        for i in [1, 2]:
            print(i)
    except ValueError:
        print("caught")

main()
