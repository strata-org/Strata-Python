def main():
    global e
    try:
        int("x")
    except ValueError as e:
        pass
    try:
        del e
        return 1
    except NameError:
        return 0
print(main())
