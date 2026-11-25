# main with a return annotation: refused, since the translator stores the annotation on main's
# function object.
def main() -> None:
    print(1)

main()
