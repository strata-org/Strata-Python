# As in int_item, with the item store on the call's value itself.
import lib


def done(n: int) -> None:
    print(n)


lib.count()[0] = done
