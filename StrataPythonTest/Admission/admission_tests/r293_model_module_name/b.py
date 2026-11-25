import a
import lib


def progress(n: int) -> None:
    print("program code ran", n)


a.xs.append(progress)
print(lib.flush())
