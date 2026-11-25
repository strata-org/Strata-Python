# The arguments of len and isinstance exempt only the bare name, so a write that hides in them is
# a write after the call (r292_model_hidden_writes.specs). And x += v writes v into x when x holds
# a value that the models give.
import lib


def progress(n: int) -> None:
    print("program code ran", n)


def in_len() -> int:
    xs = ["a"]
    r = lib.send(xs)
    n = len([xs.append(progress)])
    return r + n + lib.flush()


def in_isinstance() -> int:
    xs = ["a"]
    r = lib.send(xs)
    if isinstance(xs.append(progress), int):
        return 0
    return r


def augmented() -> None:
    buf = lib.get_buffer()
    buf += [progress]
    print(lib.flush())
