# The loop changes d's keys after an allocation in its body, so CPython raises RuntimeError,
# and the handler leaves flag a str: the facts must allow it.
def main(n: int) -> int:
    d = {"a": 1}
    flag = 0
    try:
        if n > 100:
            raise RuntimeError("x")
        for k in d:
            t = [k]
            flag = "s"
            if k == "a":
                d["b"] = 2
        flag = 0
    except RuntimeError:
        pass
    return [flag][0]


r = main(0)
