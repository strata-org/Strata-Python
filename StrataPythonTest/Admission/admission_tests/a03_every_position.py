# A node in every field that the other corpus files leave empty, for AdmissionWalkTest.
@deco
async def f[T](xs):
    async for x in xs:
        pass
    else:
        done()


class Box[T: int, *Ts, **P]:
    pass


type Pair[T] = tuple[T, T]

match p:
    case Point(1, y=0) | Point(2, y=1) if ok():
        pass

try:
    g()
except* ValueError:
    pass
else:
    h()
finally:
    k()
