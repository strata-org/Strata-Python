# Generators (CGEN-6) and coroutines (CGEN-7), also an async comprehension inside a plain
# function.
def gen():
    yield 1


def deleg():
    yield from [1, 2]


async def coro(xs):
    await coro(xs)
    async for x in xs:
        pass
    async with xs:
        pass


def async_genexp(xs):
    return list(x async for x in xs)


def async_listcomp_in_genexp(xss):
    return list([y async for y in xs] for xs in xss)
