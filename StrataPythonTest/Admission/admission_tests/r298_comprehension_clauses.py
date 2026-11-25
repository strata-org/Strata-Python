# A list or set comprehension or a generator expression has one for clause over a name (CMPR-1),
# and a dict comprehension with an async for clause is a coroutine's (CGEN-7).
xs = [(1, 2)]
a = [x + y for x, _ in xs for y in [1]]
b = {x + y for x, _ in xs for y in [1]}
c = sum(x + y for x, _ in xs for y in [1])
d = [x for x, y in xs]
e = {x for x, y in xs}
f = sum(x for x, y in xs)


async def g(it) -> None:
    h = {k: v async for k, v in it for w in [1]}
