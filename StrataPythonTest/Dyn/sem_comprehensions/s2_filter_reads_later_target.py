# The first clause's filter reads y, which only the second clause binds.
def f():
    y = True
    try:
        d = {x: y for x in [0] if y for y in [1]}
        print("ok", d)
    except UnboundLocalError as e:
        print("UnboundLocalError", e)
    except NameError as e:
        print("NameError", e)

f()
