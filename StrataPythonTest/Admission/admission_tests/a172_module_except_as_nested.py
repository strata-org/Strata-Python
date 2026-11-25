# Reads of a module-level handler's name inside the bodies of the handlers that bind it, before a
# nested handler of the same name ends or inside it, are admitted: CPython reads the bound value.
try:
    raise ValueError("v")
except ValueError as e:
    print(e)
    try:
        raise KeyError("k")
    except KeyError as e:
        print(e)
