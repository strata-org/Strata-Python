# Notes that are an int: the traceback prints their repr(), and runs no code of the program.
e = ValueError("v")
e.__notes__ = 5
print("before")
raise e
