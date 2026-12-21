# Notes that are a str: the traceback prints their repr(), and runs no code of the program.
e = ValueError("v")
e.__notes__ = "abc"
print("before")
raise e
