# Notes that are None: the traceback prints their repr(), and runs no code of the program.
e = ValueError("v")
e.__notes__ = None
print("before")
raise e
