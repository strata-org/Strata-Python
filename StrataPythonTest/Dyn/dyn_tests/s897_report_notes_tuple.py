# Notes in a tuple: the traceback prints the str() of each item, and runs no code of the program.
e = ValueError("v")
e.__notes__ = ("a", "b", 3, None, ("x",))
print("before")
raise e
