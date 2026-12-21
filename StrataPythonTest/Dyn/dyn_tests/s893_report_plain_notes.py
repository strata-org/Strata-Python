# Notes that are plain strs: the traceback prints them and runs no code of the program.
e = ValueError("v")
e.add_note("first note")
e.add_note("second")
print("before")
raise e
