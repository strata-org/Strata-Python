# A frame's f_globals, from a traceback, stops with a gap.
def helper():
    return 1

try:
    raise ValueError("x")
except ValueError as e:
    print(e.__traceback__.tb_frame.f_globals["helper"] is helper)
