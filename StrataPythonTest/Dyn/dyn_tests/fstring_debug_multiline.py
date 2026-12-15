# Test: an f-string field that spans lines, which python FILE runs; the CPython tracer still marks every such field with a teardown line, so the program is a gap
x = f"""{1
=}"""
