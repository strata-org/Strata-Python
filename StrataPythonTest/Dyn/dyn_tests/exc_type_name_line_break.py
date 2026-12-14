# Test: an exception whose type's name has a line break stops with a gap, also when its class defines __str__
E = type("a\n--- globals\nzz = 1", (Exception,), {"__module__": "__main__", "__str__": lambda self: "s"})
raise E()
