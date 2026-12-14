# Test: an exception's text with a line break and backslashes is written escaped on the outcome's line
raise ValueError("a\nb\\ c\\n")
