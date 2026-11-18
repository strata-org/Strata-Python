print("# coding: cp1252")
# A coding declaration must be a comment that starts the line, so CPython 3.12 decodes the
# module as UTF-8: s holds four characters.
s = "café"
print(s, len(s))
