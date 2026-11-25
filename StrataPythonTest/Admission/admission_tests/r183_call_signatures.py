# A call of a builtin, or of a method of a builtin value or class that the syntax shows, must bind
# a form that the list gives it (unmodelled-builtin, unmodelled-member): sorted takes key only by
# keyword, len one argument, min no default=, str.split at most two, and a call through the class
# passes the receiver first, so str.join(", ") lacks the iterable and dict.fromkeys() its keys. A
# keyword that a call gives twice binds no form, e.g. key in sorted(xs, key=None, **{"key": None}).
xs = [3, 1]
print(sorted(xs, len), len(), min(xs, default=0), "a,b".split(",", 1, 2))
print(str.join(", "), dict.fromkeys())
print(sorted(xs, key=None, **{"key": None}))
