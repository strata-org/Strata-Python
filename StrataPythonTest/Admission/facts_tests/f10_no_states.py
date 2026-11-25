# A site with no states (a guaranteed TypeError) keeps the module's facts back.
x = None
try:
    y = x + 1
except TypeError:
    y = 0
