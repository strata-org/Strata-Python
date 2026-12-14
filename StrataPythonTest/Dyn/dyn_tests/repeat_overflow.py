# Test: a str or bytes repetition longer than 2**63 - 1 raises OverflowError, as CPython's length check does
n = 2 ** 63
s = "a" * -n
e = "" * (n - 1)
eb = b"" * (n - 1)
r = []
try:
    t = "ab" * (2 ** 62)
except OverflowError as ex:
    r.append(str(ex))
try:
    t = (2 ** 62) * "ab"
except OverflowError as ex:
    r.append(str(ex))
try:
    t = "ab".__mul__(2 ** 62)
except OverflowError as ex:
    r.append(str(ex))
try:
    t = "ab".__rmul__(2 ** 62)
except OverflowError as ex:
    r.append(str(ex))


class S(str):
    pass


try:
    t = S("ab") * (2 ** 62)
except OverflowError as ex:
    r.append(str(ex))
u = "abc"
try:
    u *= 2 ** 62
except OverflowError as ex:
    r.append(str(ex))
try:
    t = b"ab" * (2 ** 62)
except OverflowError as ex:
    r.append(str(ex))
try:
    t = () * (2 ** 70)
except OverflowError as ex:
    r.append(str(ex))
try:
    t = "a" * -(n + 1)
except OverflowError as ex:
    r.append(str(ex))
