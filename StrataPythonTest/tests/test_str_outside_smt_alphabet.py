# A string literal with a code point at or above U+30000 (here U+E0067, a tag
# character of subdivision-flag emoji) has no SMT-LIB string, so the
# translation to Core refuses the program as a known limitation.

def tag() -> None:
    s: str = "a\U000E0067b"
    assert s != "ab"
