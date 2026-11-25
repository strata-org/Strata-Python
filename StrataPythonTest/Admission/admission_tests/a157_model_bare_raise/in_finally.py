# A bare raise in a finally body raises again the exception that a caller handles when the try
# statement ends normally.
def fin() -> None:
    try:
        pass
    finally:
        raise
