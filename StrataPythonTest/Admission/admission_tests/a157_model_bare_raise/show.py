# A bare raise outside an except body raises again the exception that its caller handles, e.g. a
# lib.Err that outside code caught before it called show, so a model value may reach e.
def show() -> int:
    try:
        raise
    except Exception as e:
        return len(e.args)
