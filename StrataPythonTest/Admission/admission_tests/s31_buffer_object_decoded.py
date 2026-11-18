# A class that defines __buffer__ is rejected, so str(B(), "utf-8"), which PyLate v0 models
# without calling __buffer__, is never analysed.
class B:
    def __buffer__(self, flags):
        return flags


s = str(B(), "utf-8")
