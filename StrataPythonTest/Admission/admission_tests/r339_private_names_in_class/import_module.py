# In a method of Box, CPython imports __helper as the module _Box__helper, which returns 2. The pass
# rejects the import's module name, which its import graph would read as __helper.
class Box:
    def run(self) -> int:
        from __helper import value
        return value()


print(Box().run())
