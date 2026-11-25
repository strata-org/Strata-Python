# Two PySpec models that import each other's names in a cycle are rejected before any name is
# resolved, so a chain of model imports never meets a cycle.
import lib

lib.a(10)
