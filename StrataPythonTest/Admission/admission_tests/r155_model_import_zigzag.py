# A chain of model imports that goes back and forth between two models, and ends at a denied
# member, is rejected too: the two models import each other in a cycle.
import lib

lib.a(10)
