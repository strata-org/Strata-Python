# A gate input that prints whether a trace function is set, so that its traced run prints other
# output than its plain run. For the test that inventory_coverage.py reports a traced run that ends
# differently from the plain run (AdmissionTest).
import sys

print(sys.gettrace() is None)
