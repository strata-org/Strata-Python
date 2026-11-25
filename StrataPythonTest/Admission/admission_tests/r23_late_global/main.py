# A global that only a function of an imported module binds is a first write after that
# module's initialization, which is rejected by design (POMAD §4.9).
from a import setup, get

setup()
n = get()
