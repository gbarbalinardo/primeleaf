"""primeleaf: computational companion to *Prime-Leaf Tree Theory*.

Every quantitative claim in the paper — the degeneracy formulas (Propositions
3.4-3.6), the partition-function identities (Theorem 4.1), the limiting-temperature
ladder (Theorem 4.3), the classical-bootstrap constants (Remark 4.5), the Delange
Tauberian constants (Theorem 4.8), and the branch-point census with its
Jessen-Tornehave density check and spacing statistics (Section 5, Appendix A) — is
reproducible from this package.

Modules
-------
``primeleaf.primes``
    Elementary prime utilities (standard library only).
``primeleaf.degeneracy``
    Microstate counts over an integer and their brute-force verification.
``primeleaf.slicing``
    Two-dimensional involutive slicing-tree degeneracies modulo (A^T)^T = A.
``primeleaf.zeta``
    Partition functions, critical constants, equilibrium thermodynamics, and Tauberian asymptotics (requires ``mpmath``).
``primeleaf.zeros``
    Branch-point census, winding-number check, spacing statistics, static structure factor S(k),
    critical-strip continuation, and dominance Monte Carlo (requires ``numpy``, ``mpmath``).

Command line
------------
``python -m primeleaf --help`` lists subcommands reproducing Appendix A.
"""

from primeleaf.degeneracy import entropy, g_bush, g_tree, g_word, omega
from primeleaf.primes import divisors, factorize, is_prime, primes_up_to
from primeleaf.slicing import slicing_counts_prime_bars, slicing_counts_unit

__version__ = "0.3.0"

__all__ = [
    "__version__",
    "divisors",
    "entropy",
    "factorize",
    "g_bush",
    "g_tree",
    "g_word",
    "is_prime",
    "omega",
    "primes_up_to",
    "slicing_counts_prime_bars",
    "slicing_counts_unit",
]
