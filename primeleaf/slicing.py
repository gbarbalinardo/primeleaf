"""Two-dimensional involutive slicing-tree degeneracies (paper Section 6.4).

Represents rectangular assemblies (r, c)_n of area n = r * c built under two
operations:
  * partial horizontal join ``+`` aligning equal row counts:
    (r, c1) + (r, c2) = (r, c1 + c2),
  * involutive axis transposition ``T`` swapping rows and columns:
    (r, c)^T = (c, r), subject to (A^T)^T = A.

Vertical stacking is derived as (A^T + B^T)^T. Modulo the involution
(A^T)^T = A, every reduced expression has a unique root classification
(primitive tile, untransposed horizontal join E1 + E2, or transposed
horizontal join (E1 + E2)^T), yielding finite area degeneracies g_slice(n).
"""

from __future__ import annotations

from typing import Dict, List, Tuple

from primeleaf.degeneracy import catalan
from primeleaf.primes import is_prime, primes_up_to


def slicing_counts_unit(max_n: int) -> Tuple[List[int], Dict[Tuple[int, int], int]]:
    """Exact counts of reduced slicing trees built from unit squares (1, 1)_1.

    Treats the unit square as transpose-invariant, (1, 1)^T = (1, 1). On 1 x c
    strips this reduces to the Catalan numbers C_{c-1}; summing over all
    factorizations r * c = n gives g_slice_unit(n). For every n >= 2,
    g_slice_unit(n) >= 2 * C_{n-1} with equality if and only if n is prime
    (primes admit only one-dimensional 1 x p and p x 1 strips, whereas every
    composite area opens genuine two-dimensional interiors).
    """
    H: Dict[Tuple[int, int], int] = {}
    total: Dict[Tuple[int, int], int] = {}
    for n in range(1, max_n + 1):
        shapes = [(r, n // r) for r in range(1, n + 1) if n % r == 0]
        for r, c in shapes:
            if r == 1 and c == 1:
                H[(1, 1)] = 0
                total[(1, 1)] = 1
            else:
                H[(r, c)] = sum(
                    total[(r, c1)] * total[(r, c - c1)] for c1 in range(1, c)
                )
        for r, c in shapes:
            if not (r == 1 and c == 1):
                total[(r, c)] = H[(r, c)] + H[(c, r)]
    g = [0] * (max_n + 1)
    for (r, c), val in total.items():
        g[r * c] += val
    return g, total


def slicing_counts_prime_bars(max_n: int) -> Tuple[List[int], Dict[Tuple[int, int], int]]:
    """Exact counts of reduced slicing trees built from prime bars (1, p) and (p, 1).

    Here area 1 has no primitive tiles (matching the vacuum-free multiplication
    trees of Section 2), while each prime p contributes two oriented primitive
    bars (1, p) and (p, 1) = (1, p)^T.
    """
    prime_set = set(primes_up_to(max_n))
    H: Dict[Tuple[int, int], int] = {}
    total: Dict[Tuple[int, int], int] = {}
    for n in range(1, max_n + 1):
        shapes = [(r, n // r) for r in range(1, n + 1) if n % r == 0]
        for r, c in shapes:
            H[(r, c)] = sum(
                total.get((r, c1), 0) * total.get((r, c - c1), 0)
                for c1 in range(1, c)
            )
        for r, c in shapes:
            prim = 1 if ((r == 1 and c in prime_set) or (c == 1 and r in prime_set)) else 0
            total[(r, c)] = prim + H[(r, c)] + H[(c, r)]
    g = [0] * (max_n + 1)
    for (r, c), val in total.items():
        g[r * c] += val
    return g, total


def verify_slicing_primality(max_n: int = 30) -> bool:
    """Verify g_slice_unit(n) - 2 * C_{n-1} == 0 iff n is prime for 2 <= n <= max_n."""
    g, _ = slicing_counts_unit(max_n)
    for n in range(2, max_n + 1):
        excess_2d = g[n] - 2 * catalan(n - 1)
        if is_prime(n):
            if excess_2d != 0:
                return False
        else:
            if excess_2d <= 0:
                return False
    return True
