"""Tests for v0.3.0 discoveries: structure factor S(k), thermodynamics, slicing, critical strip."""

from pathlib import Path

import mpmath as mp
import numpy as np
import pytest

from primeleaf import slicing, zeros, zeta


def test_slicing_unit_and_primality():
    g_u, by_shape = slicing.slicing_counts_unit(16)
    assert g_u[1:13] == [1, 2, 4, 12, 28, 100, 264, 948, 2924, 10360, 33592, 124400]
    assert [by_shape[(1, c)] for c in range(1, 7)] == [1, 1, 2, 5, 14, 42]
    assert [by_shape[(k, k)] for k in range(1, 5)] == [1, 2, 64, 19450]
    assert slicing.verify_slicing_primality(24)


def test_slicing_prime_bars():
    g_p, by_shape = slicing.slicing_counts_prime_bars(13)
    assert g_p[2:14] == [2, 2, 4, 6, 16, 18, 56, 80, 236, 246, 1148, 1114]
    # Composite 12 has more prime-bar slicing trees than larger prime 13
    assert g_p[12] > g_p[13]
    assert by_shape[(2, 3)] == by_shape[(3, 2)] == 5


def test_thermodynamics_scaling():
    # Tree gas: U ~ (beta - sigma*)^{-1/2}, C ~ (beta - sigma*)^{-3/2}
    st = float(zeta.critical_exponents(dps=20)["sigma_tree"])
    r1 = zeta.thermodynamics(st + 1e-2, model="tree", dps=20)
    r2 = zeta.thermodynamics(st + 1e-3, model="tree", dps=20)
    # Scaling ratio over a decade in (beta - sigma*): sqrt(10) ~ 3.16 for U, 10^1.5 ~ 31.6 for C
    assert 2.5 < r2["U"] / r1["U"] < 3.6
    assert 25.0 < r2["C"] / r1["C"] < 36.0
    # Pole gas (word): U ~ (beta - sigma_W)^{-1}, C ~ (beta - sigma_W)^{-2}
    sw = float(zeta.critical_exponents(dps=20)["sigma_word"])
    w1 = zeta.thermodynamics(sw + 1e-2, model="word", dps=20)
    w2 = zeta.thermodynamics(sw + 1e-3, model="word", dps=20)
    assert 9.0 < w2["U"] / w1["U"] < 11.0
    assert 90.0 < w2["C"] / w1["C"] < 110.0


def test_structure_factor_bragg_peaks():
    census = zeros.Census.load(Path("data/zeros_t5000.txt"))
    ords = sorted(float(z.imag) for z in census.zeros)
    peaks = {row["n"]: row for row in zeros.bragg_peaks(ords)}
    # Dominant Bragg peaks at log 2, log 12, log 24, log 4, log 6
    assert peaks[2]["S"] > 450
    assert peaks[12]["S"] > 300
    assert peaks[24]["S"] > 280
    assert peaks[12]["S"] > 4 * peaks[3]["S"]
    # Small-k hyperuniformity suppression vs Poisson = 1
    k_small = np.linspace(0.02, 0.25, 200)
    assert float(zeros.structure_factor(ords, k_small).mean()) < 0.12


def test_critical_strip_roots_verified():
    path = Path("data/critical_strip_t100.txt")
    assert path.exists()
    lines = [l.split() for l in path.read_text().splitlines() if l.strip()]
    assert len(lines) == 10
    # Verify the first two critical-strip roots (Re s < 1) and the missed 1.082 root
    with mp.workdps(22):
        for idx in (0, 1, 2):
            z = mp.mpc(lines[idx][0], lines[idx][1])
            val = zeros.prime_zeta_continued(z, K=70, n_steps=30)
            assert abs(val - mp.mpf("0.25")) < mp.mpf("1e-11")
        assert float(lines[0][0]) < 1.0
        assert float(lines[1][0]) < 1.0
        assert 1.0 < float(lines[2][0]) < 1.26
