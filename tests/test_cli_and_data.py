from pathlib import Path

from primeleaf import __version__, zeros
from primeleaf.__main__ import main


def test_version_matches_pyproject():
    pyproject = Path(__file__).resolve().parent.parent / "pyproject.toml"
    assert f'version = "{__version__}"' in pyproject.read_text()


def test_committed_census_data_and_spacings():
    data_path = Path(__file__).resolve().parent.parent / "data" / "zeros_t5000.txt"
    loaded = zeros.Census.load(data_path)
    assert len(loaded.zeros) == 595
    im = loaded.ordinates
    assert im == sorted(im)
    re = loaded.real_parts
    assert 1.26 < min(re) < 1.27
    assert 2.56 < max(re) < 2.57
    stats = zeros.spacing_statistics(loaded.zeros)
    assert abs(stats["mean_gap"] - 8.3905) < 1e-3
    assert abs(stats["cv"] - 0.2585) < 1e-3
    assert abs(stats["min_norm_gap"] - 0.0948) < 1e-3
    assert abs(stats["frac_below_half"] - 0.0808) < 1e-3
    assert abs(stats["number_variance"][1] - 0.198) < 0.01
    assert abs(stats["number_variance"][5] - 0.572) < 0.01
    assert abs(stats["number_variance"][10] - 0.701) < 0.01


def test_cli_smoke(capsys):
    assert main(["verify-combinatorics", "--limit", "200"]) == 0
    out = capsys.readouterr().out
    assert "OK" in out

    assert main(["spacings", "--file", "data/zeros_t5000.txt"]) == 0
    out = capsys.readouterr().out
    assert "count=595" in out
    assert "GUE=" in out
