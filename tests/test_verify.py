"""Adversarial pytest suite for complex-seidel-congruence-classes."""
import ast
import json
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT.joinpath("scripts")))

import verify_congruences as vc  # noqa: E402


def test_ast_zero_float_zero_div():
    script = ROOT.joinpath("scripts", "verify_congruences.py")
    res = vc.ast_audit_self(script)
    assert res == {"float_literals": 0, "float_calls": 0, "ast_div_nodes": 0}


def test_frobenius_rejects_perturbed_b7():
    """Adversarial check: perturbing c7 by +8 (flipping b7) MUST fail check_frobenius_on_R."""
    # Valid N=7 matrix: 3 disjoint +i edges -> R(z) = (1-2z^2)^2 * (1 - 7z + 4z^2 + 2z^3)
    R = vc.poly_mul(vc.poly_pow([1, 0, -2], 2), [1, -7, 4, 2])
    assert len(R) == 8
    nok, fok = vc.check_frobenius_on_R(R, 7)
    assert nok and fok
    R_bad = R[:]
    R_bad[7] += 8
    nok2, fok2 = vc.check_frobenius_on_R(R_bad, 7)
    assert nok2 and (not fok2)


def test_frobenius_rejects_N9_b6_anomaly():
    """Adversarial check: at N=9 with b3=b4=b5=0, flipping b6 (+8 on c6) MUST fail Frobenius."""
    # All-1 matrix J_9: R(z) = 1 - 9z (all b3..b9 = 0)
    R = [1, -9, 0, 0, 0, 0, 0, 0, 0, 0]
    nok, fok = vc.check_frobenius_on_R(R, 9)
    assert nok and fok
    R_bad = R[:]
    R_bad[6] += 8  # sets b6 = 1 while b3=b4=b5=b7=b9=0 -> violates r=3 (b11=0) law!
    nok2, fok2 = vc.check_frobenius_on_R(R_bad, 9)
    assert nok2 and (not fok2)


def test_eisenstein_toggle_gadget_exact_leading_terms():
    """Verify exact leading coefficients of T_3..T_8 over Z for Eisenstein mu_3."""
    expected = {3: 6, 4: -9, 5: 18, 6: -27, 7: 54, 8: -81}
    for L, val in expected.items():
        mid = tuple(1 if j % 2 == 0 else -1 for j in range(L - 3))
        tot = [0] * (L + 2)
        for s0 in (1, -1):
            for s1 in (1, -1):
                W = vc.path_W_eis(L, (s0,) + mid + (s1,), L + 1)
                for j in range(L + 2):
                    tot[j] += s0 * s1 * W[j]
        assert all(tot[j] == 0 for j in range(L))
        assert tot[L] == val


def test_gaussian_delta1_exact_leading_terms():
    """Verify exact leading coefficients of Delta1_{2k+1} over Z for Gaussian mu_4."""
    expected = {3: -4, 5: -8, 7: 16, 9: 32, 11: -64}
    for L, val in expected.items():
        _, W_Lp = vc.path_QW_gauss(L, (1,) * (L - 1), L + 1)
        _, W_Lm = vc.path_QW_gauss(L, (-1,) + (1,) * (L - 2), L + 1)
        _, W_sp = vc.path_QW_gauss(L - 1, (1,) * (L - 2), L + 1)
        _, W_sm = vc.path_QW_gauss(L - 1, (-1,) + (1,) * (L - 3), L + 1)
        dW = [(W_Lm[j] - W_Lp[j]) - (W_sm[j] - W_sp[j]) for j in range(L + 2)]
        assert all(dW[j] == 0 for j in range(L))
        assert dW[L] == val


def test_sqrt5_even_d_exact_mod4_lock():
    """Verify that for d=4, 6, 8 (N=5, 9, 13), Newton allows a3 == 2 mod 4 while Frobenius forces 4 | a3."""
    for d in (4, 6, 8):
        N = 2 * d - 3
        m = d - 3
        fac = vc.poly_pow([1, -2, -4], m)
        R_ok = vc.poly_mul(fac, [1, -3, -2 * m * m, 4])
        R_bad = vc.poly_mul(fac, [1, -3, -2 * m * m, 2])
        assert vc.check_frobenius_on_R(R_ok, N) == (True, True)
        assert vc.check_frobenius_on_R(R_bad, N) == (True, False)


def test_verification_report_consistent():
    report_path = ROOT.joinpath("data", "verification_report.json")
    assert report_path.exists()
    data = json.loads(report_path.read_text(encoding="utf-8"))
    assert data["ast_audit"] == {"float_literals": 0, "float_calls": 0, "ast_div_nodes": 0}
    assert data["constructive_bijections"]["theorem_A_mu3_e4"]["realized"] == 19683
    assert data["constructive_bijections"]["theorem_B_mu4_even_e5"]["realized"] == 4096
    assert data["constructive_bijections"]["theorem_C_mu4_odd_e5"]["realized"] == 32768
    assert data["frobenius_degree19_and_finite_n"]["finite_N_anomalies"]["N9_mod16"]["realized"] == 192
    for n_odd in (11, 13, 15, 17, 19, 21, 23, 25):
        assert data["frobenius_degree19_and_finite_n"]["finite_N_anomalies"][f"N{n_odd}_mod16"]["realized"] == 256
    assert data["total_exact_assertions"] > 69000
