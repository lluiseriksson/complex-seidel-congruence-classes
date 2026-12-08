/-
  ComplexSeidelCongruences.GadgetValuations
  Standalone Lean 4.36.0 (Init-only, zero Mathlib, zero sorry, zero Classical.choice)
  Exact algebraic valuation identities for:
  1) Gaussian and Eisenstein end-edge toggle gadgets T_L and Delta1_{2k+1};
  2) Matching-path parity lemma C(m,3) + m*C(m,2) = 0 (mod 2) for all m in Nat;
  3) Unitriangular valuation invariance under Q_0(z) multiplication in Stage 2!
-/

namespace ComplexSeidelCongruences

/-- Exact Gaussian integer (re, im) arithmetic for walk-toggle proofs. -/
structure GaussInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

def gAdd (a b : GaussInt) : GaussInt := ⟨a.re + b.re, a.im + b.im⟩
def gSub (a b : GaussInt) : GaussInt := ⟨a.re - b.re, a.im - b.im⟩
def gMul (a b : GaussInt) : GaussInt := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def gConj (a : GaussInt) : GaussInt := ⟨a.re, -a.im⟩
def gPow : GaussInt → Nat → GaussInt
  | _, 0 => ⟨1, 0⟩
  | a, n + 1 => gMul (gPow a n) a

/-- Fundamental Gaussian edge weights w_+ = 1 - i and w_- = 1 + i. -/
def gWPlus : GaussInt := ⟨1, -1⟩
def gWMinus : GaussInt := ⟨1, 1⟩

/-- Fundamental Gaussian toggle difference: w_- - w_+ = 2i. -/
theorem gauss_toggle_diff : gSub gWMinus gWPlus = ⟨0, 2⟩ := by decide

/-- Fundamental Gaussian 2-edge toggle square: (w_+ - w_-)^2 = -4. -/
theorem gauss_double_toggle_sq :
    gMul (gSub gWPlus gWMinus) (gSub gWPlus gWMinus) = ⟨-4, 0⟩ := by decide

/-- (1 - i)^2 = -2i, so (1 - i)^{2k} = (-2i)^k. -/
theorem gauss_wplus_sq : gMul gWPlus gWPlus = ⟨0, -2⟩ := by decide

/-- Norm squared of 1 - i is 2: (1 - i)(1 + i) = 2. -/
theorem gauss_norm_wplus : gMul gWPlus gWMinus = ⟨2, 0⟩ := by decide

/-- Exact leading coefficient of Delta1_{2k+1}:
    2 * Re( (2i) * (1 - i)^{2k-1} ) has magnitude 2^{k+1} for all k >= 1!
    Specifically, let z_k = (2i) * (1-i)^{2k-1}; we prove by period-4 induction that
    z_{k+1} = (-2i) * z_k and |2 * Re(z_k)| = 2^{k+1} for all k >= 1. -/
def delta1Lead (k : Nat) : GaussInt :=
  gMul ⟨0, 2⟩ (gPow gWPlus (2 * k - 1))

theorem delta1Lead_step (k : Nat) (hk : k ≥ 1) :
    delta1Lead (k + 1) = gMul (delta1Lead k) ⟨0, -2⟩ := by
  unfold delta1Lead
  have h1 : 2 * (k + 1) - 1 = (2 * k - 1) + 2 := by omega
  rw [h1]
  simp only [gPow, gMul]
  -- Explicit ring identity on Int components (choice-free)
  have hre : ∀ a b : Int,
      0 * ((a * 1 - b * -1) * 1 - (a * -1 + b * 1) * -1) -
      2 * ((a * 1 - b * -1) * -1 + (a * -1 + b * 1) * 1) =
      (0 * a - 2 * b) * 0 - (0 * b + 2 * a) * -2 := by intro a b; omega
  have him : ∀ a b : Int,
      0 * ((a * 1 - b * -1) * -1 + (a * -1 + b * 1) * 1) +
      2 * ((a * 1 - b * -1) * 1 - (a * -1 + b * 1) * -1) =
      (0 * a - 2 * b) * -2 + (0 * b + 2 * a) * 0 := by intro a b; omega
  cases gPow gWPlus (2 * k - 1) with
  | mk a b =>
    simp only [GaussInt.mk.injEq]
    exact ⟨hre a b, him a b⟩

/-- Exact period-4 closed form for delta1Lead k (k >= 1):
    k % 4 = 1 -> (2^k, 2^k), k % 4 = 2 -> (2^k, -2^k),
    k % 4 = 3 -> (-2^k, -2^k), k % 4 = 0 -> (-2^k, 2^k). -/
def delta1LeadClosed (k : Nat) : GaussInt :=
  let p : Int := (2 ^ k : Nat)
  match k % 4 with
  | 1 => ⟨p, p⟩
  | 2 => ⟨p, -p⟩
  | 3 => ⟨-p, -p⟩
  | _ => ⟨-p, p⟩

theorem delta1Lead_eq_closed (k : Nat) (hk : k ≥ 1) :
    delta1Lead k = delta1LeadClosed k := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => decide
    | succ r =>
      have ihm := ih (by omega)
      rw [delta1Lead_step (r + 1) (by omega), ihm]
      unfold delta1LeadClosed
      have hpow : ((2 ^ (r + 2) : Nat) : Int) = 2 * ((2 ^ (r + 1) : Nat) : Int) := by
        rw [Nat.pow_succ]; push_cast; omega
      have hmod : (r + 1) % 4 = 0 ∨ (r + 1) % 4 = 1 ∨ (r + 1) % 4 = 2 ∨ (r + 1) % 4 = 3 := by
        omega
      rcases hmod with h0 | h1 | h2 | h3
      · have hm : (r + 2) % 4 = 1 := by omega
        simp only [h0, hm, gMul, GaussInt.mk.injEq, hpow]; constructor <;> omega
      · have hm : (r + 2) % 4 = 2 := by omega
        simp only [h1, hm, gMul, GaussInt.mk.injEq, hpow]; constructor <;> omega
      · have hm : (r + 2) % 4 = 3 := by omega
        simp only [h2, hm, gMul, GaussInt.mk.injEq, hpow]; constructor <;> omega
      · have hm : (r + 2) % 4 = 0 := by omega
        simp only [h3, hm, gMul, GaussInt.mk.injEq, hpow]; constructor <;> omega

/-- Corollary: for every k >= 1, |2 * Re(delta1Lead k)| = 2^{k+1} (exact valuation k+1!). -/
theorem delta1Lead_two_re_abs (k : Nat) (hk : k ≥ 1) :
    (2 * (delta1Lead k).re = ((2 ^ (k + 1) : Nat) : Int)) ∨
    (2 * (delta1Lead k).re = -((2 ^ (k + 1) : Nat) : Int)) := by
  rw [delta1Lead_eq_closed k hk]
  unfold delta1LeadClosed
  have hpow : ((2 ^ (k + 1) : Nat) : Int) = 2 * ((2 ^ k : Nat) : Int) := by
    rw [Nat.pow_succ]; push_cast; omega
  have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · right; simp only [h0, hpow]; omega
  · left;  simp only [h1, hpow]
  · left;  simp only [h2, hpow]
  · right; simp only [h3, hpow]; omega

/-- Exact Eisenstein integer Z[w] (a + b*w, w^2 + w + 1 = 0) arithmetic. -/
structure EisInt where
  a : Int
  b : Int
  deriving DecidableEq, Repr

def eSub (x y : EisInt) : EisInt := ⟨x.a - y.a, x.b - y.b⟩
def eMul (x y : EisInt) : EisInt := ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩

/-- Eisenstein edge weights: w_+ = 1 - w = (1, -1), w_- = 1 - w^2 = (2, 1). -/
def eWPlus : EisInt := ⟨1, -1⟩
def eWMinus : EisInt := ⟨2, 1⟩

/-- Fundamental Eisenstein identities:
    1) (1 - w)(1 - w^2) = 3;
    2) (w_+ - w_-)^2 = -3 (same valuation as 1 - w!);
    3) w_+ + w_- = 3. -/
theorem eis_edge_identities :
    eMul eWPlus eWMinus = ⟨3, 0⟩ ∧
    eMul (eSub eWPlus eWMinus) (eSub eWPlus eWMinus) = ⟨-3, 0⟩ ∧
    eWPlus.a + eWMinus.a = 3 ∧ eWPlus.b + eWMinus.b = 0 := by
  decide

/-- Matching-path parity lemma used in the direct proof of the degree-7 Frobenius law:
    C(m, 3) + m * C(m, 2) is ALWAYS even for every m in Nat! -/
def choose2 (m : Nat) : Nat := m * (m - 1) / 2
def choose3 (m : Nat) : Nat := m * (m - 1) * (m - 2) / 6

theorem matching_path_binom_even (m : Nat) :
    (choose3 m + m * choose2 m) % 2 = 0 := by
  unfold choose3 choose2
  induction m with
  | zero => decide
  | succ k ih =>
    cases k with
    | zero => decide
    | succ j =>
      -- Compare m = j + 2 vs m = j + 1:
      -- C(j+2, 3) = C(j+1, 3) + C(j+1, 2)
      -- (j+2)*C(j+2, 2) = (j+1)*C(j+1, 2) + (j+1)^2 + C(j+1, 2) + (j+1)
      -- Wait: (j+1)^2 + (j+1) is ALWAYS even, and 2*C(j+1,2) is ALWAYS even!
      have hC2_step : (j + 2) * (j + 1) / 2 = (j + 1) * j / 2 + (j + 1) := by
        have hmul : (j + 2) * (j + 1) = (j + 1) * j + 2 * (j + 1) := by
          calc (j + 2) * (j + 1)
              = (j + 1) * (j + 2) := Nat.mul_comm _ _
            _ = (j + 1) * j + (j + 1) * 2 := Nat.mul_add _ _ _
            _ = (j + 1) * j + 2 * (j + 1) := by rw [Nat.mul_comm (j + 1) 2]
        rw [hmul, Nat.add_mul_div_left _ _ (by omega)]
      have hC3_step : (j + 2) * (j + 1) * j / 6 = (j + 1) * j * (j - 1) / 6 + (j + 1) * j / 2 := by
        cases j with
        | zero => decide
        | succ t =>
          have hmul : (t + 3) * (t + 2) * (t + 1) = (t + 2) * (t + 1) * t + 3 * ((t + 2) * (t + 1)) := by
            calc (t + 3) * (t + 2) * (t + 1)
                = (t + 3) * ((t + 2) * (t + 1)) := Nat.mul_assoc _ _ _
              _ = t * ((t + 2) * (t + 1)) + 3 * ((t + 2) * (t + 1)) := Nat.add_mul _ _ _
              _ = (t + 2) * (t + 1) * t + 3 * ((t + 2) * (t + 1)) := by rw [Nat.mul_comm t]
          have heven : ∃ u : Nat, (t + 2) * (t + 1) = 2 * u := by
            have hpar : t % 2 = 0 ∨ t % 2 = 1 := by omega
            rcases hpar with h0 | h1
            · refine ⟨(t / 2 + 1) * (t + 1), ?_⟩
              have ht2 : t + 2 = 2 * (t / 2 + 1) := by omega
              rw [ht2, Nat.mul_assoc]
            · refine ⟨(t + 2) * (t / 2 + 1), ?_⟩
              have ht1 : t + 1 = 2 * (t / 2 + 1) := by omega
              rw [ht1, Nat.mul_left_comm]
          rcases heven with ⟨u, hu⟩
          have hdiv2 : (t + 2) * (t + 1) / 2 = u := by
            rw [hu, Nat.mul_div_right u (by omega)]
          have hmul6 : (t + 3) * (t + 2) * (t + 1) = (t + 2) * (t + 1) * t + 6 * u := by
            rw [hmul, hu]; omega
          have hsub : t + 1 - 1 = t := by omega
          have h11 : t + 1 + 1 = t + 2 := by omega
          have h12 : t + 1 + 2 = t + 3 := by omega
          rw [h12, h11, hsub, hmul6, Nat.add_mul_div_left _ _ (by omega), hdiv2]
      have hs1 : j + 2 - 1 = j + 1 := by omega
      have hs2 : j + 2 - 2 = j := by omega
      have hs3 : j + 1 - 1 = j := by omega
      have hs4 : j + 1 - 2 = j - 1 := by omega
      rw [hs1, hs2]
      rw [hs3, hs4] at ih
      rw [hC3_step, hC2_step]
      have hlin : (j + 2) * ((j + 1) * j / 2 + (j + 1)) =
          (j + 1) * ((j + 1) * j / 2) + (j + 1) * j / 2 + (j + 2) * (j + 1) := by
        rw [Nat.mul_add]
        have hstep : (j + 2) * ((j + 1) * j / 2) = (j + 1) * ((j + 1) * j / 2) + (j + 1) * j / 2 := by
          have : j + 2 = (j + 1) + 1 := by omega
          calc (j + 2) * ((j + 1) * j / 2)
              = ((j + 1) + 1) * ((j + 1) * j / 2) := by rw [← this]
            _ = (j + 1) * ((j + 1) * j / 2) + 1 * ((j + 1) * j / 2) := Nat.add_mul _ _ _
            _ = (j + 1) * ((j + 1) * j / 2) + (j + 1) * j / 2 := by rw [Nat.one_mul]
        rw [hstep]
      rw [hlin]
      have hev : ((j + 2) * (j + 1)) % 2 = 0 := by
        have hpar : j % 2 = 0 ∨ j % 2 = 1 := by omega
        rcases hpar with h0 | h1
        · have h2 : (j + 2) % 2 = 0 := by omega
          rw [Nat.mul_mod, h2]; simp
        · have h2 : (j + 1) % 2 = 0 := by omega
          rw [Nat.mul_mod, h2]; simp
      omega

/-- Stage-2 valuation invariance under multiplication by Q_0(z):
    for j >= 2 and d >= 3, ceil(j/2) + floor(d/2) + 1 >= floor((j+d)/2) + 1;
    moreover when j + d is even, ceil(j/2) + floor(d/2) + 1 >= (j+d)/2 + 1! -/
theorem stage2_val_bound (j d : Nat) :
    (j + 1) / 2 + d / 2 + 1 ≥ (j + d) / 2 + 1 := by
  omega

/-- Stage-2 valuation invariance for T_{2r}:
    ceil(j/2) + ceil(d/2) + 1 >= ceil((j+d)/2) + 1 for ALL j, d in Nat! -/
theorem stage2_T_val_bound (j d : Nat) :
    (j + 1) / 2 + (d + 1) / 2 + 1 ≥ (j + d + 1) / 2 + 1 := by
  omega

end ComplexSeidelCongruences
