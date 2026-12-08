/-
  ComplexSeidelCongruences.CongruenceExponents
  Standalone Lean 4.36.0 (Init-only, zero Mathlib, zero sorry, zero Classical.choice)
  Exact all-e Newton/Frobenius congruence exponent identities, explicit vertex budgets,
  and cross-family comparisons across mu_2, mu_4, and odd-prime mu_p Seidel matrices.
-/

namespace ComplexSeidelCongruences

/-- Ceiling division by 2 on Nat: ceil(n / 2) = (n + 1) / 2. -/
def ceilDiv2 (n : Nat) : Nat := (n + 1) / 2

/-- Recursive sum of f(j) for j = a, a+1, ..., a+len-1. -/
def sumRange (a len : Nat) (f : Nat → Nat) : Nat :=
  match len with
  | 0 => 0
  | k + 1 => sumRange a k f + f (a + k)

/-- Odd-prime mu_p Newton exponent sum: sum_{j=3}^{2e-1} (e - ceil((j-1)/2)) = (e - 1)^2. -/
def oddPrimeNewtonSum (e : Nat) : Nat :=
  if e < 2 then 0 else sumRange 3 (2 * e - 3) (fun j => e - ceilDiv2 (j - 1))

/-- Gaussian mu_4 even-N Newton exponent sum: sum_{j=3}^{2e-2} (e - ceil(j/2)) = (e - 2)(e - 1). -/
def gaussEvenNewtonSum (e : Nat) : Nat :=
  if e < 3 then 0 else sumRange 3 (2 * e - 4) (fun j => e - ceilDiv2 j)

/-- Gaussian mu_4 odd-N Frobenius constraint count: floor((e - 2)/2) for e >= 2. -/
def frobConstraintCount (e : Nat) : Nat :=
  if e < 2 then 0 else (e - 2) / 2

/-- Gaussian mu_4 odd-N exact congruence exponent: (e - 1)^2 - floor((e - 2)/2). -/
def gaussOddExactExp (e : Nat) : Nat :=
  if e < 2 then 0 else (e - 1) * (e - 1) - (e - 2) / 2

/-- Real mu_2 even-N Greaves-Yatsyna-Phan exponent: C(e - 2, 2). -/
def realEvenExp (e : Nat) : Nat :=
  if e < 2 then 0 else (e - 2) * (e - 3) / 2

/-- Real mu_2 odd-N Greaves-Yatsyna-Phan exponent: C(e - 2, 2) + 1 for e >= 3. -/
def realOddExp (e : Nat) : Nat :=
  if e < 3 then 0 else (e - 2) * (e - 3) / 2 + 1

/-- Sum of shifted terms helper: sumRange a len (fun j => f j + 1) = sumRange a len f + len. -/
theorem sumRange_add_one (a len : Nat) (f : Nat → Nat) :
    sumRange a len (fun j => f j + 1) = sumRange a len f + len := by
  induction len with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange, ih]
    omega

/-- Pointwise congruence for sumRange. -/
theorem sumRange_congr (a len : Nat) (f g : Nat → Nat)
    (h : ∀ j, a ≤ j → j < a + len → f j = g j) :
    sumRange a len f = sumRange a len g := by
  induction len with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    have h1 : sumRange a k f = sumRange a k g :=
      ih (fun j hj1 hj2 => h j hj1 (Nat.lt_succ_of_lt hj2))
    have h2 : f (a + k) = g (a + k) := h (a + k) (Nat.le_add_right a k) (Nat.lt_succ_self (a + k))
    rw [h1, h2]

/-- Exact closed form for the odd-prime mu_p (and odd-N Gaussian) Newton exponent sum:
    sum_{j=3}^{2e-1} (e - ceil((j-1)/2)) = (e - 1)^2 for all e >= 1. -/
theorem oddPrimeNewtonSum_eq_sq (e : Nat) (he : e ≥ 1) :
    oddPrimeNewtonSum e = (e - 1) * (e - 1) := by
  induction e with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => decide
    | succ m =>
      -- e = m + 2 >= 2
      have ih' : oddPrimeNewtonSum (m + 1) = m * m := ih (by omega)
      unfold oddPrimeNewtonSum at ih' ⊢
      cases m with
      | zero => decide
      | succ k =>
        -- e = k + 3, prev = k + 2 >= 2
        have hlt1 : ¬ (k + 3 < 2) := by omega
        have hlt2 : ¬ (k + 2 < 2) := by omega
        simp only [hlt1, hlt2, ↓reduceIte] at ih' ⊢
        have hsub1 : k + 1 + 1 + 1 - 1 = k + 2 := by omega
        rw [hsub1]
        have ih'' : sumRange 3 (2 * (k + 2) - 3) (fun j => k + 2 - ceilDiv2 (j - 1)) = (k + 1) * (k + 1) := by
          have : k + 1 + 1 = k + 2 := by omega
          simpa only [this] using ih'
        have hlen : 2 * (k + 3) - 3 = (2 * (k + 2) - 3) + 2 := by omega
        have hn3 : k + 1 + 1 + 1 = k + 3 := by omega
        rw [hn3, hlen]
        simp only [sumRange]
        have h1 : sumRange 3 (2 * (k + 2) - 3) (fun j => k + 3 - ceilDiv2 (j - 1))
            = sumRange 3 (2 * (k + 2) - 3) (fun j => (k + 2 - ceilDiv2 (j - 1)) + 1) := by
          apply sumRange_congr
          intro j hj1 hj2
          unfold ceilDiv2
          omega
        rw [h1, sumRange_add_one, ih'']
        have ht1 : k + 3 - ceilDiv2 (3 + (2 * (k + 2) - 3) - 1) = 1 := by
          unfold ceilDiv2; omega
        have ht2 : k + 3 - ceilDiv2 (3 + (2 * (k + 2) - 3 + 1) - 1) = 1 := by
          unfold ceilDiv2; omega
        rw [ht1, ht2]
        have hm1 : (k + 2) * (k + 2) = (k + 1) * (k + 1) + (2 * (k + 2) - 3) + 1 + 1 := by
          have ha : (k + 2) * (k + 2) = k * k + 4 * k + 4 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
          have hb : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
          omega
        omega

/-- Exact closed form for the Gaussian mu_4 even-N Newton exponent sum:
    sum_{j=3}^{2e-2} (e - ceil(j/2)) = (e - 2) * (e - 1) for all e >= 2. -/
theorem gaussEvenNewtonSum_eq_prod (e : Nat) (he : e ≥ 2) :
    gaussEvenNewtonSum e = (e - 2) * (e - 1) := by
  induction e with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => omega
    | succ m =>
      cases m with
      | zero => decide
      | succ k =>
        -- e = k + 3 >= 3
        have ih' : gaussEvenNewtonSum (k + 2) = k * (k + 1) := ih (by omega)
        unfold gaussEvenNewtonSum at ih' ⊢
        cases k with
        | zero => decide
        | succ r =>
          -- e = r + 4, prev = r + 3 >= 3
          have hlt1 : ¬ (r + 4 < 3) := by omega
          have hlt2 : ¬ (r + 3 < 3) := by omega
          simp only [hlt1, hlt2, ↓reduceIte] at ih' ⊢
          have hs1 : r + 1 + 1 + 1 + 1 - 2 = r + 2 := by omega
          have hs2 : r + 1 + 1 + 1 + 1 - 1 = r + 3 := by omega
          have hs3 : r + 1 + 1 + 1 - 2 = r + 1 := by omega
          have hs4 : r + 1 + 1 + 1 - 1 = r + 2 := by omega
          rw [hs1, hs2]
          have ih'' : sumRange 3 (2 * (r + 3) - 4) (fun j => r + 3 - ceilDiv2 j) = (r + 1) * (r + 2) := by
            have : r + 1 + 1 = r + 2 := by omega
            simpa only [this] using ih'
          have hlen : 2 * (r + 4) - 4 = (2 * (r + 3) - 4) + 2 := by omega
          rw [hlen]
          simp only [sumRange]
          have h1 : sumRange 3 (2 * (r + 3) - 4) (fun j => r + 4 - ceilDiv2 j)
              = sumRange 3 (2 * (r + 3) - 4) (fun j => (r + 3 - ceilDiv2 j) + 1) := by
            apply sumRange_congr
            intro j hj1 hj2
            unfold ceilDiv2; omega
          rw [h1, sumRange_add_one, ih'']
          have ht1 : r + 4 - ceilDiv2 (3 + (2 * (r + 3) - 4)) = 1 := by
            unfold ceilDiv2; omega
          have ht2 : r + 4 - ceilDiv2 (3 + (2 * (r + 3) - 4 + 1)) = 1 := by
            unfold ceilDiv2; omega
          rw [ht1, ht2]
          have hm1 : (r + 2) * (r + 3) = (r + 1) * (r + 2) + (2 * (r + 3) - 4) + 1 + 1 := by
            have ha : (r + 2) * (r + 3) = r * r + 5 * r + 6 := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
            have hb : (r + 1) * (r + 2) = r * r + 3 * r + 2 := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
            omega
          omega

/-- Exact count of Frobenius constraints at modulus 2^e:
    number of integers r >= 2 with 4r - 1 <= 2e - 1 equals floor((e - 2)/2) for e >= 2. -/
theorem frob_constraint_range (e r : Nat) (he : e ≥ 2) :
    (2 ≤ r ∧ 4 * r - 1 ≤ 2 * e - 1) ↔ (2 ≤ r ∧ r ≤ 1 + (e - 2) / 2) := by
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

/-- Exact values of Gaussian odd-N exponent for e = 1..8: 0, 1, 4, 8, 15, 23, 34, 46. -/
theorem gaussOddExactExp_values :
    gaussOddExactExp 1 = 0 ∧
    gaussOddExactExp 2 = 1 ∧
    gaussOddExactExp 3 = 4 ∧
    gaussOddExactExp 4 = 8 ∧
    gaussOddExactExp 5 = 15 ∧
    gaussOddExactExp 6 = 23 ∧
    gaussOddExactExp 7 = 34 ∧
    gaussOddExactExp 8 = 46 := by
  decide

/-- Exact values of Gaussian even-N exponent for e = 1..8: 0, 0, 2, 6, 12, 20, 30, 42. -/
theorem gaussEvenNewtonSum_values :
    gaussEvenNewtonSum 1 = 0 ∧
    gaussEvenNewtonSum 2 = 0 ∧
    gaussEvenNewtonSum 3 = 2 ∧
    gaussEvenNewtonSum 4 = 6 ∧
    gaussEvenNewtonSum 5 = 12 ∧
    gaussEvenNewtonSum 6 = 20 ∧
    gaussEvenNewtonSum 7 = 30 ∧
    gaussEvenNewtonSum 8 = 42 := by
  decide

/-- Strict separation between Gaussian odd-N and Gaussian even-N exponents for all e >= 2:
    gaussOddExactExp e > gaussEvenNewtonSum e. -/
theorem gaussOdd_gt_gaussEven (e : Nat) (he : e ≥ 2) :
    gaussOddExactExp e > gaussEvenNewtonSum e := by
  rw [gaussEvenNewtonSum_eq_prod e he]
  unfold gaussOddExactExp
  have hlt : ¬ (e < 2) := by omega
  simp only [hlt, ↓reduceIte]
  have hsq : (e - 1) * (e - 1) = (e - 2) * (e - 1) + (e - 1) := by
    have h1 : e - 1 = (e - 2) + 1 := by omega
    calc (e - 1) * (e - 1) = ((e - 2) + 1) * (e - 1) := by rw [← h1]
      _ = (e - 2) * (e - 1) + 1 * (e - 1) := Nat.add_mul (e - 2) 1 (e - 1)
      _ = (e - 2) * (e - 1) + (e - 1) := by rw [Nat.one_mul]
  omega

/-- Strict Frobenius deficit for all e >= 4:
    gaussOddExactExp e < oddPrimeNewtonSum e. -/
theorem gaussOdd_lt_newton (e : Nat) (he : e ≥ 4) :
    gaussOddExactExp e < oddPrimeNewtonSum e := by
  rw [oddPrimeNewtonSum_eq_sq e (by omega)]
  unfold gaussOddExactExp
  have hlt : ¬ (e < 2) := by omega
  simp only [hlt, ↓reduceIte]
  have hpos : (e - 2) / 2 ≥ 1 := by omega
  have hsq : (e - 1) * (e - 1) ≥ 9 := by
    have : e - 1 ≥ 3 := by omega
    exact Nat.mul_le_mul this this
  omega

/-- Strict separation of Gaussian even-N over real odd-N (Greaves-Yatsyna-Phan) for all e >= 3:
    gaussEvenNewtonSum e >= realOddExp e, and strictly greater for all e >= 4. -/
theorem gaussEven_gt_realOdd (e : Nat) (he : e ≥ 4) :
    gaussEvenNewtonSum e > realOddExp e := by
  rw [gaussEvenNewtonSum_eq_prod e (by omega)]
  unfold realOddExp
  have hlt : ¬ (e < 3) := by omega
  simp only [hlt, ↓reduceIte]
  have h1 : (e - 2) * (e - 3) ≤ (e - 2) * (e - 1) := by
    apply Nat.mul_le_mul_left
    omega
  have h2 : (e - 2) * (e - 1) ≥ 6 := by
    have ha : e - 2 ≥ 2 := by omega
    have hb : e - 1 ≥ 3 := by omega
    exact Nat.mul_le_mul ha hb
  omega

/-- Explicit sum of path lengths sum_{L=3}^{2e-1} L = 2e^2 - e - 3 for all e >= 2. -/
theorem path_length_budget_sum (e : Nat) (he : e ≥ 2) :
    sumRange 3 (2 * e - 3) (fun L => L) = 2 * e * e - e - 3 := by
  induction e with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => omega
    | succ m =>
      cases m with
      | zero => decide
      | succ k =>
        have ih' : sumRange 3 (2 * (k + 2) - 3) (fun L => L) = 2 * (k + 2) * (k + 2) - (k + 2) - 3 :=
          ih (by omega)
        have hlen : 2 * (k + 3) - 3 = (2 * (k + 2) - 3) + 2 := by omega
        rw [hlen]
        simp only [sumRange, ih']
        have hexp1 : 2 * (k + 3) * (k + 3) = 2 * (k * k) + 12 * k + 18 := by
          have ha : (k + 3) * (k + 3) = k * k + 6 * k + 9 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
          rw [Nat.mul_assoc, ha, Nat.mul_add, Nat.mul_add]; omega
        have hexp2 : 2 * (k + 2) * (k + 2) = 2 * (k * k) + 8 * k + 8 := by
          have ha : (k + 2) * (k + 2) = k * k + 4 * k + 4 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
          rw [Nat.mul_assoc, ha, Nat.mul_add, Nat.mul_add]; omega
        have hn1 : k + 1 + 1 + 1 = k + 3 := by omega
        rw [hn1, hexp1, hexp2]
        omega

/-- Elementary power-of-p inequality used in LTE (1 + p*g)^{p^{e-1}} = 1 mod p^e:
    for every prime p >= 2 and every t >= 0, p^t >= t + 1. -/
theorem pow_ge_succ (p t : Nat) (hp : p ≥ 2) : p ^ t ≥ t + 1 := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    have hmul : p ^ k * p ≥ (k + 1) * 2 := Nat.mul_le_mul ih hp
    omega

end ComplexSeidelCongruences
