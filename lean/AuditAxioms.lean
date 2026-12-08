/-
  AuditAxioms: verify every theorem across all 4 modules uses ZERO sorryAx,
  ZERO Classical.choice, and ZERO Lean.ofReduceBool.
-/
import ComplexSeidelCongruences.CongruenceExponents
import ComplexSeidelCongruences.FrobeniusAlgebra
import ComplexSeidelCongruences.GadgetValuations
import ComplexSeidelCongruences.EquiangularAndTraceCerts

open ComplexSeidelCongruences

-- Module 1: CongruenceExponents (11 theorems)
#print axioms sumRange_add_one
#print axioms sumRange_congr
#print axioms oddPrimeNewtonSum_eq_sq
#print axioms gaussEvenNewtonSum_eq_prod
#print axioms frob_constraint_range
#print axioms gaussOddExactExp_values
#print axioms gaussEvenNewtonSum_values
#print axioms gaussOdd_gt_gaussEven
#print axioms gaussOdd_lt_newton
#print axioms gaussEven_gt_realOdd
#print axioms path_length_budget_sum
#print axioms pow_ge_succ

-- Module 2: FrobeniusAlgebra (22 theorems)
#print axioms bool_xor_self
#print axioms bool_xor_comm
#print axioms bool_xor_assoc
#print axioms bool_xor_false_left
#print axioms bool_xor_false_right
#print axioms bool_and_xor_left
#print axioms bool_and_xor_right
#print axioms xorSum_xor
#print axioms xorSum_congr
#print axioms xorSum_succ_zero
#print axioms polyMul_add_left
#print axioms polyMul_add_right
#print axioms xorSum_rev
#print axioms polyMul_comm
#print axioms polyMul_shift_left
#print axioms polyMul_shift_right
#print axioms polyShift_mono
#print axioms cassini_fibPoly
#print axioms frobB11_anf_equiv
#print axioms frob_N7_forces_b6
#print axioms frob_N9_forces_b6
#print axioms exact_finite_N_mod16_bit_counts
#print axioms anomaly_192_not_pow2

-- Module 3: GadgetValuations (11 theorems)
#print axioms gauss_toggle_diff
#print axioms gauss_double_toggle_sq
#print axioms gauss_wplus_sq
#print axioms gauss_norm_wplus
#print axioms delta1Lead_step
#print axioms delta1Lead_eq_closed
#print axioms delta1Lead_two_re_abs
#print axioms eis_edge_identities
#print axioms matching_path_binom_even
#print axioms stage2_val_bound
#print axioms stage2_T_val_bound

-- Module 4: EquiangularAndTraceCerts (4 theorems)
#print axioms sqrt5_residual_a1_a2
#print axioms sqrt5_even_d_frobenius_elimination
#print axioms constructive_bijection_totals
#print axioms trace_tower_newton_exponents
