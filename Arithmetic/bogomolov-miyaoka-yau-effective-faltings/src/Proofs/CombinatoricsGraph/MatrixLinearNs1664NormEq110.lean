import Proofs.CoreArithmetic.MatrixLinearNs1664Lift

noncomputable section

open NumberField Module Polynomial

namespace Arithmetic2.MilnorWood.MatrixLinearNs1664
open MatrixLinearNs110

namespace CoreArithmeticNs2246

theorem norm_eq_lem_110 {x y : ℂ} (hx : 1 - x ^ 2 ≠ 0) (hy : 1 - y ^ 2 ≠ 0) :
    ‖IsProdExistsPred2 x - IsProdExistsPred2 y‖ * (‖1 - x ^ 2‖ * ‖1 - y ^ 2‖) = 2 * (‖x - y‖ * ‖x + y‖) := by
  have h : (IsProdExistsPred2 x - IsProdExistsPred2 y) * ((1 - x ^ 2) * (1 - y ^ 2)) = 2 * ((x - y) * (x + y)) := by
    unfold IsProdExistsPred2
    field_simp
    ring
  simpa using congrArg norm h

theorem norm_prod_mem_lem_10 {d : ℕ} (w : Fin d → ℂ) :
    ∏ i, ∏ j ∈ Finset.Ioi i, ‖w i - w j‖ ^ 2 = ∏ i, ∏ j ∈ Finset.univ.erase i, ‖w i - w j‖ := by
  simpa using (congrArg norm (CoreArithmeticNs1772.matrix_linear_ne_zero_lem_610 w)).symm

variable {n : ℕ} {t : ℂ} {z : Fin (n + 1) → ℂ}

theorem norm_prod_mem_lem_2 (hn : 0 < n) (he : Even n) (ht : t ≠ 0)
    (hz : lift n t = ∏ i, (X - C (z i))) (i : Fin (n + 1)) :
    (∏ j ∈ Finset.univ.erase i, ‖IsProdExistsPred2 (z i) - IsProdExistsPred2 (z j)‖) * ‖1 - z i ^ 2‖ ^ n * (4 * ‖t‖) * ‖z i‖ *
      ‖1 + z i‖ ^ 2 = ‖1 - z i ^ 2‖ * (2 ^ (n + 1) * ‖t‖ ^ 2) * ‖n + 2 * z i - n * z i ^ 2‖ := by
  have h := Finset.prod_congr (s₁ := Finset.univ.erase i) rfl fun j _ =>
    norm_eq_lem_110 (core_arithmetic_ne_zero_of_prod_lem_2 ht hz i) (core_arithmetic_ne_zero_of_prod_lem_2 ht hz j)
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at h
  have h1 := norm_prod_ne_zero_lem_4 hz
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at h1
  have h2 := norm_prod_mem_lem_4 hn he ht hz i
  have h3 := norm_prod_mem_lem_6 hz i
  rw [← h1]
  linear_combination (‖1 - z i ^ 2‖ * ‖z i‖ * ‖1 + z i‖ ^ 2) * h +
    (‖1 - z i ^ 2‖ * 2 ^ n * (‖z i‖ * ‖1 + z i‖ * ∏ j ∈ Finset.univ.erase i, ‖z i - z j‖)) * h2 +
    (‖1 - z i ^ 2‖ * 2 ^ n * (2 * ‖t‖)) * h3

theorem norm_prod_mem_lem_8 (hn : 0 < n) (he : Even n) (ht : t ≠ 0) (hz : lift n t = ∏ i, (X - C (z i))) :
    ‖t‖ * 4 ^ (2 * n + 1) * ∏ i, ∏ j ∈ Finset.Ioi i, ‖IsProdExistsPred2 (z i) - IsProdExistsPred2 (z j)‖ ^ 2 =
      (2 ^ (n + 1)) ^ (n + 1) * ∏ i, ‖n + 2 * z i - n * z i ^ 2‖ := by
  have h := Finset.prod_congr (s₁ := Finset.univ) rfl fun i _ => norm_prod_mem_lem_2 hn he ht hz i
  simp only [Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    norm_prod_eq_lem_6 hn hz, norm_prod_eq_lem_8 hz, norm_prod_ne_zero_lem_4 hz] at h
  have h0 : 4 * ‖t‖ ^ (2 * n + 3) ≠ 0 := by positivity
  rw [norm_prod_mem_lem_10 fun i => IsProdExistsPred2 (z i)]
  apply mul_left_cancel₀ h0
  linear_combination h

end CoreArithmeticNs2246

end Arithmetic2.MilnorWood.MatrixLinearNs1664
