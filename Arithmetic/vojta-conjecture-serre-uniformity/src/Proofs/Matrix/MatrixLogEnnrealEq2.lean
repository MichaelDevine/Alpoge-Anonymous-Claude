import Proofs.NumberField.NumberFieldMatrixLog3

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802
open aux_sym_4249 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs6820

theorem aux_eq_lem_14374 (K : Type) [Field K] (ι κ : Type) [DecidableEq ι] :
    aux_sym_9362 K (aux_sym_2340 ι κ) = Matrix.fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K) := by
  ext i (j | j) <;> simp [aux_sym_2340, Matrix.one_apply, eq_comm]

theorem log_le_lem_525 (m : ℕ) : m * Real.log 2 ≤ aux_sym_9945 m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [aux_sym_9945]
  · refine mul_le_mul_of_nonneg_left (Real.log_le_log two_pos ?_) (Nat.cast_nonneg m)
    have : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
    linarith

end AuxNs6820

open AuxNs6820 in
theorem aux_lem_16602 : AuxNs6820 := by
  intro A ι κ _ _ _ _ t Λ hΛ
  set X := AuxNs6798.aux_sym_38 (aux_sym_9362 A.F t) Λ
  have hX : A.B.toAuxStruct53.AuxNs457 X :=
    AuxStruct26.AuxNs457.inf (AuxStruct26.AuxNs457.aux_sym_6126 (AuxStruct26.AuxNs457.top ι) hΛ) (AuxStruct26.AuxNs457.comap _ (AuxStruct26.AuxNs457.bot κ))
  have cut := A.dg.cut X hX
  have aux_sym_5060 : X.map (aux_sym_9362 A.F (aux_sym_2340 ι κ)) = Λ.aux_sym_254 (aux_sym_9362 A.F t) := by
    rw [aux_eq_lem_14374]; exact AuxNs6798.aux_eq_lem_12115 _ _
  have hbot : A.dg.deg (X.aux_sym_254 (aux_sym_9362 A.F (aux_sym_8832 ι κ)) : A.M.Sub κ) ≤ 0 :=
    A.dg.nonpos _ (AuxStruct26.AuxNs457.comap _ hX)
  have h_step_13495 : 0 ≤ A.B.aux_sym_358 (aux_sym_2340 ι κ) X :=
    tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) ENNReal.toReal_nonneg
  have aux_sym_6613 := log_le_lem_525 (Fintype.card ι + Fintype.card κ)
  rw [aux_sym_5060, Fintype.card_sum] at cut
  push_cast at aux_sym_6613 cut
  linarith

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802
