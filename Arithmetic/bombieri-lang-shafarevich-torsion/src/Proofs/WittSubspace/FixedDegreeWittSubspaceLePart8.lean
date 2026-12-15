import Proofs.WittSubspace.FixedDegreeHypFinPlaceMatrix
import Proofs.WittSubspace.FixedDegreeMatrix252

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Arithmetic2.RelativeForm Arithmetic2.RelativeForm.WittSubspaceNs546 WittSubspaceNs910
open Arithmetic2.One (lead MatrixStruct32)

namespace WittSubspaceNs314
variable {F : Type} [Field F] [NumberField F] {s r : ℕ}

theorem witt_subspace_le_of_fin_place_lem_130 {w : FinitePlace F} {κ : WittSubspaceNs8 (Fin s ⊕ Fin r)} {u : F} (hu : u ≠ 0)
    (huw : w u ≤ 1) (h_step_hyp_4362 : κ.kind = 1 → κ.e κ.i₀ ≠ 0) (hwe : κ.kind = 1 → w (κ.e κ.i₀) = 1)
    (i l : Fin s ⊕ Fin r) : w (finPlaceMatrixDef_2 κ u i l) ≤ 1 := by
  by_cases hk : κ.kind = 1
  · have hM := matrix_eq_lem_216 (Int.cast_ne_zero.2 (h_step_hyp_4362 hk) : (κ.e κ.i₀ : F) ≠ 0) hu
    simp only [finPlaceMatrixDef_2, hk, ↓reduceIte, Matrix.inv_eq_right_inv hM, matrixDef_252,
      Matrix.updateCol_apply]
    split_ifs with hl hi
    · rw [map_div₀, hwe hk, div_one]
      exact huw
    · rw [show -(κ.e i : F) = ((-κ.e i : ℤ) : F) by push_cast; rfl, map_div₀, hwe hk, div_one]
      exact fin_place_ne_zero_lem_6 w _
    · rw [Matrix.one_apply]
      split_ifs <;> simp
  · simp only [finPlaceMatrixDef_2, hk, ↓reduceIte, Matrix.one_apply]
    split_ifs <;> simp

omit [NumberField F] in
theorem witt_subspace_le_of_matrix_lem_10 (h_step_hyp_53358 : MatrixStruct32) (h_step_hyp_40528 : ArtinGaloisNs58) {w : AbsoluteValue F ℝ}
    (hna : IsNonarchimedean w) {M : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F}
    (hM : ∀ l k, w (M l k) ≤ 1) :
    (∀ l i, w ((MatrixCardStruct M (matrixDef_434 w M)).1 l i) ≤ 1) ∧
      ∀ i k, w ((MatrixCardStruct M (matrixDef_434 w M)).2 i k) ≤ 1 := by
  unfold MatrixCardStruct
  split_ifs with h
  · set τ := matrixDef_434 w M
    obtain ⟨Y, B, h_step_hyp_56102⟩ := h_step_hyp_40528 F _ _ M τ h
    have hF := Classical.epsilon_spec (p := fun p : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F ×
      Matrix (Fin (s + r)) (Fin (s + r)) F => PolynomialRingsNs46 M τ p.1 p.2) ⟨(Y, B), h_step_hyp_56102⟩
    have hτ : ∀ i l, w (One.mvpolyPolyMvpolyDef M τ i l) ≤ w (lead M τ i.succ) := by
      obtain ⟨τ', h', hp⟩ := h_step_hyp_53358 F _ w _ M τ (h (Fin.last _))
      exact (Classical.epsilon_spec (p := fun τ : Fin (s + r) ≃ Fin s ⊕ Fin r =>
        (∀ i, lead M τ i ≠ 0) ∧ ∀ i l, w (One.mvpolyPolyMvpolyDef M τ i l) ≤ w (lead M τ i.succ))
        ⟨τ', h', fun i => (hp i).1⟩).2
    obtain ⟨hY, hB, -⟩ := hF.2.2.2.2.2 w hτ 1 (Or.inr ⟨le_rfl, hna⟩)
    exact ⟨hY, fun i k => by simpa using hB k 1 (fun l => hM l k) i⟩
  · refine ⟨hM, fun i k => ?_⟩
    change w ((1 : Matrix (Fin (s + r)) (Fin (s + r)) F) i k) ≤ 1
    rw [Matrix.one_apply]
    split_ifs <;> simp

end WittSubspaceNs314
open WittSubspaceNs314

theorem witt_subspace_eq_lem_896 : WittSubspaceNs314 := by
  intro h_step_hyp_53358 h_step_hyp_40528 F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e j w i
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hK, hMin, -⟩ := hP
  obtain ⟨hu, -, hfin, -⟩ := hK
  obtain ⟨h_eq_hyp_4560, h_eq_hyp_6764, -, huw, matrix_linear_eq_lem_5150, matrix_linear_le_lem_796⟩ := hfin w
  have h_ne_zero_hyp_810 := (hu false).1
  obtain ⟨h_step_hyp_22504, horder⟩ := hC.2.1 (d.κ₁ w) h_eq_hyp_4560
    fun j => matrixDef_434 w.1 (d.matrixDef_386 ch (d.κ₁ w) j)
  replace h_step_hyp_22504 : ch.shape (d.finPlaceDef_4 ch w) = d.κ₁ w := h_step_hyp_22504
  replace horder : ch.order (d.finPlaceDef_4 ch w) =
      fun j : Fin (s + 1) => matrixDef_434 w.1 (d.matrixDef_386 ch (d.κ₁ w) j) := horder
  have hΦ : ∀ a b, w (finPlaceMatrixDef_2 (d.κ₁ w) (d.u false) a b) ≤ 1 :=
    witt_subspace_le_of_fin_place_lem_130 h_ne_zero_hyp_810 huw h_eq_hyp_4560.2.2 fun h => (matrix_linear_le_lem_796 h).2
  have hM : ∀ (combinatoricsGraphDef_306 : ℕ) l IsCoreArithmeticLePred110, w (d.matrixDef_386 ch (d.κ₁ w) combinatoricsGraphDef_306 l IsCoreArithmeticLePred110) ≤ 1 := by
    intro combinatoricsGraphDef_306 l IsCoreArithmeticLePred110
    simp only [WittSubspaceFactorsNs.matrixDef_386, h_eq_hyp_6764, WittSubspaceFactorsNs.computableDef_40, Bool.false_eq_true, ↓reduceIte,
      one_pow, Matrix.diagonal_one, Matrix.mul_one]
    by_cases hk : (IsCoreArithmeticLePred110 : ℕ) < combinatoricsGraphDef_306 ∧ (IsCoreArithmeticLePred110 : ℕ) < s
    · simpa [Matrix.mul_apply, WittSubspaceFactorsNs.matrixDef_10, hk] using (hMin.2.2.1 l ⟨IsCoreArithmeticLePred110, hk.2⟩).1 w
    · simpa [Matrix.mul_apply, WittSubspaceFactorsNs.matrixDef_10, hk] using hΦ l (ch.π combinatoricsGraphDef_306 IsCoreArithmeticLePred110)
  have hfac : ∀ j₀ : Fin (s + 1),
      (∀ l i, w ((d.matrixDef_744 ch (d.finPlaceDef_4 ch w) j₀).1 l i) ≤ 1) ∧
        ∀ i k', w ((d.matrixDef_744 ch (d.finPlaceDef_4 ch w) j₀).2 i k') ≤ 1 := by
    intro j₀
    rw [WittSubspaceFactorsNs.matrixDef_744, h_step_hyp_22504, horder]
    dsimp only
    rw [Fin.ofNat_val_eq_self]
    exact witt_subspace_le_of_matrix_lem_10 h_step_hyp_53358 h_step_hyp_40528 (fun x y => w.add_le x y) (hM j₀)
  have h_step_hyp_20038 := hfac (j.getD 0)
  rcases i with (((_ | l) | l) | ⟨_ | l, i⟩) | _ | q
  · simpa [WittSubspaceNs422.wittSubspaceDef_20, WittSubspaceFactorsNs.sum_exists_of_abs_lem, WittSubspaceFactorsNs.mvpolyPolyCoeffDef, h_step_hyp_22504, h_eq_hyp_6764] using huw
  · simpa [WittSubspaceNs422.wittSubspaceDef_20, WittSubspaceFactorsNs.sum_exists_of_abs_lem, WittSubspaceFactorsNs.mvpolyPolyCoeffDef, h_step_hyp_22504, h_eq_hyp_6764] using (matrix_linear_eq_lem_5150 l).1
  · simp only [WittSubspaceNs422.wittSubspaceDef_20, WittSubspaceFactorsNs.sum_exists_of_abs_lem, WittSubspaceFactorsNs.mvpolyPolyCoeffDef, h_step_hyp_22504, h_eq_hyp_6764, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    convert (matrix_linear_eq_lem_5150 l).2 using 2
    by_cases core_arithmetic_eq_lem_1694 : (d.κ₁ w).kind = 2 <;>
      simp only [core_arithmetic_eq_lem_1694, ↓reduceIte, pow_one, pow_zero, add_zero, zpow_add₀ h_ne_zero_hyp_810, zpow_one, zpow_neg,
        div_eq_mul_inv, mul_inv, inv_inv] <;> ring
  · simp only [WittSubspaceNs422.wittSubspaceDef_20, WittSubspaceFactorsNs.sum_exists_of_abs_lem, WittSubspaceFactorsNs.mvpolyPolyCoeffDef, h_step_hyp_22504, h_eq_hyp_6764, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    split_ifs <;> first | exact h_step_hyp_20038.1 _ _ | simp
  · simp only [WittSubspaceNs422.wittSubspaceDef_20, WittSubspaceFactorsNs.sum_exists_of_abs_lem, WittSubspaceFactorsNs.mvpolyPolyCoeffDef, h_step_hyp_22504, h_eq_hyp_6764, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    split_ifs <;> first | exact h_step_hyp_20038.1 _ _ | simp
  · simp [WittSubspaceNs422.wittSubspaceDef_20, WittSubspaceFactorsNs.sum_exists_of_abs_lem, WittSubspaceFactorsNs.mvpolyPolyCoeffDef, WittSubspaceFactorsNs.computableDef_40, h_step_hyp_22504, h_eq_hyp_6764]
  · simpa [WittSubspaceNs422.wittSubspaceDef_20, WittSubspaceFactorsNs.sum_exists_of_abs_lem, WittSubspaceFactorsNs.mvpolyPolyCoeffDef] using h_step_hyp_20038.2 q.1 q.2

end Arithmetic2.FixedDegree
