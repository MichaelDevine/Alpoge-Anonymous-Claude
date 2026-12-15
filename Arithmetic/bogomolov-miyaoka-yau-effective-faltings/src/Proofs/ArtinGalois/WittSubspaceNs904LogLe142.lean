import Proofs.MatrixLinear.WittSubspaceNs904MatrixLinearMem

noncomputable section

namespace Arithmetic2.ArtinGaloisNs214.WittSubspaceNs904

open CoreArithmeticNs3662 MatrixLinearNs86 Height ArtinGaloisNs2148 IntermediateField Module
open scoped Classical NNReal

namespace ArtinGaloisNs484

variable {L Ω K : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem log_le_lem_142 {x y : ℝ≥0} (hx : 1 ≤ x) (hy : 1 ≤ y) : Real.log (x ⊔ y : ℝ≥0) = max (Real.log x) (Real.log y) := by
  have h : ∀ {x y : ℝ≥0}, 1 ≤ x → x ≤ y → Real.log x ≤ Real.log y := fun h1 h2 =>
    Real.log_le_log (by exact_mod_cast one_pos.trans_le h1) (by exact_mod_cast h2)
  rcases le_total x y with e | e
  · rw [sup_eq_right.2 e, max_eq_right (h hx e)]
  · rw [sup_eq_left.2 e, max_eq_left (h hy e)]

theorem log_abs_eq_lem_12 (x : ℝ≥0) : Real.log (1 ⊔ x : ℝ≥0) = max 0 (-matrixLinearDef_900 x) := by
  rw [matrixLinearDef_900, neg_neg]
  rcases le_total 1 x with e | e
  · rw [log_le_lem_142 le_rfl e]; simp
  · rw [sup_eq_left.2 e, max_eq_left (Real.log_nonpos x.coe_nonneg (by exact_mod_cast e))]; simp

theorem tensor_liouville_mem_lem (v : K → ℝ≥0) (a : K) : size v {a} = 1 ⊔ v a := by simp [size]

theorem log_eq_zero_lem_42 (hM : ArtinGaloisStruct332 L t) (a : Ω) : ConvexMeasureNs18 fun b : ArtinGaloisDefsNs6 L t => Real.log (1 ⊔ b.1 a : ℝ≥0) := by
  simp only [log_abs_eq_lem_12]
  by_cases h : a = 0
  · simpa [h, matrix_linear_eq_zero_lem_502, Pi.zero_def] using matrix_linear_eq_zero_lem_1228 (L := L) (t := t)
  · exact hM.map₂ (fun x _ => max 0 (-x)) _ _ (by simp) (hM.product a h).1 (hM.product a h).1

theorem poly_deriv_ne_zero_lem (hM : ArtinGaloisStruct332 L t) (i : K → Ω) (A : Finset K) :
    (ConvexMeasureNs18 fun b : ArtinGaloisDefsNs6 L t => Real.log (size (fun a => b.1 (i a)) A)) ∧
      ∀ b : ArtinGaloisDefsNs6 L t, Real.log (size (fun a => b.1 (i a)) A) ≤ ∑ a ∈ A, Real.log (1 ⊔ b.1 (i a) : ℝ≥0) := by
  induction A using Finset.induction_on with
  | empty => simpa [size, Pi.zero_def] using matrix_linear_eq_zero_lem_1228 (L := L) (t := t)
  | insert a A ha ih =>
    have h1 : ∀ b : ArtinGaloisDefsNs6 L t, Real.log (size (fun a => b.1 (i a)) (insert a A)) =
        max (Real.log (1 ⊔ b.1 (i a) : ℝ≥0)) (Real.log (size (fun a => b.1 (i a)) A)) := fun b => by
      rw [← log_le_lem_142 le_sup_left (show 1 ≤ size _ A from le_sup_left), size, size, Finset.sup_insert,
        sup_sup_distrib_left]
    simp only [h1]
    refine ⟨hM.map₂ max _ _ (by simp) (log_eq_zero_lem_42 hM _) ih.1, fun b => ?_⟩
    have h2 : ∀ x : ℝ≥0, 0 ≤ Real.log (1 ⊔ x : ℝ≥0) := fun x => log_abs_eq_lem_12 x ▸ le_max_left _ _
    rw [Finset.sum_insert ha]
    exact max_le (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => h2 _)) (le_add_of_nonneg_of_le (h2 _) (ih.2 b))

end ArtinGaloisNs484

open ArtinGaloisNs484 in
theorem artin_galois_eq_lem_6140 : IsMatrixLinearEqPred176 := by
  intro H L Ω K _ _ _ t ht i A
  have hM := H.val_fld_1726.mean L Ω t ht
  obtain ⟨h1, h2⟩ := hM.val_fld_2324.core_arithmetic_prop_lem_8 hM.both A _ fun a _ => log_eq_zero_lem_42 hM (i a)
  simp only [ArtinGaloisNs214.ht, tensor_liouville_mem_lem, id]
  rw [← h2]
  exact hM.val_fld_2324.mono hM.both (poly_deriv_ne_zero_lem hM i A).1 h1 fun b => by simpa only [Finset.sum_apply] using (poly_deriv_ne_zero_lem hM i A).2 b

end Arithmetic2.ArtinGaloisNs214.WittSubspaceNs904
