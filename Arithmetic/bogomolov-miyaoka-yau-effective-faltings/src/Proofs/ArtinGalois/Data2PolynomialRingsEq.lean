import Proofs.ArtinGalois.Data2ConvexMeasureNs74

noncomputable section

namespace Arithmetic2.Parshin.Data2

open Module CoreArithmeticNs3662 IntermediateField LinearRecurrenceNs8 CoreArithmeticNs48 Filter DynamicalSetting Val
open scoped Classical NNReal

theorem polynomial_rings_eq_lem_5158 : IsMatrixLinearEqPred570 := by
  intro cl or k K _ _ _ _ X s b hb w φ hφ
  obtain ⟨-, -, -, -, ho⟩ := or k K X s b hb
  rw [coeff_sum_iff_lem_2 cl] at hφ
  refine ⟨fun w' ψ hψ => ?_, fun ψ hψ => ?_, fun y hy => ?_, fun y hy hc => ?_⟩
  · rw [coeff_sum_iff_lem_2 cl] at hψ ⊢
    intro y
    convert y.matrix_linear_le_lem_176 cl.val_eq_lem_308 (hφ y) (hψ y) using 1
    push_cast
    ring
  · rw [coeff_sum_iff_lem_2 cl] at hψ ⊢
    intro y
    obtain ⟨h1, h2⟩ := X.matrix_linear_ne_zero_lem_864 cl.val_fld_270 cl.val_fld_2444 cl.val_fld_2134 cl.val_fld_2682 y (y.matrix_linear_exists_lem_1188 cl.val_fld_3306)
    generalize X.D y.polynomial_rings_exists_lem_18 = θ at h1 h2
    have h3 : y.suppSumProdDef (X.K y) θ⁻¹ := .inr (by rw [y.artin_galois_eq_lem_9850 cl.val_eq_lem_308 h1, h2])
    have h4 : y.suppSumProdDef (-X.K y) θ := .inr (by rw [h2, neg_neg])
    have h5 (a) (h : y.suppSumProdDef (-(w * X.K y)) a) : ∃ f, y.suppSumProdDef 0 f ∧ a = f * θ ^ w :=
      ⟨a * θ⁻¹ ^ w, by simpa using y.matrix_linear_le_lem_176 cl.val_eq_lem_308 h (abs_prod_eq_lem_20 cl h3 w), by simp [h1]⟩
    obtain ⟨f, hf, rfl⟩ := h5 φ (hφ y)
    obtain ⟨f', hf', rfl⟩ := h5 ψ (hψ y)
    have e : f * θ ^ w * X.D (f' * θ ^ w) - f' * θ ^ w * X.D (f * θ ^ w) = θ ^ (2 * w) * (f * X.D f' - f' * X.D f) := by
      simp only [X.D.leibniz, smul_eq_mul]
      ring
    rw [e]
    convert y.matrix_linear_le_lem_176 cl.val_eq_lem_308 (abs_prod_eq_lem_20 cl h4 (2 * w)) (y.matrix_linear_eq_lem_4472 cl.val_eq_lem_308 cl.artinGaloisDef_482
      (y.matrix_linear_le_lem_176 cl.val_eq_lem_308 hf (polynomial_rings_eq_lem_3096 cl X hf')) (y.matrix_linear_le_lem_176 cl.val_eq_lem_308 hf' (polynomial_rings_eq_lem_3096 cl X hf))) using 1
    push_cast
    ring
  · obtain ⟨-, -, h1, h2, -⟩ := (ho y).2 _ (cl.val_fld_4816 k K y _ hy)
    have h3 : y.suppSumProdDef (X.K y) (derivDef_8 X b) := by
      by_cases hc : y.val X.x ∈ Set.range b
      · obtain ⟨i, hi⟩ := hc
        rw [derivDef_8, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← add_zero (X.K y)]
        exact y.matrix_linear_le_lem_176 cl.val_eq_lem_308 (.inr (by rw [h1, hi]; omega))
          (ConvexMeasureNs74.sum_prod_mem_of_mvpoly_poly_lem cl _ fun j _ => ConvexMeasureNs74.core_arithmetic_prop_lem_12 cl ⟨hy, rfl⟩ (.const cl (b j))).1
      · rw [h2 hc]
        exact (ConvexMeasureNs74.derivDef_8 cl ⟨hy, rfl⟩ b).1
    simpa using y.matrix_linear_le_lem_176 cl.val_eq_lem_308 (hφ y) (abs_prod_eq_lem_20 cl h3 w)
  · have h1 := ((ho y).2 _ (cl.val_fld_4816 k K y _ hy)).2.2.2.1 hc
    have h2 : y.suppSumProdDef 0 φ := by simpa [h1] using hφ y
    exact ⟨h2, by simpa [h1] using polynomial_rings_eq_lem_3096 cl X h2⟩

end Arithmetic2.Parshin.Data2
