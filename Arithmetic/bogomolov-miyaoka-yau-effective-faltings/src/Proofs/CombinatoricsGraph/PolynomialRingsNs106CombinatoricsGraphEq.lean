import Proofs.MatrixLinear.PolynomialRingsNs106PolynomialRingsNs74
import Proofs.MatrixLinear.PolynomialRingsNs106LinearMatrixLinearMem

namespace Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106

open Module TensorProduct
open scoped NNReal Classical

theorem combinatorics_graph_eq_lem_934 : IsMatrixLinearEqPred8 := by
  intro cl hm hR L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB β hβ h1 hd n μ hn hμ
  obtain ⟨hl, hch⟩ := hm.chains L Ω F t ht hg X b S M hM hB β hβ
  obtain ⟨zmodDef_48, hcusp, hgen, -⟩ := hm.skel L S
  have coreArithmeticDef_2740 : β ∈ S.convexMeasureDef_14 := (Finset.mem_filter.1 hβ).1
  have matrix_linear_le_lem_796 : ∀ P : Place L (S.K β.1), ⟨β.1, P⟩ ∈ S.convexMeasureDef_14 → P = β.2 := by
    intro P hP
    have core_arithmetic_eq_lem_15176 : S.val β.1 = 1 := by
      have := zmodDef_48 β.1
      rw [hd, h1] at this
      omega
    have := Finset.card_le_one.1 core_arithmetic_eq_lem_15176.le ⟨β.1, P⟩ (Finset.mem_filter.2 ⟨hP, rfl⟩) β (Finset.mem_filter.2 ⟨coreArithmeticDef_2740, rfl⟩)
    exact eq_of_heq (Sigma.mk.inj (this.trans (Sigma.eta β).symm)).2
  refine ⟨n • (S.X β.1).K + Finsupp.single β.2 (n + ⌊matrixLinearDef_900 μ / M.log_card_sum_le_lem β⌋), ?_, fun q hq core_arithmetic_eq_lem_15176 hle => ?_⟩
  · rw [witt_subspace_le_lem_1044, matrix_linear_eq_lem_10116, polynomial_rings_eq_lem_1690, cl.val_fld_2456, h1]
    push_cast
    have := (le_div_iff₀ hl).1 (Int.floor_le (matrixLinearDef_900 μ / M.log_card_sum_le_lem β))
    linarith
  · obtain ⟨hreg, -, hc⟩ := hch n hn q hq core_arithmetic_eq_lem_15176
    have red := (hR L Ω F t ht hg X b S M hM).2 n β.1
    have coeff_ne_zero_of_val_lem : M.norm_le_lem_972 X n q β.1 ≠ 0 := (red.2.2.1 q core_arithmetic_eq_lem_15176.le).2 core_arithmetic_eq_lem_15176
    have hpos : IsAbsExistsPred188 X n b.1 q ≠ 0 := fun h0 => by
      have := (red.2.2.2.1 hn).2 q hq
      rw [core_arithmetic_eq_lem_15176, h0] at this
      simp at this
    have h2 := matrix_le_lem_220 hle
    rw [artin_galois_le_lem_1172 hμ hpos] at h2
    rw [cl.val_fld_2362]
    intro P
    by_cases hP : P = β.2
    · subst hP
      right
      have h3 : -β.2.nat_deg_exists_lem (M.norm_le_lem_972 X n q β.1 * S.gen β ^ n) ≤ ⌊matrixLinearDef_900 μ / M.log_card_sum_le_lem β⌋ := by
        rw [Int.le_floor, le_div_iff₀ hl]
        push_cast
        linarith
      rw [cl.val_eq_lem_308 _ _ _ _ _ coeff_ne_zero_of_val_lem (zpow_ne_zero _ (hgen β).1), Place.artin_galois_eq_zero_lem_668 _ cl.val_eq_lem_308 (hgen β).1, (hgen β).2,
        hcusp, if_pos coreArithmeticDef_2740] at h3
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same]
      linarith
    · have := hreg P fun h => hP (matrix_linear_le_lem_796 P h)
      simpa [Finsupp.single_apply, Ne.symm hP] using this

end Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106
