import Proofs.MatrixLinear.CoreArithmeticNs3662Ground
import Proofs.CoreArithmetic.CoreArithmeticNs3662CoreArithmeticNePart4

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.Local2

open Module
open scoped NNReal Classical

theorem combinatorics_graph_eq_lem_4948 : PolynomialRingsNs836 := by
  intro G h_eq_hyp_8192 L Ω F _ _ _ _ _ _ t hB X b S M hM β
  have hC := G.polynomial_rings_mem_of_has_deriv_deriv_lem
  have hV := hM.toCoreArithmeticNs1792
  obtain ⟨coeff_eq_zero_lem_232, linear_recurrence_le_lem_88, h_eq_hyp_4736, -⟩ := h_eq_hyp_8192 L Ω F t hB X b S M hM β
  have A : ∀ ξ, M.CoreArithmeticNs2922 b.1 β ξ → M.v β.1 (M.par β - algebraMap Ω F ξ) = 1 := fun ξ h => by
    rw [Valuation.map_sub_eq_of_lt_left _ (by rw [hV.ext, h_eq_hyp_4736]; exact h.1), h_eq_hyp_4736]
  refine ⟨fun ξ h => ⟨A ξ h, (hV.zmod_iff_lem_40 (A ξ h).le h_eq_hyp_4736.le).mpr ?_, fun hβ => ?_⟩, fun hβ x hx => ?_, fun a ha => ?_⟩
  · rw [sub_sub_cancel_left, Valuation.map_neg, hV.ext]
    exact h.1
  · rw [Valuation.map_sub_eq_of_lt_right _ (by rw [hV.ext]; exact h.2 hβ), hV.ext]
  · refine (x.core_arithmetic_iff_lem_16 hC (fun h => by simp [h] at h_eq_hyp_4736) ((hM.par β).1.1 x hx)).mp fun h => ?_
    simpa [h] using (coeff_eq_zero_lem_232 x hx).1.2 hβ
  let Z := (hC.val_fld_6160 Ω F a ha).toFinset.filter (M.Over · β)
  let m : Ω →₀ ℤ := ∑ y ∈ Z, Finsupp.single (y.val (M.par β)) (y.nat_deg_exists_lem a)
  have m1 : ∀ ξ ∈ m.support, M.CoreArithmeticNs2922 b.1 β ξ := fun ξ hξ => by
    obtain ⟨y, hy, h⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hξ)
    exact Finset.mem_singleton.mp (Finsupp.support_single_subset h) ▸ (coeff_eq_zero_lem_232 y (Finset.mem_filter.mp hy).2).1
  refine ⟨m, m1, fun x hx => ?_⟩
  have log_sum_prod_exists_lem : x.nat_deg_exists_lem a = m (x.val (M.par β)) := by
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single x, Finsupp.single_eq_same]
    · exact fun y hy coeff_ne_zero_of_val_lem => Finsupp.single_eq_of_ne fun h =>
        coeff_ne_zero_of_val_lem ((linear_recurrence_le_lem_88 _ (coeff_eq_zero_lem_232 x hx).1).unique ⟨(Finset.mem_filter.mp hy).2, h.symm⟩ ⟨hx, rfl⟩)
    · intro h
      rw [Finsupp.single_eq_same]
      simpa [Z, hx] using h
  have B : ∀ s ⊆ m.support, x.nat_deg_exists_lem (∏ ξ ∈ s, (M.par β - algebraMap Ω F ξ) ^ m ξ) =
      ∑ ξ ∈ s, if x.val (M.par β) = ξ then m ξ else 0 := by
    have d0 : ∀ ξ ∈ m.support, M.par β - algebraMap Ω F ξ ≠ 0 := fun ξ hξ h => by simpa [h] using A ξ (m1 ξ hξ)
    intro s hs
    induction s using Finset.induction_on with
    | empty => simpa using x.artin_galois_eq_zero_lem_10 hC.val_eq_lem_308
    | insert ξ s hξ ih =>
      have hs' := (Finset.subset_insert ξ s).trans hs
      have d1 := d0 ξ (hs (Finset.mem_insert_self ξ s))
      rw [Finset.prod_insert hξ, Finset.sum_insert hξ, hC.val_eq_lem_308 _ _ x _ _ (zpow_ne_zero _ d1)
        (Finset.prod_ne_zero_iff.mpr fun η hη => zpow_ne_zero _ (d0 η (hs' hη))), ih hs', x.artin_galois_eq_zero_lem_668 hC.val_eq_lem_308 d1]
      congr 1
      split_ifs with h
      · rw [← h, (coeff_eq_zero_lem_232 x hx).2, mul_one]
      · have r1 := (hM.par β).1.1 x hx
        have r2 := x.artin_galois_eq_lem_1500 hC.val_fld_270 ξ
        rw [(x.core_arithmetic_iff_lem_16 hC d1 (x.matrix_linear_eq_lem_4472 hC.val_eq_lem_308 hC.artinGaloisDef_482 r1 r2)).mp, mul_zero]
        rwa [x.artin_galois_mem_lem_14 hC r1 r2, x.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816, sub_ne_zero]
  refine ⟨log_sum_prod_exists_lem, (B _ subset_rfl).trans ?_⟩
  rw [Finset.sum_ite_eq, log_sum_prod_exists_lem]
  split_ifs with h
  exacts [rfl, (Finsupp.notMem_support_iff.mp h).symm]

end Arithmetic2.CoreArithmeticNs3662.Local2
