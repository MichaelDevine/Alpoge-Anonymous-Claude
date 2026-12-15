import Proofs.ArtinGalois.ParshinArtinGaloisEq
import Proofs.MatrixLinear.CoreArithmeticNs12ArtinGaloisStruct86

noncomputable section

namespace Arithmetic2.Parshin.CoreArithmeticNs12

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical Matrix

namespace ArtinGaloisNs458

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem artin_galois_ne_of_submodule_lem (b : Valuation Ω ℝ≥0) (w : Valuation F ℝ≥0) (x : F)
    (hx : ∀ c : Ω, x ≠ algebraMap Ω F c) (schemes_curves_eq_lem_3492 : ∀ c, w (algebraMap Ω F c) = b c)
    (h_step_hyp_7594 : AbelianHeightsNs22 b w (Submodule.span Ω ({1, x} : Set F))) :
    ∃ a a' : Ω, a ≠ a' ∧ ArtinGaloisNs1820 b w (matrix_linear_eq_lem_10600 x a a') := by
  obtain ⟨r, e, h_mem_hyp_2074, hon⟩ := h_step_hyp_7594
  have h1 : (1 : F) ∈ Submodule.span Ω (Set.range e) := h_mem_hyp_2074 ▸ Submodule.subset_span (by simp)
  have hx' : x ∈ Submodule.span Ω (Set.range e) := h_mem_hyp_2074 ▸ Submodule.subset_span (by simp)
  obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 h1
  obtain ⟨γ, hγ⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hx'
  have hsup : Finset.univ.sup (fun i => b (α i)) = 1 := by
    rw [← hon α, hα, map_one]
  have coeff_ne_zero_of_val_lem : (Finset.univ : Finset (Fin r)).Nonempty := by
    rcases (Finset.univ : Finset (Fin r)).eq_empty_or_nonempty with h | h
    · rw [h, Finset.sup_empty] at hsup
      exact absurd hsup (by simp)
    · exact h
  obtain ⟨i0, -, matrix_linear_eq_zero_lem_1390⟩ := Finset.exists_mem_eq_sup _ coeff_ne_zero_of_val_lem fun i => b (α i)
  have hα0 : b (α i0) = 1 := matrix_linear_eq_zero_lem_1390 ▸ hsup
  have h_ne_zero_hyp_2076 : α i0 ≠ 0 := by
    intro h
    rw [h, map_zero] at hα0
    exact zero_ne_one hα0
  set a := γ i0 / α i0 with ha
  have hsub : ∀ e' : Ω, x - algebraMap Ω F e' = ∑ i, (γ i - e' * α i) • e i := by
    intro e'
    have : ∑ i, (γ i - e' * α i) • e i = ∑ i, γ i • e i - e' • ∑ i, α i • e i := by
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [sub_smul, mul_smul]
    rw [this, hα, hγ, Algebra.smul_def, mul_one]
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ e' : Ω, b (a - e') ≤ w (x - algebraMap Ω F e') := by
    intro e'
    rw [hsub, hon]
    have : γ i0 - e' * α i0 = α i0 * (a - e') := by
      rw [ha]
      field_simp
    calc b (a - e') = b (γ i0 - e' * α i0) := by rw [this, map_mul, hα0, one_mul]
      _ ≤ _ := Finset.le_sup (f := fun i => b (γ i - e' * α i)) (Finset.mem_univ i0)
  have hmax : ∀ e' : Ω,
      w (x - algebraMap Ω F e') = max (b (a - e')) (w (x - algebraMap Ω F a)) := by
    intro e'
    apply le_antisymm
    · have : x - algebraMap Ω F e' = (x - algebraMap Ω F a) + algebraMap Ω F (a - e') := by
        rw [map_sub]
        ring
      rw [this]
      refine (Valuation.map_add w _ _).trans ?_
      rw [schemes_curves_eq_lem_3492, max_comm]
    · refine max_le (polynomial_rings_le_of_mvpoly_poly_lem_152 e') ?_
      have : x - algebraMap Ω F a = (x - algebraMap Ω F e') - algebraMap Ω F (a - e') := by
        rw [map_sub]
        ring
      rw [this]
      refine (Valuation.map_sub w _ _).trans (max_le le_rfl ?_)
      rw [schemes_curves_eq_lem_3492]
      exact polynomial_rings_le_of_mvpoly_poly_lem_152 e'
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup _ coeff_ne_zero_of_val_lem fun i => b (γ i - a * α i)
  set d := γ j - a * α j with h_diff_on_diff_hyp_6
  have hd : w (x - algebraMap Ω F a) = b d := by
    rw [hsub, hon, hj]
  have core_arithmetic_exists_lem_828 : d ≠ 0 := by
    intro h0
    rw [h0, map_zero, Valuation.zero_iff, sub_eq_zero] at hd
    exact hx a hd
  have supp_coeff_le_of_mvpoly_poly_lem_80 : b d ≠ 0 := (Valuation.ne_zero_iff b).2 core_arithmetic_exists_lem_828
  refine ⟨a, a + d, ?_, fun c => ⟨schemes_curves_eq_lem_3492 c, ?_⟩⟩
  · intro h
    apply core_arithmetic_exists_lem_828
    linear_combination -h
  · have hF : algebraMap Ω F d ≠ 0 := (map_ne_zero _).2 core_arithmetic_exists_lem_828
    have : matrix_linear_eq_lem_10600 x a (a + d) - algebraMap Ω F c =
        (x - algebraMap Ω F (a + d * c)) / algebraMap Ω F d := by
      simp only [matrix_linear_eq_lem_10600, add_sub_cancel_left, map_add, map_mul]
      field_simp
      ring
    rw [this, map_div₀, hmax, hd, schemes_curves_eq_lem_3492]
    rw [show a - (a + d * c) = -(d * c) by ring, Valuation.map_neg, map_mul]
    rw [show max (b d * b c) (b d) = b d * max (b c) 1 by
      rw [mul_max_of_nonneg _ _ zero_le, mul_one]]
    rw [mul_div_cancel_left₀ _ supp_coeff_le_of_mvpoly_poly_lem_80, max_comm]

variable {b : Valuation Ω ℝ≥0}

theorem artin_galois_exists_lem_490 (k : ArtinGaloisNs206) [MatrixLinearNs232 Ω F] (core_arithmetic_eq_lem_15176 : CoreArithmeticCountNs L b) (x : F)
    (hx : ∀ c : Ω, x ≠ algebraMap Ω F c) (u : F) :
    ∃ B : Finset Ω, ∀ w, ArtinGaloisNs1820 b w u → ∃ π ∈ B.offDiag, ArtinGaloisNs1820 b w (matrix_linear_eq_lem_10600 x π.1 π.2) := by
  by_cases hu : ∀ c : Ω, u ≠ algebraMap Ω F c
  · have hT := ArtinGaloisNs3152.core_arithmetic_eq_lem_23400 hu
    have hfd := (k.polynomial_rings_mem_of_has_deriv_deriv_lem.artinGaloisDef_748 Ω F u hu).1
    obtain ⟨n, v, -, hl⟩ := k.val_fld_790 L Ω F b core_arithmetic_eq_lem_15176 u hT hfd
    have hdisc : ∀ i, ∃ a a' : Ω, a ≠ a' ∧ ArtinGaloisNs1820 b (v i) (matrix_linear_eq_lem_10600 x a a') := fun i => by
      have hg : ArtinGaloisNs1820 b (v i) u := (hl (v i)).2 ⟨i, rfl⟩
      exact artin_galois_ne_of_submodule_lem b (v i) x hx (fun c => (hg c).1)
        (k.val_fld_356 L Ω F b core_arithmetic_eq_lem_15176 (v i) u hg _ (Module.Finite.span_of_finite Ω (Set.toFinite _)))
    choose a a' prop_fld_1970 hg using hdisc
    refine ⟨Finset.univ.biUnion fun i => {a i, a' i}, fun w hw => ?_⟩
    obtain ⟨i, rfl⟩ := (hl w).1 hw
    exact ⟨(a i, a' i), Finset.mem_offDiag.2 ⟨Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, by simp⟩,
      Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, by simp⟩, prop_fld_1970 i⟩, hg i⟩
  · push Not at hu
    obtain ⟨c, rfl⟩ := hu
    exact ⟨∅, fun w hw => (((k.val_fld_2446 L Ω F b core_arithmetic_eq_lem_15176 w _).2 hw).2.2.1 c rfl).elim⟩

end ArtinGaloisNs458

theorem ArtinGaloisNs458 : IsMatrixLinearEqPred328 := by
  intro k h_eq_hyp_5914 L Ω F _ _ _ _ _ _ t ht X b Φ
  have core_arithmetic_eq_lem_15176 : CoreArithmeticCountNs L b.1 := k.artin_galois_eq_lem_106 ht b
  have hx : ∀ c : Ω, X.x ≠ algebraMap Ω F c := fun c h => by
    have := X.hD
    rw [h, Derivation.map_algebraMap] at this
    exact zero_ne_one this
  choose ArtinGaloisNs1484 hBf using fun u => ArtinGaloisNs458.artin_galois_exists_lem_490 k core_arithmetic_eq_lem_15176 X.x hx u
  set B : Finset Ω := Φ.biUnion ArtinGaloisNs1484 ∪ X.K.support.image (fun y => y.val X.x) ∪ {0, 1} with h_step_hyp_21066
  have hB : B.offDiag.Nonempty :=
    ⟨(0, 1), Finset.mem_offDiag.2 ⟨by simp [B], by simp [B], zero_ne_one⟩⟩
  have h_step_hyp_47926 : ∀ y : Place Ω F, y.suppSumProdDef 0 X.x → X.K y ≠ 0 → y.val X.x ∈ B := fun y _ hy => by
    simp only [B, Finset.mem_union]
    exact Or.inl (Or.inr (Finset.mem_image.2 ⟨y, Finsupp.mem_support_iff.2 hy, rfl⟩))
  obtain ⟨S, M, hM, h_step_hyp_18496, -⟩ := k.tree L Ω F b.1 core_arithmetic_eq_lem_15176 X B hB h_step_hyp_47926
  have hg : ∀ u ∈ Φ, ∀ w, ArtinGaloisNs1820 b.1 w u → ∃ i, M.v i = w := fun u hu w hw => by
    obtain ⟨π, hπ, h_step_hyp_32382⟩ := hBf u w hw
    refine (h_step_hyp_18496 w).2 ⟨π, ?_, h_step_hyp_32382⟩
    have hsub : ArtinGaloisNs1484 u ⊆ B := fun a ha => by
      simp only [B, Finset.mem_union]
      exact Or.inl (Or.inl (Finset.mem_biUnion.2 ⟨u, hu, ha⟩))
    obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.1 hπ
    exact Finset.mem_offDiag.2 ⟨hsub h1, hsub h2, h3⟩
  exact ⟨S, M, hM, fun u hu β => h_eq_hyp_5914 L Ω F t ht X b S M hM.pre u (hg u hu) β, hg⟩

end Arithmetic2.Parshin.CoreArithmeticNs12
