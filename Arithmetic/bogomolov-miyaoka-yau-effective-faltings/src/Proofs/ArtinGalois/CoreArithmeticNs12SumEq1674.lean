import Proofs.ArtinGalois.ParshinArtinGaloisEq
import Proofs.MatrixLinear.CoreArithmeticNs12ArtinGaloisStruct86

noncomputable section

namespace Arithmetic2.Parshin.CoreArithmeticNs12

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical Matrix

namespace ArtinGaloisNs1308

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem sum_eq_lem_1674 {k K : Type} [Field k] [Field K] [Algebra k K] (D : SchemesCurvesNs8 k K) :
    ∑ᶠ P, D P = D.deg_ne_lem := by
  rw [finsum_eq_sum_of_support_subset (s := D.support) _ (by intro P hP; simpa using hP)]
  rfl

theorem artin_galois_eq_lem_186 {b : Valuation Ω ℝ≥0} {S : MatrixLinearNs2202 L} {V : CoreArithmeticNs3360 F S} (hK : V.ArtinGaloisNs206 b) (β : S.CoreArithmeticNs3758)
    {a g : F} (ha : a ≠ 0) (hg : g ≠ 0) : V.idealIdealDef Ω β (a / g) = V.idealIdealDef Ω β a - V.idealIdealDef Ω β g := by
  have h1 : V.idealIdealDef Ω β (1 : F) = 0 := by
    simpa using hK.combinatorics_graph_lt_lem_382 β 1 one_ne_zero
  have h2 := hK.matrix_eq_lem_2122 β g g⁻¹ hg (inv_ne_zero hg)
  rw [mul_inv_cancel₀ hg, h1] at h2
  rw [div_eq_mul_inv, hK.matrix_eq_lem_2122 β a g⁻¹ ha (inv_ne_zero hg)]
  omega

end ArtinGaloisNs1308

theorem ArtinGaloisNs1308 : IsMatrixLinearEqPred1612 := by
  intro k h_eq_hyp_7482 h_step_hyp_19804 L Ω F _ _ _ _ _ _ t ht X b S M hM G hG
  obtain ⟨h_step_hyp_37896, h_step_hyp_5546, h_step_hyp_31912, -⟩ := h_step_hyp_19804 L Ω F t ht X b S M hM G hG
  have hK : M.toCoreArithmeticNs3360.ArtinGaloisNs206 b.1 := k.artin_galois_prop_lem_12 ht hM
  have hC := k.polynomial_rings_mem_of_has_deriv_deriv_lem
  have two : ∀ φ, φ ≠ 0 → ∀ i, {P | M.idealIdealDef Ω ⟨i, P⟩ (φ / G ⟨i, P⟩) ≠ 0}.Finite ∧
      ∑ᶠ P, M.idealIdealDef Ω ⟨i, P⟩ (φ / G ⟨i, P⟩) = artinGaloisDef_464 M G i := by
    intro φ hφ i
    obtain ⟨c, hc⟩ := hK.scale i φ hφ
    have hg : M.red i (c • φ) ≠ 0 := by
      intro h0
      have := (hM.core_arithmetic_eq_zero_lem_196 i (c • φ) hc.le).mp h0
      rw [hc] at this
      exact lt_irrefl _ this
    have e : (fun P => M.idealIdealDef Ω ⟨i, P⟩ (φ / G ⟨i, P⟩)) = ⇑(core_arithmetic_eq_lem_300 L (M.red i (c • φ)) + artinGaloisDef_404 M G i) := by
      funext P
      rw [ArtinGaloisNs1308.artin_galois_eq_lem_186 hK _ hφ (hG.ne _), hK.matrix_linear_eq_of_ideal_lem_72 ⟨i, P⟩ φ c hc, Finsupp.add_apply,
        supp_eq_lem hC.val_fld_6160 hg, (h_step_hyp_5546 ⟨i, P⟩).1]
      simp only
      ring
    refine ⟨?_, ?_⟩
    · have := (core_arithmetic_eq_lem_300 L (M.red i (c • φ)) + artinGaloisDef_404 M G i).finite_support
      refine this.subset fun P hP => ?_
      have h' := congrFun e P
      simp only [Set.mem_setOf_eq] at hP
      simp only [Function.mem_support]
      rw [← h']
      exact hP
    · rw [e, ArtinGaloisNs1308.sum_eq_lem_1674, SchemesCurvesNs8.witt_subspace_le_lem_1044, hC.val_fld_6542 L _ _ hg, zero_add]
      rfl
  have star : ∀ β : S.CoreArithmeticNs3758,
      M.convex_measure_eq_lem_120 β (log_height_le_lem_26 M G) + (if β ∈ S.convexMeasureDef_14 then M.convex_measure_eq_lem_120 (S.matrix_linear_eq_lem_3368 β) (log_height_le_lem_26 M G) else 0) =
      artinGaloisDef_404 M G β.1 β.2 + (if β ∈ S.convexMeasureDef_14 then artinGaloisDef_404 M G (S.matrix_linear_eq_lem_3368 β).1 (S.matrix_linear_eq_lem_3368 β).2 else 0) := by
    intro β
    rw [← M.sum_mem_lem_2022 (log_height_le_lem_26 M G) β]
    have e1 : ∑ᶠ (x) (_ : M.Over x β), log_height_le_lem_26 M G x = ∑ᶠ (x) (_ : M.Over x β), -x.nat_deg_exists_lem (G β) :=
      finsum_congr fun x => finsum_congr fun hx => h_step_hyp_37896 x β hx
    rw [e1]
    simp_rw [finsum_neg_distrib]
    rw [k.MatrixLinearNs108 ht hM β (hG.ne β), (h_step_hyp_5546 β).1, (h_step_hyp_5546 β).2.1]
    split_ifs <;> ring
  have one : (log_height_le_lem_26 M G).deg_ne_lem = ∑ i, artinGaloisDef_464 M G i := by
    set T : Finset S.CoreArithmeticNs3758 := S.convexMeasureDef_14 ∪ (log_height_le_lem_26 M G).support.image M.sp ∪
      Finset.univ.sigma fun i => (artinGaloisDef_404 M G i).support with hT
    have h1 : (log_height_le_lem_26 M G).deg_ne_lem = ∑ β ∈ T, M.convex_measure_eq_lem_120 β (log_height_le_lem_26 M G) :=
      M.sum_mem_of_supp_lem _ T fun x hx => by
        rw [hT]
        exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
    have h2 : ∑ i, artinGaloisDef_464 M G i = ∑ β ∈ T, artinGaloisDef_404 M G β.1 β.2 :=
      S.sum_mem_lem_520 (artinGaloisDef_404 M G) T fun i P hP => by
        rw [hT]
        exact Finset.mem_union_right _
          (Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finsupp.mem_support_iff.mpr hP⟩)
    have hsub : S.convexMeasureDef_14 ⊆ T := by
      rw [hT]; exact Finset.subset_union_left.trans Finset.subset_union_left
    rw [h1, h2, ← Finset.sum_sdiff hsub, ← Finset.sum_sdiff hsub (f := fun β => artinGaloisDef_404 M G β.1 β.2)]
    have ho : ∑ β ∈ T \ S.convexMeasureDef_14, M.convex_measure_eq_lem_120 β (log_height_le_lem_26 M G) = ∑ β ∈ T \ S.convexMeasureDef_14, artinGaloisDef_404 M G β.1 β.2 := by
      refine Finset.sum_congr rfl fun β hβ => ?_
      have := star β
      simp only [if_neg (Finset.mem_sdiff.mp hβ).2, add_zero] at this
      exact this
    have hn : ∑ β ∈ S.convexMeasureDef_14, (M.convex_measure_eq_lem_120 β (log_height_le_lem_26 M G) + M.convex_measure_eq_lem_120 (S.matrix_linear_eq_lem_3368 β) (log_height_le_lem_26 M G)) =
        ∑ β ∈ S.convexMeasureDef_14, (artinGaloisDef_404 M G β.1 β.2 + artinGaloisDef_404 M G (S.matrix_linear_eq_lem_3368 β).1 (S.matrix_linear_eq_lem_3368 β).2) := by
      refine Finset.sum_congr rfl fun β hβ => ?_
      have := star β
      simp only [if_pos hβ] at this
      exact this
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      S.sum_mem_lem_366 (fun β => M.convex_measure_eq_lem_120 β (log_height_le_lem_26 M G)),
      S.sum_mem_lem_366 (fun β => artinGaloisDef_404 M G β.1 β.2)] at hn
    rw [ho]
    simp only at hn ⊢
    omega
  refine ⟨one, two, ?_⟩
  intro φ hφ i core_arithmetic_eq_lem_15176
  have h_ne_zero_hyp_34 : φ ≠ 0 := by
    rintro rfl
    rw [map_zero] at core_arithmetic_eq_lem_15176
    exact h_step_hyp_31912 i core_arithmetic_eq_lem_15176.symm
  rw [← (two φ h_ne_zero_hyp_34 i).2]
  refine finsum_nonneg fun P => ?_
  set β : S.CoreArithmeticNs3758 := ⟨i, P⟩ with hβ
  have hO : φ / G β ∈ M.CoreArithmeticNs16 β := hφ β
  have hv1 : M.v β.1 (φ / G β) = 1 := by
    rw [map_div₀, ← (h_step_hyp_5546 β).2.2.1]
    simp only [hβ]
    rw [core_arithmetic_eq_lem_15176]
    exact div_self (h_step_hyp_31912 i)
  have polynomial_rings_eq_lem_5442 : M.idealIdealDef Ω β (φ / G β) = β.2.nat_deg_exists_lem (M.red β.1 (φ / G β)) := by
    have := hK.matrix_linear_eq_of_ideal_lem_72 β (φ / G β) 1 (by rw [one_smul]; exact hv1)
    rwa [one_smul] at this
  have hR := (h_eq_hyp_7482 L Ω F t ht X b S M hM).2 β
  have hreg : β.2.suppSumProdDef 0 (M.red β.1 (φ / G β)) := ((hR.1 _).mp (hR.2.2.2 _ hO).1).2
  have coeff_ne_zero_of_val_lem : M.red β.1 (φ / G β) ≠ 0 := by
    intro h0
    have := (hM.core_arithmetic_eq_zero_lem_196 β.1 _ hv1.le).mp h0
    rw [hv1] at this
    exact lt_irrefl _ this
  show 0 ≤ M.idealIdealDef Ω β (φ / G β)
  rw [polynomial_rings_eq_lem_5442]
  rcases hreg with h | h
  · exact absurd h coeff_ne_zero_of_val_lem
  · exact h

end Arithmetic2.Parshin.CoreArithmeticNs12
