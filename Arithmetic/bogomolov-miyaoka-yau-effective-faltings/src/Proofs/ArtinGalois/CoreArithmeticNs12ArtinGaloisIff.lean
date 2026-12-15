import Proofs.ArtinGalois.ParshinArtinGaloisEq
import Proofs.MatrixLinear.CoreArithmeticNs12ArtinGaloisStruct86

noncomputable section

namespace Arithmetic2.Parshin.CoreArithmeticNs12

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical Matrix

namespace ArtinGaloisNs2670

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

omit [Algebra L Ω] in
theorem artin_galois_iff_lem_772 {S : MatrixLinearNs2202 L} (M : ComplexAnalyticNs64 Ω F S) {β : S.CoreArithmeticNs3758} {x : F} (h : x ∈ M.CoreArithmeticNs16 β) :
    x ∈ M.CoreArithmeticNs16 (S.matrix_linear_eq_lem_3368 β) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun y hy => h1 y ?_, h3, by rw [S.prop_fld_1118]; exact h2⟩
  unfold ComplexAnalyticNs64.Over at hy ⊢
  rw [S.prop_fld_1118] at hy
  exact hy.symm

theorem artin_galois_mem_lem_760 {S : MatrixLinearNs2202 L} {β : S.CoreArithmeticNs3758} (h : β ∈ S.convexMeasureDef_14) : S.matrix_linear_eq_lem_3368 β ∈ S.convexMeasureDef_14 := by
  unfold MatrixLinearNs2202.convexMeasureDef_14 at h ⊢
  rw [Set.Finite.mem_toFinset] at h ⊢
  intro h'
  rw [S.prop_fld_1118] at h'
  exact h h'.symm

theorem artin_galois_mem_lem_76 {S : MatrixLinearNs2202 L} (i : S.ι) (P : Place L (S.K i)) :
    S.matrixLinearDef_696 i P = if (⟨i, P⟩ : S.CoreArithmeticNs3758) ∈ S.convexMeasureDef_14 then 1 else 0 := by
  unfold MatrixLinearNs2202.matrixLinearDef_696
  apply SchemesCurvesNs8.matrix_linear_eq_of_supp_lem_20
  refine (Set.Finite.preimage (f := Sigma.mk i) (fun _ _ _ _ h => sigma_mk_injective h)
    S.convexMeasureDef_14.finite_toSet).subset ?_
  intro P hP
  by_contra h
  apply hP
  show (if (⟨i, P⟩ : S.CoreArithmeticNs3758) ∈ S.convexMeasureDef_14 then (1 : ℤ) else 0) = 0
  rw [ite_eq_right_iff]
  exact fun h' => absurd h' h

theorem artin_galois_le_lem_3216 {S : MatrixLinearNs2202 L} (i : S.ι) (P : Place L (S.K i)) : 0 ≤ S.matrixLinearDef_696 i P := by
  rw [artin_galois_mem_lem_76]
  split_ifs <;> norm_num

theorem witt_subspace_le_lem_98 {K : Type} [Field K] [Algebra L K] {D : SchemesCurvesNs8 L K} (hD : 0 ≤ D) :
    0 ≤ D.deg_ne_lem := by
  unfold SchemesCurvesNs8.deg_ne_lem Finsupp.sum
  exact Finset.sum_nonneg fun P _ => by simpa using hD P

end ArtinGaloisNs2670

theorem ArtinGaloisNs2670 : IsMatrixLinearEqPred1144 := by
  intro k hR val_fld_2938 h_le_hyp_5934 hO L Ω F _ _ _ _ _ _ t ht X b S M hM G n a hG hn ha
  have cl := k.polynomial_rings_mem_of_has_deriv_deriv_lem
  have h_step_hyp_11146 := cl.val_eq_lem_308
  have h_step_hyp_57086 := cl.artinGaloisDef_482
  have convexMeasureDef_372 := k.artin_galois_prop_lem_12 ht hM
  obtain ⟨-, hRb⟩ := hR L Ω F t ht X b S M hM
  have g1 := val_fld_2938 L Ω F t ht X b S M hM G hG
  have combinatorics_graph_eq_lem_462 := hO L Ω F t ht X b S M hM
  have reg : ∀ β, ∀ x ∈ M.CoreArithmeticNs16 β, M.v β.1 x ≤ 1 ∧ β.2.suppSumProdDef 0 (M.red β.1 x) := fun β x hx =>
    ((hRb β).1 x).1 ((hRb β).2.2.2 x hx).1
  have hsub : ∀ i x y, M.v i x ≤ 1 → M.v i y ≤ 1 → M.v i (x - y) ≤ 1 := fun i x y hx hy =>
    ((M.v i).map_sub x y).trans (max_le hx hy)
  have hc : ∀ i, ∃ c : Ω, ∀ P, M.v i (c • G ⟨i, P⟩) = 1 := by
    intro i
    have := cl.val_fld_5518 L (S.K i)
    obtain ⟨P0⟩ : Nonempty (Place L (S.K i)) := inferInstance
    obtain ⟨c, hc⟩ := convexMeasureDef_372.scale i (G ⟨i, P0⟩) (hG.ne _)
    refine ⟨c, fun P => ?_⟩
    rw [convexMeasureDef_372.smul] at hc ⊢
    rwa [hG.size i P P0]
  choose c hc using hc
  have h_step_hyp_44044 : ∀ β : S.CoreArithmeticNs3758, M.v β.1 (c β.1 • G β) = 1 := fun β => hc β.1 β.2
  have hc0 : ∀ β : S.CoreArithmeticNs3758, algebraMap Ω F (c β.1) ≠ 0 := fun β h0 => by
    have := h_step_hyp_44044 β
    rw [Algebra.smul_def, h0, zero_mul, map_zero] at this
    exact zero_ne_one this
  have hW : ∀ β : S.CoreArithmeticNs3758, M.red β.1 (c β.1 • G β) ≠ 0 := fun β h0 => by
    have := ((hM.core_arithmetic_eq_zero_lem_196 β.1 _ (h_step_hyp_44044 β).le).mp h0)
    rw [h_step_hyp_44044 β] at this
    exact lt_irrefl _ this
  have h_eq_hyp_6104 : ∀ β : S.CoreArithmeticNs3758, artinGaloisDef_404 M G β.1 β.2 = -β.2.nat_deg_exists_lem (M.red β.1 (c β.1 • G β)) := fun β => by
    rw [(g1.2.1 β).1, convexMeasureDef_372.matrix_linear_eq_of_ideal_lem_72 β (G β) (c β.1) (h_step_hyp_44044 β)]
  have h_integrable_hyp_114 : ∀ β : S.CoreArithmeticNs3758, β.2.suppSumProdDef (-β.2.nat_deg_exists_lem (M.red β.1 (c β.1 • G β)))
      (M.red β.1 (c β.1 • G β))⁻¹ := fun β =>
    (β.2.matrix_linear_iff_lem_570 (inv_ne_zero (hW β))).mpr (by rw [β.2.artin_galois_eq_lem_9850 h_step_hyp_11146 (hW β)])
  have hca : ∀ β : S.CoreArithmeticNs3758, c β.1 • a β = (a β / G β) * (c β.1 • G β) := fun β => by
    rw [Algebra.smul_def, Algebra.smul_def]
    field_simp [hG.ne β]
  have h_det_lt_hyp_2 : ∀ β : S.CoreArithmeticNs3758, M.v β.1 (c β.1 • a β) ≤ 1 := fun β => by
    rw [hca, map_mul, h_step_hyp_44044, mul_one]
    exact (reg β _ (ha β).1).1
  have hA : ∀ β : S.CoreArithmeticNs3758, β.2.suppSumProdDef (β.2.nat_deg_exists_lem (M.red β.1 (c β.1 • G β))) (M.red β.1 (c β.1 • a β)) :=
    fun β => by
      rw [hca, hM.zmod_le_lem_74 _ _ _ (reg β _ (ha β).1).1 (h_step_hyp_44044 β).le]
      simpa using β.2.matrix_linear_le_lem_176 h_step_hyp_11146 (reg β _ (ha β).1).2 ((β.2.matrix_linear_iff_lem_570 (hW β)).mpr le_rfl)
  have hf : ∀ i, ∃ f : S.K i, ∀ P : Place L (S.K i),
      P.suppSumProdDef (n i P + S.matrixLinearDef_696 i P - artinGaloisDef_404 M G i P) (f - M.red i (c i • a ⟨i, P⟩)) := by
    intro i
    set E : SchemesCurvesNs8 L (S.K i) := artinGaloisDef_404 M G i - n i - S.matrixLinearDef_696 i with hE
    have hbot : matrixDef_200 L ((1 : ℤ) • (S.X i).K + -E) = ⊥ := by
      apply cl.val_fld_1184
      rw [SchemesCurvesNs8.witt_subspace_le_lem_1044, SchemesCurvesNs8.matrix_linear_le_lem_708, SchemesCurvesNs8.matrix_linear_eq_lem_5160, hE, SchemesCurvesNs8.tot_deg_le_of_mvpoly_poly_lem_258,
        SchemesCurvesNs8.tot_deg_le_of_mvpoly_poly_lem_258]
      have h1 : S.d i + (n i).deg_ne_lem < (artinGaloisDef_404 M G i).deg_ne_lem := (hn i).2
      have h2 : S.d i = ((S.X i).K + S.matrixLinearDef_696 i).deg_ne_lem := rfl
      rw [SchemesCurvesNs8.witt_subspace_le_lem_1044] at h2
      omega
    obtain ⟨f, hf1, hf2⟩ := (cl.core_arithmetic_eq_lem_1738 L (S.K i) (S.X i) E ((n i).support ∪ (S.matrixLinearDef_696 i).support)
      fun P => M.red i (c i • a ⟨i, P⟩)).mpr (by
        intro q hq
        have polynomial_rings_eq_lem_1442 : q = 0 := by
          have h' : q ∈ matrixDef_200 L ((1 : ℤ) • (S.X i).K + -E) := hq
          rw [hbot] at h'
          exact (Submodule.mem_bot L).mp h'
        subst polynomial_rings_eq_lem_1442
        apply Finset.sum_eq_zero
        intro P _
        have h3 := (cl.val_fld_5768 L (S.K i) (S.X i) P 0 0 0).1
        simp only [mul_zero, add_zero] at h3 ⊢
        linear_combination -h3)
    refine ⟨f, fun P => ?_⟩
    have h_step_hyp_12922 : -(E P) = n i P + S.matrixLinearDef_696 i P - artinGaloisDef_404 M G i P := by
      rw [hE]
      simp only [Finsupp.coe_sub, Pi.sub_apply]
      ring
    by_cases hP : P ∈ (n i).support ∪ (S.matrixLinearDef_696 i).support
    · rw [← h_step_hyp_12922]
      exact hf1 P hP
    · have core_arithmetic_le_lem_1142 : n i P = 0 := by
        by_contra h0
        exact hP (Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr h0))
      have h_le_hyp_10988 : S.matrixLinearDef_696 i P = 0 := by
        by_contra h0
        exact hP (Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr h0))
      rw [← h_step_hyp_12922]
      apply P.matrix_linear_eq_lem_4472 h_step_hyp_11146 h_step_hyp_57086 (hf2 P hP)
      rw [h_step_hyp_12922, core_arithmetic_le_lem_1142, h_le_hyp_10988, zero_add, zero_sub, h_eq_hyp_6104 ⟨i, P⟩, neg_neg]
      exact hA ⟨i, P⟩
  choose f hf using hf
  have hlift : ∀ i, ∃ y : F, M.v i y ≤ 1 ∧ M.red i y = f i := fun i => hM.prop_fld_1048 i (f i)
  choose y hyv hyr using hlift
  set h : S.ι → F := fun i => (c i)⁻¹ • y i with hh
  have log_height_le_lem_26 : ∀ β : S.CoreArithmeticNs3758, ∀ x, M.v β.1 x ≤ 1 → M.v β.1 (x / (c β.1 • G β)) ≤ 1 ∧
      M.red β.1 (x / (c β.1 • G β)) = M.red β.1 x * (M.red β.1 (c β.1 • G β))⁻¹ := by
    intro β x hx
    have hi : M.v β.1 (c β.1 • G β)⁻¹ = 1 := by rw [map_inv₀, h_step_hyp_44044, inv_one]
    refine ⟨by rw [map_div₀, h_step_hyp_44044, div_one]; exact hx, ?_⟩
    rw [div_eq_mul_inv, hM.zmod_le_lem_74 _ _ _ hx hi.le, convexMeasureDef_372.inv _ _ (h_step_hyp_44044 β)]
  have h_step_hyp_47188 : ∀ β : S.CoreArithmeticNs3758, h β.1 / G β = y β.1 / (c β.1 • G β) := fun β => by
    simp only [hh, Algebra.smul_def, map_inv₀]
    have := hc0 β
    field_simp [hG.ne β]
  have h_step_hyp_10138 : ∀ β : S.CoreArithmeticNs3758, (h β.1 - a β) / G β = (y β.1 - c β.1 • a β) / (c β.1 • G β) :=
    fun β => by
      simp only [hh, Algebra.smul_def, map_inv₀]
      have := hc0 β
      field_simp [hG.ne β]
  have h_step_hyp_46954 : ∀ β : S.CoreArithmeticNs3758, M.v β.1 (h β.1 / G β) ≤ 1 := fun β => by
    rw [h_step_hyp_47188]
    exact (log_height_le_lem_26 β _ (hyv β.1)).1
  have h_step_hyp_21958 : ∀ β : S.CoreArithmeticNs3758, M.v β.1 ((h β.1 - a β) / G β) ≤ 1 := fun β => by
    rw [sub_div]
    exact hsub _ _ _ (h_step_hyp_46954 β) (reg β _ (ha β).1).1
  have key : ∀ β : S.CoreArithmeticNs3758, β.2.suppSumProdDef (n β.1 β.2 + S.matrixLinearDef_696 β.1 β.2)
      (M.red β.1 ((h β.1 - a β) / G β)) := fun β => by
    have core_arithmetic_eq_lem_15176 := hsub _ _ _ (hyv β.1) (h_det_lt_hyp_2 β)
    rw [h_step_hyp_10138, (log_height_le_lem_26 β _ core_arithmetic_eq_lem_15176).2, convexMeasureDef_372.sub _ _ _ (hyv β.1) (h_det_lt_hyp_2 β), hyr]
    refine β.2.sum_mem_lem_1812 (le_of_eq ?_) (β.2.matrix_linear_le_lem_176 h_step_hyp_11146 (hf β.1 β.2) (h_integrable_hyp_114 β))
    rw [h_eq_hyp_6104 β]
    ring
  have polynomial_rings_prop_lem_284 : ∀ (γ : S.CoreArithmeticNs3758) (x z : F), M.v γ.1 x ≤ 1 → M.v γ.1 z ≤ 1 → γ.2.suppSumProdDef 0 (M.red γ.1 z) →
      γ.2.suppSumProdDef 1 (M.red γ.1 (x - z)) → γ.2.suppSumProdDef 0 (M.red γ.1 x) ∧ M.ev γ x = M.ev γ z := by
    intro γ x z hx hz h_step_hyp_21172 h1
    have hr : M.red γ.1 x = M.red γ.1 (x - z) + M.red γ.1 z := by
      rw [← hM.zmod_le_lem_42 _ _ _ (hsub _ _ _ hx hz) hz, sub_add_cancel]
    refine ⟨by rw [hr]; exact h_step_hyp_57086 _ _ γ.2 0 _ _ (γ.2.sum_mem_lem_1812 (by norm_num) h1) h_step_hyp_21172, ?_⟩
    show γ.2.val (M.red γ.1 x) = γ.2.val (M.red γ.1 z)
    apply γ.2.matrix_linear_eq_lem_226 h_step_hyp_11146 h_step_hyp_57086 cl.val_fld_270 cl.val_fld_4816
    rw [hr, add_sub_assoc]
    exact h_step_hyp_57086 _ _ γ.2 1 _ _ h1 (γ.2.matrix_linear_prop_lem_254 cl.val_fld_4816 h_step_hyp_21172)
  have matrix_linear_prop_of_mvpoly_poly_lem_446 : ∀ (γ : S.CoreArithmeticNs3758) (x z : F), M.v γ.1 x ≤ 1 → M.v γ.1 z ≤ 1 →
      γ.2.suppSumProdDef 0 (M.red γ.1 z) → γ.2.suppSumProdDef 0 (M.red γ.1 (x - z)) → γ.2.suppSumProdDef 0 (M.red γ.1 x) := by
    intro γ x z hx hz h_step_hyp_21172 h0
    rw [← sub_add_cancel x z, hM.zmod_le_lem_42 _ _ _ (hsub _ _ _ hx hz) hz]
    exact h_step_hyp_57086 _ _ γ.2 0 _ _ h0 h_step_hyp_21172
  have h_step_hyp_47926 : ∀ β : S.CoreArithmeticNs3758, h β.1 / G β ∈ IsArtinGaloisIffPred16 M β := fun β => by
    rw [(hRb β).1]
    have hz := reg β _ (ha β).1
    refine ⟨h_step_hyp_46954 β, matrix_linear_prop_of_mvpoly_poly_lem_446 β _ _ (h_step_hyp_46954 β) hz.1 hz.2 ?_⟩
    rw [← sub_div]
    refine β.2.sum_mem_lem_1812 ?_ (key β)
    have := (hn β.1).1 β.2
    have := ArtinGaloisNs2670.artin_galois_le_lem_3216 β.1 β.2
    simp only [Finsupp.coe_zero, Pi.zero_apply] at *
    omega
  have hnn : ∀ γ : S.CoreArithmeticNs3758, γ ∈ S.convexMeasureDef_14 → 1 ≤ n γ.1 γ.2 + S.matrixLinearDef_696 γ.1 γ.2 := fun γ hγ => by
    have hc1 : S.matrixLinearDef_696 γ.1 γ.2 = 1 := by
      rw [ArtinGaloisNs2670.artin_galois_mem_lem_76]
      split_ifs with h'
      · rfl
      · exact absurd hγ h'
    have := (hn γ.1).1 γ.2
    simp only [Finsupp.coe_zero, Pi.zero_apply] at this
    omega
  have coreArithmeticDef_2740 : ∀ β ∈ S.convexMeasureDef_14, M.ev β (h β.1 / G β) = M.ev (S.matrix_linear_eq_lem_3368 β) (h (S.matrix_linear_eq_lem_3368 β).1 / G β) := by
    intro β hβ
    have hz := reg β _ (ha β).1
    have e1 := (polynomial_rings_prop_lem_284 β _ _ (h_step_hyp_46954 β) hz.1 hz.2 (by
      rw [← sub_div]; exact β.2.sum_mem_lem_1812 (hnn β hβ) (key β))).2
    have hγ : S.matrix_linear_eq_lem_3368 β ∈ S.convexMeasureDef_14 := ArtinGaloisNs2670.artin_galois_mem_lem_760 hβ
    have h_eq_hyp_3046 := reg (S.matrix_linear_eq_lem_3368 β) _ (ArtinGaloisNs2670.artin_galois_iff_lem_772 M (ha β).1)
    have h_eq_hyp_584 := reg (S.matrix_linear_eq_lem_3368 β) _ (ArtinGaloisNs2670.artin_galois_iff_lem_772 M (hG.matrix_linear_eq_lem_3368 β))
    have h_eq_hyp_6114 : a (S.matrix_linear_eq_lem_3368 β) = a β := (ha β).2
    have h_step_hyp_25706 : h (S.matrix_linear_eq_lem_3368 β).1 / G β = (h (S.matrix_linear_eq_lem_3368 β).1 / G (S.matrix_linear_eq_lem_3368 β)) * (G (S.matrix_linear_eq_lem_3368 β) / G β) := by
      field_simp [hG.ne β, hG.ne (S.matrix_linear_eq_lem_3368 β)]
    have h_step_hyp_53464 : h (S.matrix_linear_eq_lem_3368 β).1 / G β - a β / G β =
        ((h (S.matrix_linear_eq_lem_3368 β).1 - a (S.matrix_linear_eq_lem_3368 β)) / G (S.matrix_linear_eq_lem_3368 β)) * (G (S.matrix_linear_eq_lem_3368 β) / G β) := by
      rw [h_eq_hyp_6114]
      field_simp [hG.ne β, hG.ne (S.matrix_linear_eq_lem_3368 β)]
    have hx' : M.v (S.matrix_linear_eq_lem_3368 β).1 (h (S.matrix_linear_eq_lem_3368 β).1 / G β) ≤ 1 := by
      rw [h_step_hyp_25706, map_mul]
      exact mul_le_one' (h_step_hyp_46954 _) h_eq_hyp_584.1
    have e2 := (polynomial_rings_prop_lem_284 (S.matrix_linear_eq_lem_3368 β) _ _ hx' h_eq_hyp_3046.1 h_eq_hyp_3046.2 (by
      rw [h_step_hyp_53464, hM.zmod_le_lem_74 _ _ _ (h_step_hyp_21958 _) h_eq_hyp_584.1]
      refine (S.matrix_linear_eq_lem_3368 β).2.sum_mem_lem_1812 ?_ ((S.matrix_linear_eq_lem_3368 β).2.matrix_linear_le_lem_176 h_step_hyp_11146 (key _) h_eq_hyp_584.2)
      have := hnn _ hγ
      omega)).2
    have matrix_linear_eq_lem_9940 := ((hRb β).2.2.2 _ (ha β).1).2.1
    rw [e1, e2, matrix_linear_eq_lem_9940]
  have h_step_hyp_1820 : ConvexMeasureConeNs24 M G (∅ : Set S.ι) := by
    refine ⟨fun β _ h0 => by simp at h0, fun i h0 => by simp at h0, fun i _ => ?_⟩
    have := ArtinGaloisNs2670.witt_subspace_le_lem_98 (hn i).1
    have h1 := (hn i).2
    omega
  obtain ⟨-, hon⟩ := combinatorics_graph_eq_lem_462 G ∅ hG h_step_hyp_1820
  obtain ⟨φ, hφ, h_step_hyp_6570⟩ := hon h h_step_hyp_47926 coreArithmeticDef_2740
  refine ⟨φ, hφ, fun β => ?_⟩
  have log_height_finrank_log_le_lem_8 : artinGaloisDef_732 M G β.1 = M.v β.1 (G β) := (g1.2.1 β).2.2.1
  have h_ne_zero_hyp_1506 : 0 < M.v β.1 (G β) := by
    rw [pos_iff_ne_zero]
    exact (M.v β.1).ne_zero_iff.mpr (hG.ne β)
  have hlt : M.v β.1 ((φ - h β.1) / G β) < 1 := by
    rw [map_div₀, div_lt_one h_ne_zero_hyp_1506, ← log_height_finrank_log_le_lem_8]
    exact h_step_hyp_6570 β.1
  have hsplit : (φ - a β) / G β = (φ - h β.1) / G β + (h β.1 - a β) / G β := by ring
  rw [hsplit, hM.zmod_le_lem_42 _ _ _ hlt.le (h_step_hyp_21958 β), (hM.core_arithmetic_eq_zero_lem_196 _ _ hlt.le).mpr hlt, zero_add]
  exact key β

end Arithmetic2.Parshin.CoreArithmeticNs12
