import Proofs.WittSubspace.AbelianHeightsStateNsWittSubspace970
import Proofs.WittSubspace.SchemesCurvesNs12InfPlaceLog
import Proofs.WittSubspace.ArtinGaloisNs2378SchemesCurves8

noncomputable section
namespace Arithmetic2.SmoothCurve.ArtinGaloisNs2378
open AbelianHeightsStateNs SmoothCurve.SchemesCurvesNs12 NumberField Module Height

theorem sumDef_378 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (v : AbsoluteValue F ℝ) (m M N : ℕ)
    (τ s : K) (hW : ∀ W : ValuationSubring K, (∀ a, algebraMap F K a ∈ W ↔ v a ≤ 1) →
      ∃ z : K × K, IsFinrankNeZeroPred12 F τ M z ∧ (N : K) * (s * (z.1 / z.2) ^ m) ∈ W) :
    IsLogarithmic (((N : K) * s) • power_2 F m (KaehlerDifferential.D F K τ)) v := by
  intro W core_arithmetic_eq_lem_15176
  obtain ⟨⟨u, d⟩, ⟨hD, hd, -⟩, hf⟩ := hW W core_arithmetic_eq_lem_15176
  simp only at hD hd
  refine ⟨(N : K) * (s * (u / d) ^ m), hf, u, ?_⟩
  by_cases hu : u = 0
  · subst hu
    have h0 : KaehlerDifferential.D F K τ = 0 := by
      rw [map_zero, eq_comm, smul_eq_zero] at hD
      exact hD.resolve_left hd
    rcases m with _ | m
    · simp [h0]
    · simp [h0, MatrixLinearDefsNs.artin_galois_eq_zero_lem_488]
  · rw [hD, smul_smul, MatrixLinearDefsNs.schemes_curves_eq_lem_836, smul_smul, mul_assoc (N : K), mul_assoc s,
      ← mul_pow, show u / d * (u⁻¹ * d) = 1 by field_simp, one_pow, mul_one]

theorem fin_place_log_finite_of_finrank_lem {E : Type} [Field E] [NumberField E] (N : ℕ) (hN : 0 < N) (α : FinitePlace E → E)
    (hα : ∀ v, α v ≠ 0) (hfin : (Set.range α).Finite) : {v : FinitePlace E | v ((N : E) * α v) ≠ 1}.Finite ∧
      ∑ᶠ v : FinitePlace E, Real.log (v ((N : E) * α v)) =
        -(finrank ℚ E * Real.log N) + ∑ᶠ v : FinitePlace E, Real.log (v (α v)) := by
  have val_fld_4070 : (N : E) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hS : (⋃ a ∈ Set.range α, Function.mulSupport (fun v : FinitePlace E => v a)).Finite :=
    hfin.biUnion fun a ⟨w, hw⟩ => hw ▸ FinitePlace.hasFiniteMulSupport (hα w)
  have h_le_hyp_12420 : (Function.mulSupport (fun v : FinitePlace E => v (N : E))).Finite :=
    FinitePlace.hasFiniteMulSupport val_fld_4070
  have hsub : ∀ v : FinitePlace E, v (α v) ≠ 1 →
      v ∈ ⋃ a ∈ Set.range α, Function.mulSupport (fun v : FinitePlace E => v a) :=
    fun v core_arithmetic_eq_lem_15176 => Set.mem_biUnion ⟨v, rfl⟩ core_arithmetic_eq_lem_15176
  constructor
  · refine (h_le_hyp_12420.union hS).subset fun v core_arithmetic_eq_lem_15176 => ?_
    by_contra H
    rw [Set.mem_union, not_or] at H
    apply core_arithmetic_eq_lem_15176
    have h1 : v (N : E) = 1 := by simpa [Function.mem_mulSupport] using H.1
    have h2 : v (α v) = 1 := by
      by_contra H2
      exact H.2 (hsub v H2)
    simp only [map_mul, h1, h2, mul_one]
  · rw [← fin_place_finrank_eq_of_sum_lem N hN, ← finsum_add_distrib]
    · congr 1
      ext v
      rw [map_mul, Real.log_mul ((map_ne_zero v).mpr val_fld_4070) ((map_ne_zero v).mpr (hα v))]
    · exact h_le_hyp_12420.subset fun v core_arithmetic_eq_lem_15176 h1 => core_arithmetic_eq_lem_15176 (by beta_reduce at h1 ⊢; rw [h1, Real.log_one])
    · exact hS.subset fun v core_arithmetic_eq_lem_15176 => hsub v fun h1 => core_arithmetic_eq_lem_15176 (by beta_reduce; rw [h1, Real.log_one])

theorem polynomial_rings_eq_lem_6268 : CoreArithmeticStruct526 → IsValLePred10 := by
  intro G m k M N hm
  have gauge := G.val_fld_5766
  refine ⟨(k + 2) * Real.log ((N : ℕ) : ℝ), ?_⟩
  intro E _ _ C x T n n' a b h ha hb h_step_hyp_33396 hcan
  obtain ⟨τ, l, Y, Z, hτ, hl, hY, h_step_hyp_32108, IsConvexMeasureExistsPred82, hZc, h_eq_hyp_5914⟩ := h_step_hyp_33396
  choose y h_eq_hyp_3080 h_step_hyp_59288 h_step_hyp_18754 using fun v : InfinitePlace E =>
    h_eq_hyp_5914 (fun N' => {e : E | ‖v.embedding e‖ ≤ ((N' : ℕ) : ℝ)}) ((gauge E).2.1 v.embedding)
  choose y' h_mem_hyp_1570 h_step_hyp_17170 h_step_hyp_31390 using fun v : FinitePlace E =>
    h_eq_hyp_5914 (fun N' => {e : E | v (((N' : ℕ) : E) * e) ≤ 1}) ((gauge E).2.2 v)
  have hfin : (Set.range fun v : FinitePlace E => (y' v).2).Finite :=
    (hY.image Prod.snd).subset (Set.range_subset_iff.2 fun v => ⟨y' v, h_mem_hyp_1570 v, rfl⟩)
  have val_fld_4070 : ((N : ℕ) : E) ≠ 0 := Nat.cast_ne_zero.mpr N.pos.ne'
  obtain ⟨f1, f2⟩ := fin_place_log_finite_of_finrank_lem N N.pos (fun v => (y' v).2) (fun v => (h_step_hyp_32108 _ (h_mem_hyp_1570 v)).2.2) hfin
  have mvpoly_poly_supp_mem_lem_114 := hcan τ (fun v => (y v).1) (fun v => (y v).2) (fun v => algebraMap E _ ((N : ℕ) : E) * (y' v).1)
    (fun v => ((N : ℕ) : E) * (y' v).2) hτ
    (fun v => ⟨h_step_hyp_32108 _ (h_eq_hyp_3080 v), fun σ hσ => ⟨Z, IsConvexMeasureExistsPred82, hZc, fun χ =>
      h_step_hyp_18754 v (fun N' => {e | ‖χ.1 e‖ ≤ ((N' : ℕ) : ℝ)}) ((gauge C.field).2.1 χ.1) fun M' e he => by
        have matrix_linear_eq_zero_lem_1192 : ‖v.embedding e‖ ≤ ((M' : ℕ) : ℝ) := he
        show ‖χ.1 (algebraMap E C.field e)‖ ≤ ((M' : ℕ) : ℝ)
        rw [← RingHom.comp_apply, χ.2, ← InfinitePlace.apply, hσ, ← InfinitePlace.norm_embedding_eq]
        exact matrix_linear_eq_zero_lem_1192⟩⟩)
    (fun v => ⟨witt_subspace_prop_lem_184 G.val_fld_1456 (h_step_hyp_32108 _ (h_mem_hyp_1570 v)) val_fld_4070, by
      rw [map_natCast]
      exact sumDef_378 v.1 m M N τ (y' v).1 fun W hW => by
        obtain ⟨z, hz, hfz⟩ := h_step_hyp_31390 v (fun M' => {e | ((M' : ℕ) : C.field) * e ∈ W})
          ((gauge C.field).1 W) fun M' e he => by
            have := (hW (((M' : ℕ) : E) * e)).2 he
            show ((M' : ℕ) : C.field) * algebraMap E C.field e ∈ W
            simpa only [map_mul, map_natCast] using this
        exact ⟨z, hZc z hz, hfz⟩⟩) f1
  have hcmp := G.val_fld_5156 E n n' m k N a b l (fun v => (y v).2) (fun v => (y' v).2) hm N.pos ha hb hl hfin
    (fun v => ⟨(h_step_hyp_32108 _ (h_eq_hyp_3080 v)).2.2, by
      obtain ⟨j, hj⟩ := h_step_hyp_59288 v
      exact ⟨j, fun i => by
        obtain ⟨g, hg, e⟩ := hj i
        exact ⟨g, by rw [← InfinitePlace.norm_embedding_eq]; exact hg, e⟩⟩⟩)
    fun v => ⟨(h_step_hyp_32108 _ (h_mem_hyp_1570 v)).2.2, h_step_hyp_17170 v⟩
  rw [f2] at mvpoly_poly_supp_mem_lem_114
  have s1 := mul_le_mul_of_nonneg_left mvpoly_poly_supp_mem_lem_114 (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  linarith

end Arithmetic2.SmoothCurve.ArtinGaloisNs2378
