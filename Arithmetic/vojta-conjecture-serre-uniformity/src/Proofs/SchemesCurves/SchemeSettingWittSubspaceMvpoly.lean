module
public import Proofs.SchemesCurves.SchemeSettingWittSubspaceMvpolyPart2
public import Proofs.SchemesCurves.SchemeSettingSchemesCurvesEqPart4

@[expose] public section

noncomputable section

namespace Arithmetic2.V.SchemeSetting

open AlgebraicGeometry NumberField Module MvPolynomial Arithmetic2.V.EffectiveForm SchemesCurvesNs610

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {g g' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : Bounded2 g P)
    (hg : g ≤ g') : Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem artin_galois_prop_lem_1126 {g g' : ℕ} {τ K : Type} [CommRing K] {w : τ → K} {x : K}
    (h : QuotOfSize g w x) (hg : g ≤ g') : QuotOfSize g' w x := by
  obtain ⟨a, b, ha, hb, coeff_ne_zero_of_val_lem, hab⟩ := h
  exact ⟨a, b, witt_subspace_prop_of_mvpoly_poly_lem_190 ha hg, witt_subspace_prop_of_mvpoly_poly_lem_190 hb hg, coeff_ne_zero_of_val_lem, hab⟩

private theorem artin_galois_prop_lem_3028 {g g' : ℕ} {τ K : Type} [CommRing K] {w : τ → K} {x : K}
    (h : AlgOfSize g w x) (hg : g ≤ g') : AlgOfSize g' w x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 hb hg, hz⟩

private theorem polynomial_rings_exists_of_mvpoly_poly_lem_54 {σ : Type} (P : MvPolynomial σ ℤ) : ∃ g, Bounded2 g P := by
  refine ⟨P.totalDegree + ∑ a ∈ P.support, (P.coeff a).natAbs, by omega, ?_⟩
  calc ∑ a ∈ P.support, (P.coeff a).natAbs ≤ P.totalDegree + ∑ a ∈ P.support, (P.coeff a).natAbs :=
        Nat.le_add_left _ _
    _ ≤ 2 ^ (P.totalDegree + ∑ a ∈ P.support, (P.coeff a).natAbs) := Nat.lt_two_pow_self.le


private theorem schemes_curves_eq_of_submodule_lem {K Ω : Type*} [Field K] [AddCommGroup Ω] [Module K Ω]
    {n : ℕ} (v : Fin n → Ω) (core_arithmetic_eq_lem_15176 : Submodule.span K (Set.range v) = ⊤) (ω : ⋀[K]^n Ω) :
    ∃ f : K, ω = f • exteriorPower.ιMulti K n v := by
  have h_mem_hyp_2074 := exteriorPower.ιMulti_family_span_of_span (n := n) K core_arithmetic_eq_lem_15176
  have hsub : Set.range (exteriorPower.ιMulti_family K n v) ⊆
      {exteriorPower.ιMulti K n v} := by
    rintro x ⟨s, rfl⟩
    rw [Set.mem_singleton_iff, exteriorPower.ιMulti_family]
    congr 1
    have coreArithmeticDef_2274 := (Set.powersetCard.ofFinEmbEquiv.symm s).strictMono.eq_id
    rw [coreArithmeticDef_2274]
    rfl
  have hmem : ω ∈ Submodule.span K {exteriorPower.ιMulti K n v} := by
    have := Submodule.span_mono (R := K) hsub
    rw [h_mem_hyp_2074, top_le_iff] at this
    rw [this]
    exact Submodule.mem_top
  obtain ⟨f, hf⟩ := Submodule.mem_span_singleton.mp hmem
  exact ⟨f, hf.symm⟩


theorem schemes_curves_eq_lem_4048 : IsSchemesCurvesEqPred42 := by
  intro h_step_hyp_56208 h_le_hyp_3118 _ h_le_hyp_1434 h_step_hyp_37434 k _ _ V D hD N ω
  obtain ⟨d⟩ := h_step_hyp_56208 k V D hD
  obtain ⟨T, hind, halg, h_mem_hyp_2074⟩ := submodule_exists_lem_104 h_le_hyp_3118 V d.θ d.prop_fld_510
  obtain ⟨t, u, hu⟩ := schemes_curves_exists_of_ideal_lem_6 h_le_hyp_1434 h_step_hyp_37434 V D hD
  choose gb hgb using halg
  choose det_eq_lem_344 hgu using fun l => artin_galois_exists_lem_72 d.prop_fld_510 (u l)
  choose f hf using fun i => schemes_curves_eq_of_submodule_lem _ h_mem_hyp_2074 (ω i)
  choose convexMeasureDef_320 hgf using fun i => artin_galois_exists_lem_72 d.prop_fld_510 (f i)
  choose gp hgp using fun j => polynomial_rings_exists_of_mvpoly_poly_lem_54 (d.g j)
  have sum_le_lem_220 {n : ℕ} (c : Fin n → ℕ) (i : Fin n) : c i ≤ ∑ j, c j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  refine ⟨(2 * V.M + 1) + d.r + N + t + ∑ b, gb b + ∑ l, det_eq_lem_344 l + ∑ i, convexMeasureDef_320 i + ∑ j, gp j, d, T,
    ⟨⟨?_, hind, fun b => artin_galois_prop_lem_3028 (hgb b) ?_, fun j => witt_subspace_prop_of_mvpoly_poly_lem_190 (hgp j) ?_⟩, ?_,
      ⟨t, ?_, u, fun l => artin_galois_prop_lem_1126 (hgu l) ?_, hu⟩,
      fun i => ⟨f i, artin_galois_prop_lem_1126 (hgf i) ?_, hf i⟩⟩⟩
  · change 2 * V.M + 1 + d.r ≤ _
    omega
  · have := sum_le_lem_220 gb b
    omega
  · have := sum_le_lem_220 gp j
    omega
  · omega
  · omega
  · have := sum_le_lem_220 det_eq_lem_344 l
    omega
  · have := sum_le_lem_220 convexMeasureDef_320 i
    omega

end Arithmetic2.V.SchemeSetting
