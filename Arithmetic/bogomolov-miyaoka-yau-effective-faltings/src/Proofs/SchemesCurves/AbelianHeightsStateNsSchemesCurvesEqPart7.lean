import Proofs.CoreArithmetic.AbelianHeightsStateNsCoreArithmeticStruct36

noncomputable section

namespace Arithmetic2.SmoothCurve.AbelianHeightsStateNs



namespace MatrixLinearNs52
open AlgebraicGeometry CategoryTheory SchemesCurvesNs914 TopologicalSpace

lemma schemes_curves_eq_lem_3736 (Φ : SchemesCurvesNs914) : NoetherianSpace Φ.T := by
  have : IsLocallyNoetherian Φ.T := LocallyOfFiniteType.isLocallyNoetherian Φ.b
  have : CompactSpace Φ.T := QuasiCompact.compactSpace_of_compactSpace Φ.b
  have : IsNoetherian Φ.T := {}
  infer_instance

lemma schemes_curves_eq_lem_864 (Φ : SchemesCurvesNs914) : CompactSpace Φ.X := by
  have : CompactSpace Φ.T := QuasiCompact.compactSpace_of_compactSpace Φ.b
  exact QuasiCompact.compactSpace_of_compactSpace Φ.π

lemma matrix_linear_iff_of_submodule_lem_22 {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U) (x : Γ(X, U))
    (s : Set Γ(X, U)) (h : ∀ z ∈ X.basicOpen x, ∃ b ∈ s, z ∈ X.basicOpen b) :
    x ∈ (Ideal.span s).radical := by
  rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
  rintro p ⟨hp, hpp⟩
  by_contra hx
  let q : Spec Γ(X, U) := (⟨p, hpp⟩ : PrimeSpectrum Γ(X, U))
  have hq : q ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen x := by
    rw [hU.fromSpec_preimage_basicOpen]; exact hx
  obtain ⟨b, hb, hz⟩ := h _ hq
  have hq' : q ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen b := hz
  rw [hU.fromSpec_preimage_basicOpen] at hq'
  exact hq' (hp (Ideal.subset_span hb))

lemma schemes_curves_eq_lem_2294 (hS : SchemesCurvesNs642) (hC : IsPolynomialRingsNeZeroPred34) (Φ : SchemesCurvesNs914) (χ : Φ.ComplexAnalyticNs64) :
    ∃ P : Φ.ConvexMeasureNs1584, P.U = χ.U := by
  have : NoetherianSpace Φ.T := schemes_curves_eq_lem_3736 Φ
  have hft : Algebra.FiniteType χ.A χ.B := by
    obtain ⟨n, P, -⟩ := χ.val_fld_5656
    exact P.toGenerators.finiteType
  obtain ⟨n, u, hu, matrix_eq_zero_lem_168⟩ := hS _ _ χ.δ hft χ.nodal
  have hmem : ∀ b ∈ Ideal.span (Set.range χ.δ),
      ∃ c : Fin n → χ.B, ∑ l, c l * χ.δ (u l) = b := by
    intro b hb
    rw [← matrix_eq_zero_lem_168] at hb
    exact Ideal.mem_span_range_iff_exists_fun.mp hb
  choose γ hγ using fun l => hmem _ (hu l)
  let S : Set Φ.T := {τ | Φ.IsSchemesCurvesEqPred384 τ}
  have hSo : IsOpen S := (hC Φ).2.1
  let G : Set χ.A := {a | (Φ.T.basicOpen (U := χ.V) a : Set Φ.T) ⊆ S ∧
    algebraMap χ.A χ.B a ∈ Ideal.span (Set.range χ.δ)}
  have hcov : S ∩ χ.V ⊆ ⋃ a ∈ G, (Φ.T.basicOpen (U := χ.V) a : Set Φ.T) := by
    rintro τ ⟨h_mem_hyp_1942, h_step_hyp_39522⟩
    obtain ⟨f, hf, hτ⟩ :=
      χ.val_fld_1762.exists_basicOpen_le (V := χ.V ⊓ ⟨S, hSo⟩) ⟨τ, h_step_hyp_39522, h_mem_hyp_1942⟩ h_step_hyp_39522
    have artin_galois_exists_lem_314 : (Φ.T.basicOpen f : Set Φ.T) ⊆ S := fun t ht => (hf ht).2
    have h_integral_hyp_2 : algebraMap χ.A χ.B f ∈ (Ideal.span (Set.range χ.δ)).radical := by
      apply matrix_linear_iff_of_submodule_lem_22 χ.affine
      intro z hz
      change z ∈ Φ.X.basicOpen (Φ.π.appLE χ.V χ.U χ.le f) at hz
      rw [Scheme.basicOpen_appLE] at hz
      obtain ⟨h_mem_hyp_1992, hzf⟩ := hz
      have polynomial_rings_eq_of_mvpoly_poly_lem_560 : Φ.IsSchemesCurvesExistsPred2 z := artin_galois_exists_lem_314 hzf z rfl
      obtain ⟨b, hb⟩ := ((hC Φ).2.2 χ z h_mem_hyp_1992).mp polynomial_rings_eq_of_mvpoly_poly_lem_560
      exact ⟨_, ⟨b, rfl⟩, hb⟩
    obtain ⟨k, hk⟩ := h_integral_hyp_2
    refine Set.mem_biUnion (x := f ^ (k + 1)) ⟨?_, ?_⟩ ?_
    · rw [Scheme.basicOpen_pow _ _ k.succ_pos]; exact artin_galois_exists_lem_314
    · convert Ideal.mul_mem_right (algebraMap χ.A χ.B f) _ hk using 1
      exact (map_pow (algebraMap χ.A χ.B) f (k + 1)).trans (pow_succ _ _)
    · rw [Scheme.basicOpen_pow _ _ k.succ_pos]; exact hτ
  obtain ⟨g, h_le_hyp_13138, hgf, matrix_linear_mem_lem_2216⟩ := (NoetherianSpace.isCompact (S ∩ χ.V)).elim_finite_subcover_image
    (fun a _ => (Φ.T.basicOpen (U := χ.V) a).isOpen) hcov
  have h_mem_hyp_2002 : ∀ a : χ.A, ∃ c : Fin n → χ.B,
      a ∈ G → ∑ l, c l * χ.δ (u l) = algebraMap χ.A χ.B a := by
    intro a
    by_cases ha : a ∈ G
    · obtain ⟨c, hc⟩ := hmem _ ha.2
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => (ha h).elim⟩
  choose h hh using h_mem_hyp_2002
  refine ⟨{
    toComplexAnalyticNs64 := χ
    n := n
    u := u
    γ := γ
    g := g
    h := h
    finite := hgf
    eq := fun l => (hγ l).symm
    eq' := fun a ha => (hh a (h_le_hyp_13138 ha)).symm
    smooth := ?_ }, rfl⟩
  intro τ hτ
  constructor
  · intro hs
    obtain ⟨a, ha, h_step_hyp_2296⟩ := Set.mem_iUnion₂.mp (matrix_linear_mem_lem_2216 ⟨hs, hτ⟩)
    exact ⟨a, ha, h_step_hyp_2296⟩
  · rintro ⟨a, ha, h_step_hyp_2296⟩
    exact (h_le_hyp_13138 ha).1 h_step_hyp_2296

end MatrixLinearNs52

theorem core_arithmetic_eq_lem_22418 : IsCoreArithmeticEqPred172 := by
  intro _ hS hC Φ
  have := MatrixLinearNs52.schemes_curves_eq_lem_864 Φ
  have hP : ∀ y : Φ.X, ∃ P : Φ.ConvexMeasureNs1584, y ∈ P.U := by
    intro y
    obtain ⟨χ, hy⟩ := Φ.convex_measure_exists_lem_112 y
    obtain ⟨P, hP⟩ := MatrixLinearNs52.schemes_curves_eq_lem_2294 hS hC Φ χ
    exact ⟨P, hP ▸ hy⟩
  choose P hP using hP
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun y => ((P y).U : Set Φ.X))
    (fun y => (P y).U.isOpen) (fun y _ => Set.mem_iUnion.mpr ⟨y, hP y⟩)
  refine ⟨t.card, fun j => P (t.equivFin.symm j), eq_top_iff.mpr fun z _ => ?_⟩
  obtain ⟨i, hi, hz⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ z))
  rw [TopologicalSpace.Opens.mem_iSup]
  exact ⟨t.equivFin ⟨i, hi⟩, by simpa using hz⟩

end Arithmetic2.SmoothCurve.AbelianHeightsStateNs
