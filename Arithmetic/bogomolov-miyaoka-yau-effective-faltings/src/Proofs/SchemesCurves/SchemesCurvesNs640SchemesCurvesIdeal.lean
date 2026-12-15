import Proofs.SchemesCurves.SchemesCurvesNs640SchemesCurvesPred10

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Arithmetic2.Hyperbolic.SchemesCurvesNs640

variable {k K : Type} [Field k] [Field K] [Algebra k K] {X X' : Scheme.{0}}

theorem schemes_curves_prop_of_ideal_lem_288 {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : SchemesCurvesNs936.SchemesCurvesNs742 π J)
    {A A' : Subalgebra k K} (h_le_hyp_2876 : A ≤ A') {ι : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion ι]
    {n : ℕ} {am : Fin n → A} (matrix_eq_zero_lem_168 : idealIdealDef_8 J ι = Ideal.span (Set.range am))
    (u : Fin n → K) (hu : ∀ m, u m ∈ A') (l : Fin n) (hua : ∀ m, u m * (am l : K) = am m)
    (hgen : ∀ y ∈ A', y ∈ Algebra.adjoin A (Set.range u)) (ha : am l ≠ 0)
    {ι' : Spec (CommRingCat.of A') ⟶ X'}
    (hι' : ι' ≫ π = Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_le_hyp_2876).toRingHom) ≫ ι)
    {W : X'.Opens} (h_analytic_hyp_30 : IsAffineOpen W) (hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤))
    (hC : IsSchemesCurvesPropPred10 π ι am l W hW) :
    ∃ ρ : Spec Γ(X', W) ⟶ Spec (CommRingCat.of A'), ρ ≫ ι' = h_analytic_hyp_30.fromSpec := by
  classical
  set θ : A →+* Γ(X', W) := (mvpolyPolyDef_1234 π ι W hW).hom with h_step_hyp_38700
  obtain ⟨hnz, log_height_le_lem_26⟩ := hC
  have hmem : ∀ m, u m * (am l : K) ∈ A := fun m => by rw [hua m]; exact (am m).2
  have hs : ∀ m, ∃ s : Γ(X', W), θ (am m) = θ (am l) * s := fun m => log_height_le_lem_26 m
  choose s hs using hs
  obtain ⟨ψ, hψ⟩ := artin_galois_eq_lem_7902 h_le_hyp_2876 u hu (am l) (by exact_mod_cast ha) hmem hgen θ
    hnz s (fun m => by
      have : (⟨u m * (am l : K), hmem m⟩ : A) = am m := Subtype.ext (hua m)
      rw [this, hs m, mul_comm])
  refine ⟨Spec.map (CommRingCat.ofHom ψ), ?_⟩
  have hg : SchemesCurvesNs936.SchemesCurvesNs714 (J.comap (h_analytic_hyp_30.fromSpec ≫ π)) := by
    rw [← schemes_curves_eq_lem_2844 π ι W h_analytic_hyp_30 hW]
    refine schemes_curves_prop_of_ideal_lem_218 J _ (θ (am l)) hnz ?_
    rw [show mvpolyPolyDef_1234 π ι W hW = CommRingCat.ofHom θ from rfl, schemes_curves_eq_of_ideal_lem_530, matrix_eq_zero_lem_168,
      Ideal.map_span, ← Set.range_comp]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨m, rfl⟩
      exact Ideal.mem_span_singleton.mpr (log_height_le_lem_26 m)
    · rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.subset_span ⟨l, rfl⟩
  refine schemes_curves_eq_of_ideal_scheme_lem_46 hπ hg ?_ rfl
  rw [Category.assoc, hι', ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hψ]
  exact schemes_curves_eq_lem_2844 π ι W h_analytic_hyp_30 hW

theorem schemes_curves_prop_of_ideal_lem_346 {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : SchemesCurvesNs936.SchemesCurvesNs742 π J)
    {A A' : Subalgebra k K} (h_le_hyp_2876 : A ≤ A') {ι : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion ι]
    {n : ℕ} {am : Fin n → A} (matrix_eq_zero_lem_168 : idealIdealDef_8 J ι = Ideal.span (Set.range am))
    (u : Fin n → K) (hu : ∀ m, u m ∈ A') (l : Fin n) (hua : ∀ m, u m * (am l : K) = am m)
    (hgen : ∀ y ∈ A', y ∈ Algebra.adjoin A (Set.range u)) (ha : am l ≠ 0)
    {ι' : Spec (CommRingCat.of A') ⟶ X'}
    (hι' : ι' ≫ π = Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_le_hyp_2876).toRingHom) ≫ ι)
    {W : X'.Opens} (h_analytic_hyp_30 : IsAffineOpen W) (hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤))
    (hC : IsSchemesCurvesPropPred10 π ι am l W hW) {x' : X'} (hx : x' ∈ W) : ∃ q, ι'.base q = x' := by
  obtain ⟨ρ, hρ⟩ := schemes_curves_prop_of_ideal_lem_288 hπ h_le_hyp_2876 matrix_eq_zero_lem_168 u hu l hua hgen ha hι' h_analytic_hyp_30 hW hC
  have hx' : x' ∈ Set.range h_analytic_hyp_30.fromSpec.base := by rw [h_analytic_hyp_30.range_fromSpec]; exact hx
  obtain ⟨y, rfl⟩ := hx'
  exact ⟨ρ.base y, by rw [← hρ]; rfl⟩

end Arithmetic2.Hyperbolic.SchemesCurvesNs640
