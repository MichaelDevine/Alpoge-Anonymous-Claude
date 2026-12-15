import Proofs.CoreArithmetic.SmoothCurveMvpolyPolyDeg

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

section abs_exists_lem_302
open AlgebraicGeometry

theorem val_eq_lem_390 {K : Type} [Field K] (W : ValuationSubring K) {s : K}
    (hs : s ≠ 0) (h1 : s ∈ W) (h2 : s⁻¹ ∈ W) : W.valuation s = 1 := by
  have hu : IsUnit (⟨s, h1⟩ : W) :=
    ⟨⟨⟨s, h1⟩, ⟨s⁻¹, h2⟩, Subtype.ext (mul_inv_cancel₀ hs),
      Subtype.ext (inv_mul_cancel₀ hs)⟩, rfl⟩
  exact (W.valuation_eq_one_iff _).1 hu

theorem schemes_curves_mem_of_scheme_lem_4 {R K : Type} [CommRing R] [Field K] [Algebra R K]
    {X : Scheme.{0}} [IsIntegral X] (e : X.functionField ≃+* K) {U : X.Opens} {B : Subalgebra R K}
    (hB : (B : Set K) = e '' submoduleDef_2 U) : genericPoint X ∈ U := by
  have h1 : (1 : K) ∈ (B : Set K) := B.one_mem
  rw [hB] at h1
  obtain ⟨f, ⟨h, _, _⟩, _⟩ := h1
  exact h

theorem schemes_curves_subset_of_scheme_lem {R K : Type} [CommRing R] [Field K] [Algebra R K]
    {X : Scheme.{0}} [IsIntegral X] (e : X.functionField ≃+* K) {U : X.Opens} {B : Subalgebra R K}
    (hB : (B : Set K) = e '' submoduleDef_2 U) (W : ValuationSubring K) (h_mem_hyp_3230 : (B : Set K) ⊆ W) :
    submoduleDef_2 U ⊆ (W.comap e.toRingHom : Set X.functionField) := by
  intro f hf
  rw [SetLike.mem_coe, ValuationSubring.mem_comap]
  exact h_mem_hyp_3230 (hB ▸ ⟨f, hf, rfl⟩)

end abs_exists_lem_302

theorem abs_exists_lem_302 : SchemesCurvesNs148 := by
  intro hC hS hE R K _ _ _ X _ t _ _ e he
  refine ⟨{c | ∃ U : X.Opens, AlgebraicGeometry.IsAffineOpen U ∧
    (c.1 : Set K) = e '' submoduleDef_2 U ∧ IsChart c.1 c.2}, ⟨?_, ?_, ?_⟩⟩
  · rintro c ⟨U, -, -, h⟩
    exact h
  · intro W hW
    have hO : ∀ a, constants_2 t a ∈ W.comap e.toRingHom := fun a => by
      rw [ValuationSubring.mem_comap]
      show e (constants_2 t a) ∈ W
      rw [he]
      exact hW a
    obtain ⟨x, hx, -⟩ := hC R X t _ hO
    obtain ⟨U, B, z, hxU, hU, hB, hc⟩ := hE R K X t e he x
    refine ⟨(B, z), ⟨U, hU, hB, hc⟩, ?_⟩
    intro b hb
    have hb' : b ∈ e '' submoduleDef_2 U := hB ▸ hb
    obtain ⟨f, hf, rfl⟩ := hb'
    have hgen := schemes_curves_mem_of_scheme_lem_4 e hB
    have hfx : f ∈ localRing x := ((hS R X t U hgen).2.1 f).1 hf x hxU
    exact ValuationSubring.mem_comap.1 (hx.1 hfx)
  · rintro W c ⟨U, hU, hB, -⟩ c' ⟨U', hU', hB', -⟩ h_step_hyp_42952 h_mem_hyp_952 b hb
    have g := schemes_curves_mem_of_scheme_lem_4 e hB
    have g' := schemes_curves_mem_of_scheme_lem_4 e hB'
    have hsU := schemes_curves_subset_of_scheme_lem e hB W h_step_hyp_42952
    have h_eq_hyp_8542 := schemes_curves_subset_of_scheme_lem e hB' W h_mem_hyp_952
    have hO : ∀ a, constants_2 t a ∈ W.comap e.toRingHom := fun a =>
      hsU ((hS R X t U g).1 a)
    obtain ⟨x, hxU, hx⟩ := ((hS R X t U g).2.2 hU).2 _ hsU
    obtain ⟨x', h_eq_hyp_1782, hx'⟩ := ((hS R X t U' g').2.2 hU').2 _ h_eq_hyp_8542
    have hxx : x' = x := (hC R X t _ hO).unique hx' hx
    subst hxx
    have hb' : b ∈ e '' submoduleDef_2 U' := hB' ▸ hb
    obtain ⟨f, hf, rfl⟩ := hb'
    have hfx : f ∈ localRing x' := ((hS R X t U' g').2.1 f).1 hf x' h_eq_hyp_1782
    obtain ⟨s, hs, hs0, hsi, polynomial_rings_eq_of_mvpoly_poly_lem_1140⟩ := ((hS R X t U g).2.2 hU).1 x' hxU f hfx
    have core_arithmetic_eq_lem_4516 : e s ∈ (c.1 : Set K) := hB ▸ ⟨s, hs, rfl⟩
    have h_step_hyp_6298 : e (s * f) ∈ (c.1 : Set K) := hB ▸ ⟨s * f, polynomial_rings_eq_of_mvpoly_poly_lem_1140, rfl⟩
    refine ⟨e s, core_arithmetic_eq_lem_4516, ?_, by rw [← map_mul]; exact h_step_hyp_6298⟩
    refine val_eq_lem_390 W (by simpa using hs0) (h_step_hyp_42952 core_arithmetic_eq_lem_4516) ?_
    rw [← map_inv₀]
    exact ValuationSubring.mem_comap.1 (hx'.1 hsi)

end Arithmetic2.SmoothCurve
