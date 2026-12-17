import Proofs.General.AuxDefs40

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

section aux_lem_17625
open AlgebraicGeometry

theorem aux_eq_lem_14250 {K : Type} [Field K] (W : ValuationSubring K) {s : K}
    (hs : s ≠ 0) (h1 : s ∈ W) (h2 : s⁻¹ ∈ W) : W.valuation s = 1 := by
  have hu : IsUnit (⟨s, h1⟩ : W) :=
    ⟨⟨⟨s, h1⟩, ⟨s⁻¹, h2⟩, Subtype.ext (mul_inv_cancel₀ hs),
      Subtype.ext (inv_mul_cancel₀ hs)⟩, rfl⟩
  exact (W.valuation_eq_one_iff _).1 hu

theorem mem_of_scheme_ring_hom_lem {R K : Type} [CommRing R] [Field K] [Algebra R K]
    {X : Scheme.{0}} [IsIntegral X] (e : X.functionField ≃+* K) {U : X.Opens} {B : Subalgebra R K}
    (hB : (B : Set K) = e '' aux_decl_58 U) : genericPoint X ∈ U := by
  have h1 : (1 : K) ∈ (B : Set K) := B.one_mem
  rw [hB] at h1
  obtain ⟨f, ⟨h, _, _⟩, _⟩ := h1
  exact h

theorem comap_subset_of_scheme_ring_hom_lem {R K : Type} [CommRing R] [Field K] [Algebra R K]
    {X : Scheme.{0}} [IsIntegral X] (e : X.functionField ≃+* K) {U : X.Opens} {B : Subalgebra R K}
    (hB : (B : Set K) = e '' aux_decl_58 U) (W : ValuationSubring K) (h_step_41714 : (B : Set K) ⊆ W) :
    aux_decl_58 U ⊆ (W.comap e.toRingHom : Set X.functionField) := by
  intro f hf
  rw [SetLike.mem_coe, ValuationSubring.mem_comap]
  exact h_step_41714 (hB ▸ ⟨f, hf, rfl⟩)

end aux_lem_17625

theorem aux_lem_17625 : AuxNs1179 := by
  intro hC hS hE R K _ _ _ X _ t _ _ e he
  refine ⟨{c | ∃ U : X.Opens, AlgebraicGeometry.IsAffineOpen U ∧
    (c.1 : Set K) = e '' aux_decl_58 U ∧ AuxStruct170 c.1 c.2}, ⟨?_, ?_, ?_⟩⟩
  · rintro c ⟨U, -, -, h⟩
    exact h
  · intro W hW
    have hO : ∀ a, aux_sym_391 t a ∈ W.comap e.toRingHom := fun a => by
      rw [ValuationSubring.mem_comap]
      show e (aux_sym_391 t a) ∈ W
      rw [he]
      exact hW a
    obtain ⟨x, hx, -⟩ := hC R X t _ hO
    obtain ⟨U, B, z, hxU, hU, hB, hc⟩ := hE R K X t e he x
    refine ⟨(B, z), ⟨U, hU, hB, hc⟩, ?_⟩
    intro b hb
    have hb' : b ∈ e '' aux_decl_58 U := hB ▸ hb
    obtain ⟨f, hf, rfl⟩ := hb'
    have hgen := mem_of_scheme_ring_hom_lem e hB
    have hfx : f ∈ aux_sym_5398 x := ((hS R X t U hgen).2.1 f).1 hf x hxU
    exact ValuationSubring.mem_comap.1 (hx.1 hfx)
  · rintro W c ⟨U, hU, hB, -⟩ c' ⟨U', hU', hB', -⟩ h_step_37944 h_step_11773 b hb
    have g := mem_of_scheme_ring_hom_lem e hB
    have g' := mem_of_scheme_ring_hom_lem e hB'
    have hsU := comap_subset_of_scheme_ring_hom_lem e hB W h_step_37944
    have h_step_48889 := comap_subset_of_scheme_ring_hom_lem e hB' W h_step_11773
    have hO : ∀ a, aux_sym_391 t a ∈ W.comap e.toRingHom := fun a =>
      hsU ((hS R X t U g).1 a)
    obtain ⟨x, hxU, hx⟩ := ((hS R X t U g).2.2 hU).2 _ hsU
    obtain ⟨x', h_step_10222, hx'⟩ := ((hS R X t U' g').2.2 hU').2 _ h_step_48889
    have hxx : x' = x := (hC R X t _ hO).unique hx' hx
    subst hxx
    have hb' : b ∈ e '' aux_decl_58 U' := hB' ▸ hb
    obtain ⟨f, hf, rfl⟩ := hb'
    have hfx : f ∈ aux_sym_5398 x' := ((hS R X t U' g').2.1 f).1 hf x' h_step_10222
    obtain ⟨s, hs, hs0, hsi, aux_sym_9274⟩ := ((hS R X t U g).2.2 hU).1 x' hxU f hfx
    have aux_sym_2136 : e s ∈ (c.1 : Set K) := hB ▸ ⟨s, hs, rfl⟩
    have h_step_5498 : e (s * f) ∈ (c.1 : Set K) := hB ▸ ⟨s * f, aux_sym_9274, rfl⟩
    refine ⟨e s, aux_sym_2136, ?_, by rw [← map_mul]; exact h_step_5498⟩
    refine aux_eq_lem_14250 W (by simpa using hs0) (h_step_37944 aux_sym_2136) ?_
    rw [← map_inv₀]
    exact ValuationSubring.mem_comap.1 (hx'.1 hsi)

end aux_sym_5167.AuxNs2369
