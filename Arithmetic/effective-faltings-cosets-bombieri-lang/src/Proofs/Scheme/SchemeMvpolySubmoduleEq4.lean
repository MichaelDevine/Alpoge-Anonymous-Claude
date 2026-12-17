import Proofs.Scheme.SchemeMvpolyIdeal5

namespace AuxNs4536

open CategoryTheory AlgebraicGeometry MvPolynomial AuxNs3019.AuxNs3294

namespace AuxNs4846

theorem eval_eq_of_ring_hom_lem_6 {S R ι : Type} [CommRing S] [CommRing R] (e : S →+* R) {n : ℕ}
    {p : MvPolynomial ι S} (h : p.IsHomogeneous n) (a : R) (x : ι → R) :
    eval₂ e (fun i => a * x i) p = a ^ n * eval₂ e x p := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    h.degree_eq_sum_deg_support hm]
  ring

variable {K : aux_decl_563} {A : AuxNs6036 K} {m : ℕ}

theorem mvpoly_finset_iff_lem_2 (c : A.AuxNs6103 m) (X : Set A.X.left) (hX : IsClosed X) (j : Fin m) :
    ∃ Q : Finset (MvPolynomial (Fin m) K), ∀ (P : A.AuxStruct13 (algebraMap K aux_sym_335))
      (h : ⊤ ≤ P.left ⁻¹ᵁ c.domain j), Set.range P.left ⊆ X ↔ ∀ q ∈ Q, aux_sym_6692 h (c.ringHomDef_45 j q) = 0 := by
  classical
  have hU := c.affine j
  let Z : Set (PrimeSpectrum Γ(A.X.left, c.domain j)) := hU.fromSpec ⁻¹' X
  have aux_sym_5944 : IsClosed Z := hX.preimage hU.fromSpec.continuous
  haveI : IsNoetherianRing Γ(A.X.left, c.domain j) :=
    isNoetherianRing_of_surjective _ _ (c.ringHomDef_45 j) (c.aux_surjective_lem_11 j)
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (PrimeSpectrum.vanishingIdeal Z)
  choose g hg using c.aux_surjective_lem_11 j
  refine ⟨s.image g, fun P h => ?_⟩
  obtain ⟨x₀⟩ : Nonempty (Spec (.of aux_sym_335)) := inferInstanceAs (Nonempty (PrimeSpectrum aux_sym_335))
  have hsub : Subsingleton (Spec (.of aux_sym_335)) := inferInstanceAs (Subsingleton (PrimeSpectrum aux_sym_335))
  have hrange : Set.range P.left ⊆ X ↔ P.left x₀ ∈ X :=
    ⟨fun H => H ⟨x₀, rfl⟩, fun H _ ⟨x, hx⟩ => hx ▸ Subsingleton.elim x₀ x ▸ H⟩
  have hx0 : x₀.asIdeal = ⊥ := (Ideal.eq_bot_or_top x₀.asIdeal).resolve_right x₀.2.ne_top
  have e1 : Z = PrimeSpectrum.zeroLocus (PrimeSpectrum.vanishingIdeal Z : Set _) := by
    rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, aux_sym_5944.closure_eq]
  have hx : P.left x₀ = hU.fromSpec (PrimeSpectrum.comap (aux_sym_6692 h) x₀) :=
    (congrArg (fun f => f x₀) (aux_eq_lem_9008 hU h)).symm
  rw [hrange, hx]
  change PrimeSpectrum.comap (aux_sym_6692 h) x₀ ∈ Z ↔ _
  rw [e1, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, ← hs, Submodule.span_le,
    Finset.forall_mem_image]
  constructor
  · intro H t ht
    have : aux_sym_6692 h t ∈ x₀.asIdeal := H ht
    rw [hx0, Ideal.mem_bot] at this
    rw [hg]
    exact this
  · intro H t ht
    change aux_sym_6692 h t ∈ x₀.asIdeal
    rw [hx0, Ideal.mem_bot]
    have := H ht
    rwa [hg] at this

end AuxNs4846

open AuxNs4846

theorem aux_lem_7287 : AuxNs4846 := by
  classical
  intro K A r c X hX
  choose Q hQ using mvpoly_finset_iff_lem_2 c X hX
  let hom : (Σ _ : Fin (r + 1), MvPolynomial (Fin (r + 1)) K) → MvPolynomial (Fin (r + 1)) K := fun a =>
    Classical.choose (mvpoly_aeval_eq_lem_117 a.2 a.1 a.2.totalDegree le_rfl)
  have hhom := fun a : (Σ _ : Fin (r + 1), MvPolynomial (Fin (r + 1)) K) =>
    Classical.choose_spec (mvpoly_aeval_eq_lem_117 a.2 a.1 a.2.totalDegree le_rfl)
  let S := (Finset.univ : Finset (Fin (r + 1))).sigma Q
  let e := S.equivFin
  refine ⟨S.card, fun i => MvPolynomial.X (e.symm i).1.1 * hom (e.symm i).1,
    fun i => ⟨_, (isHomogeneous_X K _).mul (hhom _).1⟩, ?_⟩
  rintro P y ⟨j₀, h₀, h_step_22970, hy⟩
  have h_step_1123 : ∀ j, ⊤ ≤ P.left ⁻¹ᵁ c.domain j ↔ y j ≠ 0 := fun j => by
    rw [c.iff_of_scheme_lem_5 h₀ j, hy j, isUnit_iff_ne_zero, mul_ne_zero_iff,
      and_iff_right h_step_22970.ne_zero]
  have eval : ∀ (a : Σ _ : Fin (r + 1), MvPolynomial (Fin (r + 1)) K) (h : ⊤ ≤ P.left ⁻¹ᵁ c.domain a.1),
      aeval y (MvPolynomial.X a.1 * hom a) = y a.1 * (y a.1 ^ a.2.totalDegree * aux_sym_6692 h (c.ringHomDef_45 a.1 a.2)) := by
    intro a h
    let w : Fin (r + 1) → aux_sym_335 := fun i => aux_sym_42 P.left _ (c.ratio a.1 i)
    have hyw : y = fun i => y a.1 * w i := funext fun i => by
      rw [hy i, hy a.1, c.ratio_mul aux_sym_335 P.left a.1 j₀ i h h₀, _root_.mul_assoc]
    have hw : w a.1 = 1 := c.eq_of_scheme_lem_266 h
    have e2 : aeval y (hom a) = aeval (fun i => y a.1 * w i) (hom a) :=
      congrArg (fun z => aeval z (hom a)) hyw
    rw [map_mul, aeval_X, e2, aeval_def, eval_eq_of_ring_hom_lem_6 _ (hhom a).1, ← aeval_def,
      (hhom a).2 aux_sym_335 w hw, ← aux_eq_lem_2738 h, c.eval_eq_of_mvpoly_lem_24 P h, aeval_def]
  constructor
  · intro H i
    rcases eq_or_ne (y (e.symm i).1.1) 0 with h0 | h0
    · simp [h0]
    · have h := (h_step_1123 _).2 h0
      have hq : (e.symm i).1.2 ∈ Q (e.symm i).1.1 := (Finset.mem_sigma.1 (e.symm i).2).2
      rw [eval _ h, ((hQ _ P h).1 H) _ hq]
      simp
  · intro H
    refine (hQ j₀ P h₀).2 fun q hq => ?_
    have hmem : (⟨j₀, q⟩ : Σ _ : Fin (r + 1), MvPolynomial (Fin (r + 1)) K) ∈ S :=
      Finset.mem_sigma.2 ⟨Finset.mem_univ _, hq⟩
    have := H (e ⟨_, hmem⟩)
    simp only [Equiv.symm_apply_apply] at this
    rw [eval ⟨j₀, q⟩ h₀] at this
    exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h_step_22970.ne_zero)).resolve_left
      (pow_ne_zero _ h_step_22970.ne_zero)

end AuxNs4536
