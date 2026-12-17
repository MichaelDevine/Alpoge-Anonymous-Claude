module

public import Proofs.Galois.GaloisIntermediateFieldNumberField37
public import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq16

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Module Polynomial

variable {F : Type} [Field F]

private theorem AuxNs743.aux_decl_440 {K : IntermediateField F (AlgebraicClosure F)}
    {v : AbsoluteValue (AlgebraicClosure F) ℝ} (aux_sym_6589 : IsNonarchimedean v)
    {σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F} (hσ : AuxNs743 K v σ)
    {x : AlgebraicClosure F} (hx : v x ≤ 1) : v (σ x) ≤ 1 := by
  have h : σ x = (σ x - x) + x := by ring
  rw [h]
  exact (aux_sym_6589 _ _).trans (max_le (hσ.2 x hx).le hx)

private theorem AuxNs743.mul {K : IntermediateField F (AlgebraicClosure F)}
    {v : AbsoluteValue (AlgebraicClosure F) ℝ} (aux_sym_6589 : IsNonarchimedean v)
    {σ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F} (hσ : AuxNs743 K v σ)
    (hτ : AuxNs743 K v τ) : AuxNs743 K v (σ * τ) := by
  refine ⟨K.fixingSubgroup.mul_mem hσ.1 hτ.1, fun x hx => ?_⟩
  have h : (σ * τ) x - x = (σ (τ x) - τ x) + (τ x - x) := by
    rw [AlgEquiv.mul_apply]; ring
  rw [h]
  exact lt_of_le_of_lt (aux_sym_6589 _ _) (max_lt (hσ.2 _ (hτ.aux_decl_440 aux_sym_6589 hx)) (hτ.2 x hx))

private theorem eq_of_intermediate_field_lem_35 (K : IntermediateField F (AlgebraicClosure F))
    (v : AbsoluteValue (AlgebraicClosure F) ℝ) (x : AlgebraicClosure F) :
    {y | ∃ σ, AuxNs743 K v σ ∧ σ x = y}.Finite := by
  refine ((minpoly F x).rootSet (AlgebraicClosure F)).toFinite.subset ?_
  rintro _ ⟨σ, -, rfl⟩
  rw [mem_rootSet]
  refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral x), ?_⟩
  rw [aeval_algHom_apply, minpoly.aeval, map_zero]

private theorem prod_eq_of_intermediate_field_alg_hom_lem {K : IntermediateField F (AlgebraicClosure F)}
    {v : AbsoluteValue (AlgebraicClosure F) ℝ} (aux_sym_6589 : IsNonarchimedean v)
    (x : AlgebraicClosure F) (s : Finset (AlgebraicClosure F))
    (hs : ∀ y, y ∈ s ↔ ∃ σ, AuxNs743 K v σ ∧ σ x = y)
    {σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F} (hσ : AuxNs743 K v σ) :
    σ (∏ y ∈ s, y) = ∏ y ∈ s, y := by
  classical
  have hsub : s.image σ ⊆ s := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨τ, hτ, rfl⟩ := (hs y).1 hy
    exact (hs _).2 ⟨σ * τ, hσ.mul aux_sym_6589 hτ, rfl⟩
  have himage : s.image σ = s :=
    Finset.eq_of_subset_of_card_le hsub (Finset.card_image_of_injective s σ.injective).ge
  rw [map_prod]
  conv_rhs => rw [← himage]
  rw [Finset.prod_image fun a _ b _ h => σ.injective h]

private theorem finrank_alg_hom_iff_of_intermediate_field_lem [NumberField F]
    (K : IntermediateField F (AlgebraicClosure F)) (w : HeightOneSpectrum (𝓞 F))
    (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) (hK : FiniteDimensional F K)
    (aux_sym_6589 : numberFieldIdealAlgHomDef w v D) (x : AlgebraicClosure F) :
    ∃ (s : Finset (AlgebraicClosure F)) (c : F) (e : ℕ),
      (∀ y, y ∈ s ↔ ∃ σ, AuxNs743 K v σ ∧ σ x = y) ∧ 1 ≤ e ∧ e ≤ finrank F K ∧
        v (∏ y ∈ s, y) ^ e = v (algebraMap F _ c) := by
  classical
  have hna : IsNonarchimedean v := aux_sym_6589.1
  set s := (eq_of_intermediate_field_lem_35 K v x).toFinset with h_step_18713
  have hs : ∀ y, y ∈ s ↔ ∃ σ, AuxNs743 K v σ ∧ σ x = y := fun y => by
    rw [h_step_18713, Set.Finite.mem_toFinset]; rfl
  set M : IntermediateField F (AlgebraicClosure F) := K ⊔ IntermediateField.adjoin F {x}
  have h_step_17582 : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have : FiniteDimensional F (IntermediateField.adjoin F {x}) :=
    IntermediateField.adjoin.finiteDimensional h_step_17582
  have : FiniteDimensional F M := IntermediateField.finiteDimensional_sup _ _
  set N : IntermediateField F (AlgebraicClosure F) :=
    IntermediateField.normalClosure F M (AlgebraicClosure F)
  have h_step_10280 : FiniteDimensional F N := normalClosure.is_finiteDimensional F M _
  have h_step_33153 : Normal F N := normalClosure.normal F M _
  have hMN : M ≤ N := IntermediateField.le_normalClosure M
  have hKN : K ≤ N := le_sup_left.trans hMN
  have h_step_14239 : x ∈ N := hMN (le_sup_right (a := K) (IntermediateField.mem_adjoin_simple_self F x))
  have h_step_20424 : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, ∀ z ∈ N, σ z ∈ N := by
    intro σ z hz
    exact (IntermediateField.normal_iff_forall_map_le.1 h_step_33153 (σ : _ →ₐ[F] _))
      ((IntermediateField.mem_map N).2 ⟨z, hz, rfl⟩)
  have h_step_18367 : (∏ y ∈ s, y) ∈ N := by
    refine N.prod_mem fun y hy => ?_
    obtain ⟨σ, -, rfl⟩ := (hs y).1 hy
    exact h_step_20424 σ x h_step_14239
  obtain ⟨k, h_step_54400, hk⟩ :=
      eq_of_galois_intermediate_field_lem_3 K N w v D h_step_10280 h_step_33153 hKN aux_sym_6589 _ h_step_18367 fun τ h_step_48269 hτ => by
    obtain ⟨σ, hσ, hστ⟩ := eq_of_galois_intermediate_field_lem_4 K N w v D h_step_33153 hKN aux_sym_6589 τ h_step_48269 hτ
    rw [← hστ _ h_step_18367]
    exact prod_eq_of_intermediate_field_alg_hom_lem hna x s hs hσ
  obtain ⟨s', c, hs', hc⟩ := aux_sym_6589.2.2.2.2 k
  have h_step_27226 : ∀ y ∈ s', v y = v k := fun y hy => by
    obtain ⟨σ, hσ, rfl⟩ := (hs' y).1 hy
    exact aux_sym_6589.2.2.2.1 σ hσ k
  have aux_sym_8200 : v (∏ y ∈ s', y) = v k ^ s'.card := by
    rw [map_prod, Finset.prod_congr rfl h_step_27226, Finset.prod_const]
  have h_step_19345 : k ∈ s' := (hs' k).2 ⟨1, aux_sym_6589.2.1, rfl⟩
  have hroots : s' ⊆ ((minpoly F k).aroots (AlgebraicClosure F)).toFinset := by
    intro y hy
    obtain ⟨σ, -, rfl⟩ := (hs' y).1 hy
    rw [Multiset.mem_toFinset, mem_aroots]
    refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral k), ?_⟩
    rw [aeval_algHom_apply, minpoly.aeval, map_zero]
  have hcard : s'.card ≤ finrank F K := by
    calc s'.card ≤ ((minpoly F k).aroots (AlgebraicClosure F)).toFinset.card :=
          Finset.card_le_card hroots
      _ ≤ Multiset.card ((minpoly F k).aroots (AlgebraicClosure F)) := Multiset.toFinset_card_le _
      _ ≤ ((minpoly F k).map (algebraMap F (AlgebraicClosure F))).natDegree := card_roots' _
      _ = (minpoly F k).natDegree := natDegree_map _
      _ = (minpoly F (⟨k, h_step_54400⟩ : K)).natDegree := by rw [IntermediateField.minpoly_eq]
      _ ≤ finrank F K := minpoly.natDegree_le _
  refine ⟨s, c, s'.card, hs, Finset.card_pos.2 ⟨k, h_step_19345⟩, hcard, ?_⟩
  rw [hk, ← aux_sym_8200, hc]

theorem aux_lem_20066 : intermediateFieldNumberFieldFinrankDef_31 := by
  intro F _ _ K w v D hK aux_sym_6589 x
  exact finrank_alg_hom_iff_of_intermediate_field_lem K w v D hK aux_sym_6589 x

end AuxNs3019
