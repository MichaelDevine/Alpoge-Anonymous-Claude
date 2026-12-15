module

public import Proofs.ArtinGalois.CorollariesProfiniteFinPlace18
public import Proofs.ArtinGalois.CorollariesEqPrimeSpectrum

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Module Polynomial

variable {F : Type} [Field F]

private theorem ArtinGaloisNs222.witt_subspace_eq_lem_48 {K : IntermediateField F (AlgebraicClosure F)}
    {v : AbsoluteValue (AlgebraicClosure F) ℝ} (core_arithmetic_eq_lem_15176 : IsNonarchimedean v)
    {σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F} (hσ : ArtinGaloisNs222 K v σ)
    {x : AlgebraicClosure F} (hx : v x ≤ 1) : v (σ x) ≤ 1 := by
  have h : σ x = (σ x - x) + x := by ring
  rw [h]
  exact (core_arithmetic_eq_lem_15176 _ _).trans (max_le (hσ.2 x hx).le hx)

private theorem ArtinGaloisNs222.mul {K : IntermediateField F (AlgebraicClosure F)}
    {v : AbsoluteValue (AlgebraicClosure F) ℝ} (core_arithmetic_eq_lem_15176 : IsNonarchimedean v)
    {σ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F} (hσ : ArtinGaloisNs222 K v σ)
    (hτ : ArtinGaloisNs222 K v τ) : ArtinGaloisNs222 K v (σ * τ) := by
  refine ⟨K.fixingSubgroup.mul_mem hσ.1 hτ.1, fun x hx => ?_⟩
  have h : (σ * τ) x - x = (σ (τ x) - τ x) + (τ x - x) := by
    rw [AlgEquiv.mul_apply]; ring
  rw [h]
  exact lt_of_le_of_lt (core_arithmetic_eq_lem_15176 _ _) (max_lt (hσ.2 _ (hτ.witt_subspace_eq_lem_48 core_arithmetic_eq_lem_15176 hx)) (hτ.2 x hx))

private theorem abs_exists_lem_464 (K : IntermediateField F (AlgebraicClosure F))
    (v : AbsoluteValue (AlgebraicClosure F) ℝ) (x : AlgebraicClosure F) :
    {y | ∃ σ, ArtinGaloisNs222 K v σ ∧ σ x = y}.Finite := by
  refine ((minpoly F x).rootSet (AlgebraicClosure F)).toFinite.subset ?_
  rintro _ ⟨σ, -, rfl⟩
  rw [mem_rootSet]
  refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral x), ?_⟩
  rw [aeval_algHom_apply, minpoly.aeval, map_zero]

private theorem prod_mem_lem_182 {K : IntermediateField F (AlgebraicClosure F)}
    {v : AbsoluteValue (AlgebraicClosure F) ℝ} (core_arithmetic_eq_lem_15176 : IsNonarchimedean v)
    (x : AlgebraicClosure F) (s : Finset (AlgebraicClosure F))
    (hs : ∀ y, y ∈ s ↔ ∃ σ, ArtinGaloisNs222 K v σ ∧ σ x = y)
    {σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F} (hσ : ArtinGaloisNs222 K v σ) :
    σ (∏ y ∈ s, y) = ∏ y ∈ s, y := by
  classical
  have hsub : s.image σ ⊆ s := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨τ, hτ, rfl⟩ := (hs y).1 hy
    exact (hs _).2 ⟨σ * τ, hσ.mul core_arithmetic_eq_lem_15176 hτ, rfl⟩
  have himage : s.image σ = s :=
    Finset.eq_of_subset_of_card_le hsub (Finset.card_image_of_injective s σ.injective).ge
  rw [map_prod]
  conv_rhs => rw [← himage]
  rw [Finset.prod_image fun a _ b _ h => σ.injective h]

private theorem finrank_iff_of_prime_spectrum_lem [NumberField F]
    (K : IntermediateField F (AlgebraicClosure F)) (w : HeightOneSpectrum (𝓞 F))
    (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) (hK : FiniteDimensional F K)
    (core_arithmetic_eq_lem_15176 : IsPrimeSpectrumPropPred8 w v D) (x : AlgebraicClosure F) :
    ∃ (s : Finset (AlgebraicClosure F)) (c : F) (e : ℕ),
      (∀ y, y ∈ s ↔ ∃ σ, ArtinGaloisNs222 K v σ ∧ σ x = y) ∧ 1 ≤ e ∧ e ≤ finrank F K ∧
        v (∏ y ∈ s, y) ^ e = v (algebraMap F _ c) := by
  classical
  have hna : IsNonarchimedean v := core_arithmetic_eq_lem_15176.1
  set s := (abs_exists_lem_464 K v x).toFinset with h_step_hyp_21154
  have hs : ∀ y, y ∈ s ↔ ∃ σ, ArtinGaloisNs222 K v σ ∧ σ x = y := fun y => by
    rw [h_step_hyp_21154, Set.Finite.mem_toFinset]; rfl
  set M : IntermediateField F (AlgebraicClosure F) := K ⊔ IntermediateField.adjoin F {x}
  have h_step_hyp_19872 : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have : FiniteDimensional F (IntermediateField.adjoin F {x}) :=
    IntermediateField.adjoin.finiteDimensional h_step_hyp_19872
  have : FiniteDimensional F M := IntermediateField.finiteDimensional_sup _ _
  set N : IntermediateField F (AlgebraicClosure F) :=
    IntermediateField.normalClosure F M (AlgebraicClosure F)
  have h_step_hyp_11682 : FiniteDimensional F N := normalClosure.is_finiteDimensional F M _
  have h_step_hyp_37556 : Normal F N := normalClosure.normal F M _
  have hMN : M ≤ N := IntermediateField.le_normalClosure M
  have hKN : K ≤ N := le_sup_left.trans hMN
  have h_step_hyp_16150 : x ∈ N := hMN (le_sup_right (a := K) (IntermediateField.mem_adjoin_simple_self F x))
  have h_step_hyp_23066 : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, ∀ z ∈ N, σ z ∈ N := by
    intro σ z hz
    exact (IntermediateField.normal_iff_forall_map_le.1 h_step_hyp_37556 (σ : _ →ₐ[F] _))
      ((IntermediateField.mem_map N).2 ⟨z, hz, rfl⟩)
  have h_le_hyp_5110 : (∏ y ∈ s, y) ∈ N := by
    refine N.prod_mem fun y hy => ?_
    obtain ⟨σ, -, rfl⟩ := (hs y).1 hy
    exact h_step_hyp_23066 σ x h_step_hyp_16150
  obtain ⟨k, h_le_hyp_14978, hk⟩ :=
      artin_galois_prop_of_prime_spectrum_lem_14 K N w v D h_step_hyp_11682 h_step_hyp_37556 hKN core_arithmetic_eq_lem_15176 _ h_le_hyp_5110 fun τ h_mem_hyp_3770 hτ => by
    obtain ⟨σ, hσ, hστ⟩ := artin_galois_exists_of_prime_spectrum_lem_2 K N w v D h_step_hyp_37556 hKN core_arithmetic_eq_lem_15176 τ h_mem_hyp_3770 hτ
    rw [← hστ _ h_le_hyp_5110]
    exact prod_mem_lem_182 hna x s hs hσ
  obtain ⟨s', c, hs', hc⟩ := core_arithmetic_eq_lem_15176.2.2.2.2 k
  have h_step_hyp_30842 : ∀ y ∈ s', v y = v k := fun y hy => by
    obtain ⟨σ, hσ, rfl⟩ := (hs' y).1 hy
    exact core_arithmetic_eq_lem_15176.2.2.2.1 σ hσ k
  have mvpoly_poly_tot_deg_le_lem_206 : v (∏ y ∈ s', y) = v k ^ s'.card := by
    rw [map_prod, Finset.prod_congr rfl h_step_hyp_30842, Finset.prod_const]
  have h_mem_hyp_1552 : k ∈ s' := (hs' k).2 ⟨1, core_arithmetic_eq_lem_15176.2.1, rfl⟩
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
      _ = (minpoly F (⟨k, h_le_hyp_14978⟩ : K)).natDegree := by rw [IntermediateField.minpoly_eq]
      _ ≤ finrank F K := minpoly.natDegree_le _
  refine ⟨s, c, s'.card, hs, Finset.card_pos.2 ⟨k, h_mem_hyp_1552⟩, hcard, ?_⟩
  rw [hk, ← mvpoly_poly_tot_deg_le_lem_206, hc]

theorem artin_galois_eq_lem_6280 : PrimeSpectrumStruct20 := by
  intro F _ _ K w v D hK core_arithmetic_eq_lem_15176 x
  exact finrank_iff_of_prime_spectrum_lem K w v D hK core_arithmetic_eq_lem_15176 x

end Corollaries
