module
public import Proofs.ArtinGalois.AbelianHeightsIdealNormIdealPart3

noncomputable section

namespace Arithmetic2.AbelianHeights

open IntermediateField Polynomial Module

private lemma artin_galois_prop_of_prime_spectrum_lem_2 {K : IntermediateField ℚ (AlgebraicClosure ℚ)}
    {w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)}
    {γ δ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ} (hδ : ∀ x : K, δ x = x)
    (hγ : AbelianVariety.IsInertiaAt w γ) :
    AbelianVariety.IsInertiaAt w ((δ.trans γ).trans δ.symm) := by
  obtain ⟨p, hp, e, he, h_step_hyp_38878⟩ := hγ
  refine ⟨p, hp, e.comp (δ : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ), fun z => ?_,
    fun z hz => ?_⟩
  · simpa [hδ] using he z
  · have h := h_step_hyp_38878 (δ z) hz
    simpa using h

private lemma artin_galois_mem_lem_750 {K : IntermediateField ℚ (AlgebraicClosure ℚ)}
    (γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hγ : ∀ x : K, γ x = x)
    {S : Set (AlgebraicClosure ℚ)} (hS : ∀ x ∈ S, γ x = x) :
    ∀ x ∈ adjoin K S, γ x = x := by
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap x => exact hγ x
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

private lemma artin_galois_mem_lem_54 {K : IntermediateField ℚ (AlgebraicClosure ℚ)}
    (γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hγ : ∀ x : K, γ x = x)
    {S : Set (AlgebraicClosure ℚ)} (hS : ∀ x ∈ S, γ x ∈ adjoin K S) :
    ∀ x ∈ adjoin K S, γ x ∈ adjoin K S := by
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap x =>
    rw [show (algebraMap K (AlgebraicClosure ℚ)) x = (x : AlgebraicClosure ℚ) from rfl, hγ x]
    exact IntermediateField.algebraMap_mem _ x
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | inv x _ hx => rw [map_inv₀]; exact inv_mem hx
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

private lemma artin_galois_le_lem_3300 {a m : ℕ} (ha : 1 ≤ a) (hm : 1 ≤ m) :
    a * m.factorial ≤ (a * m).factorial := by
  induction a, ha using Nat.le_induction with
  | base => simp
  | succ a ha ih =>
    have h1 : m.factorial ≤ (a * m).factorial := Nat.factorial_le (Nat.le_mul_of_pos_left m ha)
    have h2 : (a * m + 1).factorial ≤ ((a + 1) * m).factorial := Nat.factorial_le (by nlinarith)
    have h3 : 2 ≤ a * m + 1 := by nlinarith
    rw [Nat.factorial_succ] at h2
    nlinarith

public theorem artin_galois_eq_lem_1900 : IsPrimeSpectrumFinrankExistsPred6 := by
  intro K L _ hKL
  classical
  set PolynomialRingsNs1684 : IntermediateField K (AlgebraicClosure ℚ) := extendScalars hKL
  have : FiniteDimensional ℚ PolynomialRingsNs1684 := inferInstanceAs (FiniteDimensional ℚ L)
  have : FiniteDimensional K PolynomialRingsNs1684 := FiniteDimensional.right ℚ K PolynomialRingsNs1684
  have : FiniteDimensional ℚ K := FiniteDimensional.left ℚ K PolynomialRingsNs1684
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K PolynomialRingsNs1684
  set a : AlgebraicClosure ℚ := (α : AlgebraicClosure ℚ)
  have h_lt_hyp_154 : a ∈ L := α.2
  have hai : IsIntegral K a := (IsIntegral.of_finite K α).map (IsScalarTower.toAlgHom K PolynomialRingsNs1684 _)
  set f := minpoly K a
  have hfα : minpoly K α = f := IntermediateField.minpoly_eq α
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := minpoly.ne_zero hai
  have hsep : f.Separable := (minpoly.irreducible hai).separable
  have hsplit : (f.map (algebraMap K (AlgebraicClosure ℚ))).Splits := IsAlgClosed.splits _
  set E := adjoin K (f.rootSet (AlgebraicClosure ℚ))
  have h_mem_hyp_4078 : a ∈ f.rootSet (AlgebraicClosure ℚ) := mem_rootSet.2 ⟨core_arithmetic_eq_zero_lem_46, minpoly.aeval K a⟩
  have h_step_hyp_24594 : PolynomialRingsNs1684 = K⟮a⟯ := by
    have h := congrArg (IntermediateField.map PolynomialRingsNs1684.val) hα
    rwa [adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map, fieldRange_val, eq_comm] at h
  have hm : finrank K PolynomialRingsNs1684 = f.natDegree := by
    rw [← finrank_top', ← hα, adjoin.finrank (IsIntegral.of_finite K α), hfα]
  have : FiniteDimensional K E :=
    finiteDimensional_adjoin fun x hx => (isAlgebraic_of_mem_rootSet hx).isIntegral
  have : FiniteDimensional ℚ E := FiniteDimensional.trans ℚ K E
  have h_finrank_le_hyp_124 : finrank K E ≤ f.natDegree.factorial := by
    have : Fact (f.map (algebraMap K (AlgebraicClosure ℚ))).Splits := ⟨hsplit⟩
    have : f.IsSplittingField K E := adjoin_rootSet_isSplittingField hsplit
    rw [(IsSplittingField.algEquiv E f).toLinearEquiv.finrank_eq, ← Gal.card_of_separable hsep,
      ← card_rootSet_eq_natDegree hsep hsplit, ← Nat.card_eq_fintype_card, ← Nat.card_perm]
    exact Nat.card_le_card_of_injective _ (Gal.galActionHom_injective f (AlgebraicClosure ℚ))
  refine ⟨E.restrictScalars ℚ, ?_, inferInstanceAs (FiniteDimensional ℚ E), ?_, ?_, ?_⟩
  · intro x hx
    have hx' : x ∈ PolynomialRingsNs1684 := hx
    rw [h_step_hyp_24594] at hx'
    exact adjoin_simple_le_iff.2 (subset_adjoin _ _ h_mem_hyp_4078) hx'
  · have h1 : finrank ℚ (E.restrictScalars ℚ) = finrank ℚ K * finrank K E :=
      (Module.finrank_mul_finrank ℚ K E).symm
    have h2 : finrank ℚ L = finrank ℚ K * finrank K PolynomialRingsNs1684 := (Module.finrank_mul_finrank ℚ K PolynomialRingsNs1684).symm
    have hK : 1 ≤ finrank ℚ K := Module.finrank_pos
    have h_finrank_le_hyp_84 : 1 ≤ finrank K PolynomialRingsNs1684 := Module.finrank_pos
    rw [h1, h2]
    calc finrank ℚ K * finrank K E ≤ finrank ℚ K * (finrank K PolynomialRingsNs1684).factorial := by
          rw [hm]; exact Nat.mul_le_mul_left _ h_finrank_le_hyp_124
      _ ≤ _ := artin_galois_le_lem_3300 hK h_finrank_le_hyp_84
  · intro σ hσ x hx
    refine artin_galois_mem_lem_54 σ hσ (fun r hr => subset_adjoin _ _ ?_) x hx
    let h_step_hyp_17352 : AlgebraicClosure ℚ →ₐ[K] AlgebraicClosure ℚ :=
      { (σ : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ) with commutes' := fun x => hσ x }
    refine mem_rootSet.2 ⟨core_arithmetic_eq_zero_lem_46, ?_⟩
    have h := Polynomial.aeval_algHom_apply h_step_hyp_17352 r f
    rw [(mem_rootSet.1 hr).2, map_zero] at h
    exact h
  · intro w hw γ h_mem_hyp_154 h_step_hyp_56664 x hx
    refine artin_galois_mem_lem_750 γ h_mem_hyp_154 (fun r hr => ?_) x hx
    have hr' : minpoly K r = minpoly K a :=
      (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hai) (mem_rootSet.1 hr).2
        (minpoly.monic hai)).symm
    have : IsAlgClosure K (AlgebraicClosure ℚ) :=
      ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
    obtain ⟨δ, hδ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := K) (AlgebraicClosure ℚ)).1 hr'
    set h_eq_hyp_1122 := δ.restrictScalars ℚ
    have h_log_abs_hyp_18 : ∀ x : K, h_eq_hyp_1122 x = x := fun x => δ.commutes x
    have h_step_hyp_56534 : ∀ x : K, ((h_eq_hyp_1122.trans γ).trans h_eq_hyp_1122.symm) x = x := by
      intro x
      simp only [AlgEquiv.trans_apply, h_log_abs_hyp_18, h_mem_hyp_154]
      exact h_eq_hyp_1122.symm_apply_eq.2 (h_log_abs_hyp_18 x).symm
    have hfix := hw _ h_step_hyp_56534 (artin_galois_prop_of_prime_spectrum_lem_2 h_log_abs_hyp_18 h_step_hyp_56664) a h_lt_hyp_154
    simp only [AlgEquiv.trans_apply] at hfix
    have h := (h_eq_hyp_1122.symm_apply_eq.1 hfix).symm
    rw [← show h_eq_hyp_1122 a = r from hδ]
    exact h.symm
end Arithmetic2.AbelianHeights
