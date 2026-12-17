module
public import Proofs.Galois.GaloisIntermediateFieldNumberField7

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open IntermediateField Polynomial Module

private lemma of_intermediate_field_number_field_lem_2 {K : IntermediateField ℚ (AlgebraicClosure ℚ)}
    {w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)}
    {γ δ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ} (hδ : ∀ x : K, δ x = x)
    (hγ : AuxNs6036.AuxNs3302 w γ) :
    AuxNs6036.AuxNs3302 w ((δ.trans γ).trans δ.symm) := by
  obtain ⟨p, hp, e, he, h_step_34342⟩ := hγ
  refine ⟨p, hp, e.comp (δ : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ), fun z => ?_,
    fun z hz => ?_⟩
  · simpa [hδ] using he z
  · have h := h_step_34342 (δ z) hz
    simpa using h

private lemma aux_sym_6102 {K : IntermediateField ℚ (AlgebraicClosure ℚ)}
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

private lemma mem_of_intermediate_field_alg_hom_lem {K : IntermediateField ℚ (AlgebraicClosure ℚ)}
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

private lemma aux_le_lem_9448 {a m : ℕ} (ha : 1 ≤ a) (hm : 1 ≤ m) :
    a * m.factorial ≤ (a * m).factorial := by
  induction a, ha using Nat.le_induction with
  | base => simp
  | succ a ha ih =>
    have h1 : m.factorial ≤ (a * m).factorial := Nat.factorial_le (Nat.le_mul_of_pos_left m ha)
    have h2 : (a * m + 1).factorial ≤ ((a + 1) * m).factorial := Nat.factorial_le (by nlinarith)
    have h3 : 2 ≤ a * m + 1 := by nlinarith
    rw [Nat.factorial_succ] at h2
    nlinarith

public theorem aux_lem_6110 : intermediateFieldFinrankDef_3 := by
  intro K L _ hKL
  classical
  set aux_sym_7836 : IntermediateField K (AlgebraicClosure ℚ) := extendScalars hKL
  have : FiniteDimensional ℚ aux_sym_7836 := inferInstanceAs (FiniteDimensional ℚ L)
  have : FiniteDimensional K aux_sym_7836 := FiniteDimensional.right ℚ K aux_sym_7836
  have : FiniteDimensional ℚ K := FiniteDimensional.left ℚ K aux_sym_7836
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K aux_sym_7836
  set a : AlgebraicClosure ℚ := (α : AlgebraicClosure ℚ)
  have h_step_4123 : a ∈ L := α.2
  have hai : IsIntegral K a := (IsIntegral.of_finite K α).map (IsScalarTower.toAlgHom K aux_sym_7836 _)
  set f := minpoly K a
  have hfα : minpoly K α = f := IntermediateField.minpoly_eq α
  have aux_sym_706 : f ≠ 0 := minpoly.ne_zero hai
  have hsep : f.Separable := (minpoly.irreducible hai).separable
  have hsplit : (f.map (algebraMap K (AlgebraicClosure ℚ))).Splits := IsAlgClosed.splits _
  set E := adjoin K (f.rootSet (AlgebraicClosure ℚ))
  have h_step_52434 : a ∈ f.rootSet (AlgebraicClosure ℚ) := mem_rootSet.2 ⟨aux_sym_706, minpoly.aeval K a⟩
  have h_step_21773 : aux_sym_7836 = K⟮a⟯ := by
    have h := congrArg (IntermediateField.map aux_sym_7836.val) hα
    rwa [adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map, fieldRange_val, eq_comm] at h
  have hm : finrank K aux_sym_7836 = f.natDegree := by
    rw [← finrank_top', ← hα, adjoin.finrank (IsIntegral.of_finite K α), hfα]
  have : FiniteDimensional K E :=
    finiteDimensional_adjoin fun x hx => (isAlgebraic_of_mem_rootSet hx).isIntegral
  have : FiniteDimensional ℚ E := FiniteDimensional.trans ℚ K E
  have h_step_41980 : finrank K E ≤ f.natDegree.factorial := by
    have : Fact (f.map (algebraMap K (AlgebraicClosure ℚ))).Splits := ⟨hsplit⟩
    have : f.IsSplittingField K E := adjoin_rootSet_isSplittingField hsplit
    rw [(IsSplittingField.algEquiv E f).toLinearEquiv.finrank_eq, ← Gal.card_of_separable hsep,
      ← card_rootSet_eq_natDegree hsep hsplit, ← Nat.card_eq_fintype_card, ← Nat.card_perm]
    exact Nat.card_le_card_of_injective _ (Gal.galActionHom_injective f (AlgebraicClosure ℚ))
  refine ⟨E.restrictScalars ℚ, ?_, inferInstanceAs (FiniteDimensional ℚ E), ?_, ?_, ?_⟩
  · intro x hx
    have hx' : x ∈ aux_sym_7836 := hx
    rw [h_step_21773] at hx'
    exact adjoin_simple_le_iff.2 (subset_adjoin _ _ h_step_52434) hx'
  · have h1 : finrank ℚ (E.restrictScalars ℚ) = finrank ℚ K * finrank K E :=
      (Module.finrank_mul_finrank ℚ K E).symm
    have h2 : finrank ℚ L = finrank ℚ K * finrank K aux_sym_7836 := (Module.finrank_mul_finrank ℚ K aux_sym_7836).symm
    have hK : 1 ≤ finrank ℚ K := Module.finrank_pos
    have h_step_26048 : 1 ≤ finrank K aux_sym_7836 := Module.finrank_pos
    rw [h1, h2]
    calc finrank ℚ K * finrank K E ≤ finrank ℚ K * (finrank K aux_sym_7836).factorial := by
          rw [hm]; exact Nat.mul_le_mul_left _ h_step_41980
      _ ≤ _ := aux_le_lem_9448 hK h_step_26048
  · intro σ hσ x hx
    refine mem_of_intermediate_field_alg_hom_lem σ hσ (fun r hr => subset_adjoin _ _ ?_) x hx
    let h_step_15318 : AlgebraicClosure ℚ →ₐ[K] AlgebraicClosure ℚ :=
      { (σ : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ) with commutes' := fun x => hσ x }
    refine mem_rootSet.2 ⟨aux_sym_706, ?_⟩
    have h := Polynomial.aeval_algHom_apply h_step_15318 r f
    rw [(mem_rootSet.1 hr).2, map_zero] at h
    exact h
  · intro w hw γ h_step_1670 h_step_50173 x hx
    refine aux_sym_6102 γ h_step_1670 (fun r hr => ?_) x hx
    have hr' : minpoly K r = minpoly K a :=
      (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hai) (mem_rootSet.1 hr).2
        (minpoly.monic hai)).symm
    have : IsAlgClosure K (AlgebraicClosure ℚ) :=
      ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
    obtain ⟨δ, hδ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := K) (AlgebraicClosure ℚ)).1 hr'
    set h_step_6434 := δ.restrictScalars ℚ
    have h_step_44582 : ∀ x : K, h_step_6434 x = x := fun x => δ.commutes x
    have h_step_50036 : ∀ x : K, ((h_step_6434.trans γ).trans h_step_6434.symm) x = x := by
      intro x
      simp only [AlgEquiv.trans_apply, h_step_44582, h_step_1670]
      exact h_step_6434.symm_apply_eq.2 (h_step_44582 x).symm
    have hfix := hw _ h_step_50036 (of_intermediate_field_number_field_lem_2 h_step_44582 h_step_50173) a h_step_4123
    simp only [AlgEquiv.trans_apply] at hfix
    have h := (h_step_6434.symm_apply_eq.1 hfix).symm
    rw [← show h_step_6434 a = r from hδ]
    exact h.symm
end aux_sym_5167.aux_sym_6953
