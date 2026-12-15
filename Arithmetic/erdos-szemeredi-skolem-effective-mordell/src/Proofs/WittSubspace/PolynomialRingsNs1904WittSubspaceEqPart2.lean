module
public import Proofs.WittSubspace.PolynomialRingsNs1904WittSubspace504
public import Proofs.WittSubspace.AbelianHeightsWittSubspaceNs132

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.PolynomialRingsNs1904
open MvPolynomial Arithmetic2.V.EffectiveForm Fintype

variable {g M s : ℕ} (T : PolynomialRingsNs1592 g M) (f : Fin s → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ)
  (Δ : T.cone.A → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ)
  (hf : ∀ j, ∃ d, (f j).IsWeightedHomogeneous T.cone.mvpolyPolyIdealDef d)
  (hq : ∀ y, ∃ q : Polynomial (MvPolynomial T.cone.θ ℤ), q.Monic ∧
    q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ Ideal.span (Set.range f))
  (h_mem_hyp_2504 : ∀ α i, T.cone.eqn α i ∈ Set.range f)
  (hΔ : ∀ α, ∃ n : ℕ, n ≠ 0 ∧ T.cone.Δ α = n • Δ α)
  (h_step_hyp_22058 : ∀ α, (Matrix.of fun i j : T.cone.bound α =>
    pderiv (j : T.cone.θ ⊕ T.cone.η) (T.cone.eqn α i)).det ∣ Δ α)
  (h_mem_hyp_2074 : ∀ α j, Δ α * f j ∈ Ideal.span (Set.range (T.cone.eqn α)))

theorem witt_subspace_eq_of_ideal_lem_10
    (h_exists_hyp_278 : ∀ F ∈ T.cone.I, ∃ a : ℕ, s.factorial ^ a • F ∈ Ideal.span (Set.range f))
    (hn : ∀ α, ∃ n a : ℕ, n ∣ s.factorial ^ a ∧ T.cone.Δ α = n • Δ α) {e b p₀ : ℕ} (hs : s ≤ p₀)
    (h : T.cone.IsWeightedHomogPrimeTotDegExistsPred2 g e b fun _ => p₀) :
    (wittSubspaceDef_504 T f Δ hf hq h_mem_hyp_2504 hΔ h_step_hyp_22058 h_mem_hyp_2074).IsWeightedHomogPrimeTotDegExistsPred2 g e b fun _ => p₀ := by
  intro d p _ hp x hx
  have hps : ¬ p ∣ s.factorial := fun hdvd =>
    absurd ((Nat.Prime.dvd_factorial (Fact.out : p.Prime)).mp hdvd) (not_le.mpr (hs.trans_lt hp))
  have h_step_hyp_18460 : ∀ (S : Type) [CommRing S] [Algebra (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) S]
      (y : PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.ArtinGaloisNs1088 p (T.cone.θ ⊕ T.cone.η) S),
      (wittSubspaceDef_504 T f Δ hf hq h_mem_hyp_2504 hΔ h_step_hyp_22058 h_mem_hyp_2074).IsWittSubspacePropPred52 y → T.cone.IsWittSubspacePropPred52 y := by
    intro S _ _ y ⟨hy, α, hα⟩
    refine ⟨fun F hF => ?_, α, ?_⟩
    · obtain ⟨a, ha⟩ := h_exists_hyp_278 F hF
      refine ExplicitInequalities.witt_subspace_eq_zero_of_mvpoly_poly_lem_32 (N := s.factorial) (n := a) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) hps hy ?_
      show (s.factorial : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) ^ a * F ∈ Ideal.span (Set.range f)
      rwa [← Nat.cast_pow, ← nsmul_eq_mul]
    · obtain ⟨n, a, hna, he⟩ := hn α
      have hpn : ¬ p ∣ n := fun hdvd =>
        hps ((Nat.Prime.prime (Fact.out : p.Prime)).dvd_of_dvd_pow (hdvd.trans hna))
      have hu := (ExplicitInequalities.witt_prop_of_prime_lem_8 (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) S hpn).map
        (WittVector.constantCoeff (p := p) (R := S))
      rw [he, nsmul_eq_mul, map_mul, map_natCast, ← WittVector.constantCoeff_apply, map_mul]
      rw [← WittVector.constantCoeff_apply] at hα
      exact hu.mul hα
  obtain ⟨P, IsPolyCoeffNatDegLePred6, coeff_ne_zero_of_val_lem, h_step_hyp_28838⟩ := h d p hp x fun j => h_step_hyp_18460 _ _ (hx j)
  exact ⟨P, IsPolyCoeffNatDegLePred6, coeff_ne_zero_of_val_lem, fun S _ _ y hy => h_step_hyp_28838 S y (h_step_hyp_18460 S y hy)⟩

theorem submoduleSubmoduleDef : IsWittSubspaceExistsPred2 := by
  intro g M s T e b p₀ hT hs h
  obtain ⟨f, hf, h_exists_hyp_278, hqb, hch⟩ := hT.artin_galois_iff_of_mvpoly_poly_lem_72
  have h_eq_hyp_3726 := fun α => (hch α).2
  choose n Δ hna h_step_hyp_5512 h_step_hyp_30862 h_step_hyp_22058 h_mem_hyp_2074 using h_eq_hyp_3726
  have hq : ∀ y, ∃ q : Polynomial (MvPolynomial T.cone.θ ℤ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ Ideal.span (Set.range f) :=
    fun y => (hqb y).imp fun _ h => ⟨h.1, h.2.2⟩
  have hΔ : ∀ α, ∃ n : ℕ, n ≠ 0 ∧ T.cone.Δ α = n • Δ α :=
    fun α => ⟨n α, (hna α).elim fun a ha => ne_zero_of_dvd_ne_zero
      (pow_ne_zero a (Nat.factorial_ne_zero s)) ha, h_step_hyp_5512 α⟩
  exact ⟨wittSubspaceDef_504 T f Δ (fun j => (hf j).2.2) hq (fun α => (hch α).1) hΔ h_step_hyp_22058 h_mem_hyp_2074,
    witt_subspace_prop_lem_492 T f Δ _ hq _ hΔ h_step_hyp_22058 h_mem_hyp_2074 fun j => (hf j).1,
    witt_subspace_prop_of_mvpoly_poly_lem_28 T f Δ _ hq _ hΔ h_step_hyp_22058 h_mem_hyp_2074 hT (fun j => (hf j).2.1) h_step_hyp_30862 hqb,
    witt_subspace_eq_of_ideal_lem_10 T f Δ _ hq _ hΔ h_step_hyp_22058 h_mem_hyp_2074 h_exists_hyp_278
      (fun α => (hna α).elim fun a ha => ⟨n α, a, ha, h_step_hyp_5512 α⟩) hs h⟩

end Arithmetic2.AbelianHeights.PolynomialRingsNs1904
