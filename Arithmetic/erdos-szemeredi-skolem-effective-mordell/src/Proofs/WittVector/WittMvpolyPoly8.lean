module
public import Proofs.MvPolynomial.MvpolyPolyMatrix17
public import Proofs.WittVector.WittMvpolyIdealDefs

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs5683
open MvPolynomial aux_sym_5167.V.aux_sym_7037 Fintype

variable {g M s : ℕ} (T : AuxNs4691 g M) (f : Fin s → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ)
  (Δ : T.cone.A → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ)
  (hf : ∀ j, ∃ d, (f j).IsWeightedHomogeneous T.cone.aux_sym_257 d)
  (hq : ∀ y, ∃ q : Polynomial (MvPolynomial T.cone.θ ℤ), q.Monic ∧
    q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ Ideal.span (Set.range f))
  (h_step_32307 : ∀ α i, T.cone.eqn α i ∈ Set.range f)
  (hΔ : ∀ α, ∃ n : ℕ, n ≠ 0 ∧ T.cone.Δ α = n • Δ α)
  (h_step_19501 : ∀ α, (Matrix.of fun i j : T.cone.bound α =>
    pderiv (j : T.cone.θ ⊕ T.cone.η) (T.cone.eqn α i)).det ∣ Δ α)
  (h_step_26873 : ∀ α j, Δ α * f j ∈ Ideal.span (Set.range (T.cone.eqn α)))

theorem of_ideal_lem_40
    (h_step_32556 : ∀ F ∈ T.cone.I, ∃ a : ℕ, s.factorial ^ a • F ∈ Ideal.span (Set.range f))
    (hn : ∀ α, ∃ n a : ℕ, n ∣ s.factorial ^ a ∧ T.cone.Δ α = n • Δ α) {e b p₀ : ℕ} (hs : s ≤ p₀)
    (h : T.cone.wittMvpolyPrimeDef_17 g e b fun _ => p₀) :
    (mvpolySubmoduleIdealDef_2 T f Δ hf hq h_step_32307 hΔ h_step_19501 h_step_26873).wittMvpolyPrimeDef_17 g e b fun _ => p₀ := by
  intro d p _ hp x hx
  have hps : ¬ p ∣ s.factorial := fun hdvd =>
    absurd ((Nat.Prime.dvd_factorial (Fact.out : p.Prime)).mp hdvd) (not_le.mpr (hs.trans_lt hp))
  have h_step_16316 : ∀ (S : Type) [CommRing S] [Algebra (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) S]
      (y : aux_sym_4249.AuxNs4096.aux_sym_9450.aux_sym_3628 p (T.cone.θ ⊕ T.cone.η) S),
      (mvpolySubmoduleIdealDef_2 T f Δ hf hq h_step_32307 hΔ h_step_19501 h_step_26873).aux_decl_954 y → T.cone.aux_decl_954 y := by
    intro S _ _ y ⟨hy, α, hα⟩
    refine ⟨fun F hF => ?_, α, ?_⟩
    · obtain ⟨a, ha⟩ := h_step_32556 F hF
      refine AuxNs3439.aeval_eq_zero_of_mvpoly_ideal_lem_3 (N := s.factorial) (n := a) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) hps hy ?_
      show (s.factorial : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) ^ a * F ∈ Ideal.span (Set.range f)
      rwa [← Nat.cast_pow, ← nsmul_eq_mul]
    · obtain ⟨n, a, hna, he⟩ := hn α
      have hpn : ¬ p ∣ n := fun hdvd =>
        hps ((Nat.Prime.prime (Fact.out : p.Prime)).dvd_of_dvd_pow (hdvd.trans hna))
      have hu := (AuxNs3439.witt_of_prime_lem_4 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) S hpn).map
        (WittVector.constantCoeff (p := p) (R := S))
      rw [he, nsmul_eq_mul, map_mul, map_natCast, ← WittVector.constantCoeff_apply, map_mul]
      rw [← WittVector.constantCoeff_apply] at hα
      exact hu.mul hα
  obtain ⟨P, aux_sym_8921, aux_sym_8036, h_step_25479⟩ := h d p hp x fun j => h_step_16316 _ _ (hx j)
  exact ⟨P, aux_sym_8921, aux_sym_8036, fun S _ _ y hy => h_step_25479 S y (h_step_16316 S y hy)⟩

theorem aux_sym_50 : auxDef_134 := by
  intro g M s T e b p₀ hT hs h
  obtain ⟨f, hf, h_step_32556, hqb, hch⟩ := hT.aux_sym_10633
  have h_step_21128 := fun α => (hch α).2
  choose n Δ hna h_step_4843 h_step_27241 h_step_19501 h_step_26873 using h_step_21128
  have hq : ∀ y, ∃ q : Polynomial (MvPolynomial T.cone.θ ℤ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ Ideal.span (Set.range f) :=
    fun y => (hqb y).imp fun _ h => ⟨h.1, h.2.2⟩
  have hΔ : ∀ α, ∃ n : ℕ, n ≠ 0 ∧ T.cone.Δ α = n • Δ α :=
    fun α => ⟨n α, (hna α).elim fun a ha => ne_zero_of_dvd_ne_zero
      (pow_ne_zero a (Nat.factorial_ne_zero s)) ha, h_step_4843 α⟩
  exact ⟨mvpolySubmoduleIdealDef_2 T f Δ (fun j => (hf j).2.2) hq (fun α => (hch α).1) hΔ h_step_19501 h_step_26873,
    aux_lem_16459 T f Δ _ hq _ hΔ h_step_19501 h_step_26873 fun j => (hf j).1,
    of_mvpoly_poly_lem_9 T f Δ _ hq _ hΔ h_step_19501 h_step_26873 hT (fun j => (hf j).2.1) h_step_27241 hqb,
    of_ideal_lem_40 T f Δ _ hq _ hΔ h_step_19501 h_step_26873 h_step_32556
      (fun α => (hna α).elim fun a ha => ⟨n α, a, ha, h_step_4843 α⟩) hs h⟩

end aux_sym_5167.aux_sym_6953.AuxNs5683
