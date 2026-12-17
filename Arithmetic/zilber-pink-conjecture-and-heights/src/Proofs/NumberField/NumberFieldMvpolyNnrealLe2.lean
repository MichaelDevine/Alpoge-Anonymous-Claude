import Proofs.NumberField.NumberFieldMvpolyRingHom2

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42
open aux_sym_4249 MvPolynomial NumberField aux_sym_349

namespace AuxNs296

variable {F : Type} [Field F] [NumberField F]

theorem aux_le_lem_8466 (x : 𝓞 F) : 0 ≤ aux_sym_2211 x :=
  Real.log_nonneg (le_max_left _ _)

theorem aux_eq_zero_lem_513 : aux_sym_2211 (0 : 𝓞 F) = 0 := by
  simp [aux_sym_2211, house]

theorem aux_eq_zero_lem_938 : aux_sym_2211 (-1 : 𝓞 F) = 0 := by
  have h : house (-1 : F) = 1 := by
    simpa using house_intCast (K := F) (-1)
  simp [aux_sym_2211, h]

theorem aux_sym_2589 {R σ τ : Type} [CommSemiring R] {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ R) (a : τ →₀ ℕ) :
    (∃ b, (rename f P).coeff a = P.coeff b) ∨ (rename f P).coeff a = 0 := by
  by_cases h : ∃ b : σ →₀ ℕ, Finsupp.mapDomain f b = a
  · obtain ⟨b, rfl⟩ := h
    exact Or.inl ⟨b, coeff_rename_mapDomain f hf P b⟩
  · refine Or.inr (coeff_rename_eq_zero f P a fun b hb => (h ⟨b, hb⟩).elim)

theorem of_mvpoly_lem_85 {ι : Type} {k Q Q' : ℕ} {J : ℝ} (hk : 1 ≤ k) (hQ : Q' ≤ Q) (aux_sym_5952 : 0 < J)
    {s : ℕ} (P : MvPolynomial ι (𝓞 F)) (hP : numberFieldMvpolyCoeffDef_7 k Q J P) :
    numberFieldMvpolyCoeffDef_7 (auxDef_5527 k) Q' (2 * J) (rename (Sum.inl : ι → auxDef_3217 ι s) P) := by
  refine ⟨?_, fun a => ?_⟩
  · refine (totalDegree_rename_le _ _).trans (hP.1.trans ?_)
    unfold auxDef_5527
    nlinarith
  · have key : ∀ x : 𝓞 F, (Q : ℝ) * aux_sym_2211 x ≤ J → (Q' : ℝ) * aux_sym_2211 x ≤ 2 * J := fun x hx => by
      have : (Q' : ℝ) * aux_sym_2211 x ≤ Q * aux_sym_2211 x :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) (aux_le_lem_8466 x)
      linarith
    rcases aux_sym_2589 Sum.inl_injective P a with ⟨b, hb⟩ | hb
    · rw [hb]; exact key _ (hP.2 b)
    · rw [hb, aux_eq_zero_lem_513]; linarith

theorem aux_sym_9657 {σ : Type} (c : 𝓞 F) {x y w : σ} (hy : x ≠ y) (hw : x ≠ w) (a : σ →₀ ℕ) :
    (C c * X x - X y * X w : MvPolynomial σ (𝓞 F)).coeff a = c ∨
      (C c * X x - X y * X w : MvPolynomial σ (𝓞 F)).coeff a = -1 ∨
      (C c * X x - X y * X w : MvPolynomial σ (𝓞 F)).coeff a = 0 := by
  classical
  have h_step_26865 : (X y * X w : MvPolynomial σ (𝓞 F)) = monomial (Finsupp.single y 1 + Finsupp.single w 1) 1 := by
    simp [X, monomial_mul_monomial]
  rw [coeff_sub, coeff_C_mul, h_step_26865, coeff_X, coeff_monomial]
  by_cases h1 : Finsupp.single x 1 = a
  · have h2 : ¬ Finsupp.single y 1 + Finsupp.single w 1 = a := by
      subst h1
      intro h
      have := congrArg (fun g : σ →₀ ℕ => g x) h
      simp [hy, hw] at this
    simp [h1, h2]
  · by_cases h2 : Finsupp.single y 1 + Finsupp.single w 1 = a <;> simp [h1, h2]

end AuxNs296

open AuxNs296 in
theorem aux_lem_5491 : numberFieldMvpolyEvalDef_4 := by
  intro F _ _ ι κ s k Q Q' J z ρ u U V m hk hQ aux_sym_5952 hρ hm i
  rcases i with i | j
  · refine ⟨of_mvpoly_lem_85 hk hQ aux_sym_5952 (ρ i) (hρ i).1, ?_⟩
    simp only [mvpolyDef_63, Sum.elim_inl, eval_rename]
    exact (hρ i).2
  · refine ⟨⟨?_, fun a => ?_⟩, ?_⟩
    · simp only [mvpolyDef_63, Sum.elim_inr]
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, totalDegree_X]
        unfold auxDef_5527; nlinarith
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_X, totalDegree_X]
        unfold auxDef_5527; nlinarith
    · simp only [mvpolyDef_63, Sum.elim_inr]
      rcases aux_sym_9657 (m j) (x := (Sum.inl (u j) : auxDef_3217 ι s))
          (y := Sum.inr (Sum.inl j)) (w := Sum.inr (Sum.inr j)) Sum.inl_ne_inr Sum.inl_ne_inr a
        with h | h | h
      · rw [h]; exact (hm j).2
      · rw [h, aux_eq_zero_lem_938]; linarith
      · rw [h, aux_eq_zero_lem_513]; linarith
    · simp [mvpolyDef_63, auxDef_10818, (hm j).1]

end aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42
