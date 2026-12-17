module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly96

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField

private lemma prod_eq_lem_59 {M : Type} [DecidableEq M] [Fintype M] (μ : M → ℝ) (i : M) (j : ℕ) :
    ∏ k, μ k ^ (Pi.single i (j : ℤ) : M → ℤ) k = μ i ^ j := by
  rw [Fintype.prod_eq_single i (fun k hk => by simp [hk])]
  simp

private lemma aux_le_lem_7435 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    (hV : AuxNs1781) (D : Derivation F K K) (O : aux_decl_252 F K) (w : AbsoluteValue F ℝ) (f : K)
    (L : ℕ) (μ ν : ℝ) (hμ : 0 < μ) (hν : 1 ≤ ν) (h0 : w (aux_sym_42 O f) ≤ ν)
    (hr : ∀ m < L, D^[m] f ≠ 0 →
      aux_sym_42 O (D^[m] f) ≠ 0 ∧ w (aux_sym_42 O (D^[m + 1] f) / aux_sym_42 O (D^[m] f)) ≤ μ) :
    ∀ j ≤ L, w (aux_sym_42 O (D^[j] f)) ≤ μ ^ j * ν := by
  have aux_sym_6647 : aux_sym_42 O (0 : K) = 0 := by
    simpa using ((hV F K).1 O).choose_spec.2.1 0
  intro j hj
  induction j with
  | zero => simpa using h0
  | succ m ih =>
    have hm : m < L := hj
    have h_step_41044 := ih hm.le
    by_cases hf : D^[m] f = 0
    · have : D^[m + 1] f = 0 := by
        rw [Function.iterate_succ_apply', hf, map_zero]
      rw [this, aux_sym_6647, map_zero]
      positivity
    · obtain ⟨aux_sym_8036, hle⟩ := hr m hm hf
      have hw : w (aux_sym_42 O (D^[m] f)) ≠ 0 := by simpa using aux_sym_8036
      have hpos : 0 < w (aux_sym_42 O (D^[m] f)) := lt_of_le_of_ne (by positivity) (Ne.symm hw)
      rw [map_div₀, div_le_iff₀ hpos] at hle
      calc w (aux_sym_42 O (D^[m + 1] f)) ≤ μ * w (aux_sym_42 O (D^[m] f)) := hle
        _ ≤ μ * (μ ^ m * ν) := by gcongr
        _ = μ ^ (m + 1) * ν := by ring

theorem aux_lem_22747 : numberFieldFinsetCardDef_9 := by
  intro hV F K _ _ _ _ 𝓑 q M _ _ x Γ L S w μ ν θ hμ hν hθ hS _ hΓ hdiff
  refine ⟨fun i f hf => ⟨(hΓ i f hf).1, fun j hj => ?_⟩, fun i c hc => ?_⟩
  · rw [hS]
    obtain ⟨_, h0, hr⟩ := hΓ i f hf
    have := aux_le_lem_7435 hV 𝓑.D (x i) w f L (μ i) ν (hμ i) hν h0 hr j hj
    rw [prod_eq_lem_59]
    simpa using this
  · obtain ⟨aux_sym_8036, hle⟩ := hdiff i c hc
    refine ⟨aux_sym_8036, ?_⟩
    rw [hS]
    have h1 : ∏ k, μ k ^ (Pi.single i ((1 : ℕ) : ℤ) : M → ℤ) k = μ i ^ 1 := prod_eq_lem_59 μ i 1
    simp only [Nat.cast_one] at h1
    rw [h1]
    simpa using hle

end AuxNs3019.AuxNs6255
