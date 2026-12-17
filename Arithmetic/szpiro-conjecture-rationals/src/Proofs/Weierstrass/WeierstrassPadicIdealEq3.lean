module
public import Proofs.Weierstrass.WeierstrassPrime3

@[expose] public section

namespace AuxNs3019.AuxNs531

open AuxNs3019.AuxNs2509 WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private lemma aux_eq_lem_2122 (A B : ℤ) : (weierstrassDef_71 A B).c₄ = -48 * A := by
  simp [weierstrassDef_71, c₄, b₂, b₄]
  ring

private lemma aux_eq_lem_14278 (A B : ℤ) : (weierstrassDef_71 A B).c₆ = -864 * B := by
  simp [weierstrassDef_71, c₆, b₂, b₄, b₆]
  ring

private lemma aux_eq_lem_15734 (A B : ℤ) : (weierstrassDef_71 A B).Δ = -16 * aux_sym_2112 A B := by
  simp [weierstrassDef_71, aux_sym_2112, Δ, b₂, b₄, b₆, b₈]
  ring

private lemma norm_eq_lem_89 (hp : 5 ≤ p) (a b : ℕ) :
    ‖((2 ^ a * 3 ^ b : ℕ) : ℚ_[p])‖ = 1 := by
  rw [Padic.norm_natCast_eq_one_iff]
  exact .mul_right (.pow_right _ ((Nat.coprime_primes Fact.out Nat.prime_two).2 (by omega)))
    (.pow_right _ ((Nat.coprime_primes Fact.out Nat.prime_three).2 (by omega)))

private lemma norm_le_lem_101 {x : ℚ_[p]} (hx : ‖x‖ < 1) : ‖x‖ ≤ (p : ℝ)⁻¹ := by
  simpa using (Padic.norm_le_pow_iff_norm_lt_pow_add_one x (-1)).2 (by simpa using hx)

private lemma of_norm_lem_29 {x : ℤ_[p]} {n : ℕ} (hx : ‖(x : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ ^ n) :
    (p : ℤ_[p]) ^ n ∣ x := by
  rwa [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow, zpow_neg,
    zpow_natCast, ← inv_pow]

private lemma of_norm_lem_20 {k : ℤ} {n : ℕ} (hk : ‖(k : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ ^ n) :
    (p : ℤ) ^ n ∣ k := by
  rwa [← Padic.norm_int_le_pow_iff_dvd, zpow_neg, zpow_natCast, ← inv_pow]

private lemma ne_zero_of_weierstrass_lem_2 {A B : ℤ} {W : WeierstrassCurve ℤ_[p]}
    (hW : IsModelOfInternal W ((weierstrassDef_71 A B).baseChange ℚ_[p])) :
    ∃ u : ℚ_[p], u ≠ 0 ∧ (W.c₄ : ℚ_[p]) = u ^ 4 * (-48 * A) ∧
      (W.c₆ : ℚ_[p]) = u ^ 6 * (-864 * B) ∧ (W.Δ : ℚ_[p]) = u ^ 12 * (-16 * aux_sym_2112 A B) := by
  obtain ⟨C, hC⟩ := hW
  refine ⟨_, (C.u⁻¹).ne_zero, ?_, ?_, ?_⟩
  · have h := congrArg c₄ hC
    rw [variableChange_c₄, baseChange, baseChange, map_c₄, map_c₄, aux_eq_lem_2122] at h
    simpa using h.symm
  · have h := congrArg c₆ hC
    rw [variableChange_c₆, baseChange, baseChange, map_c₆, map_c₆, aux_eq_lem_14278] at h
    simpa using h.symm
  · have h := congrArg Δ hC
    rw [variableChange_Δ, baseChange, baseChange, map_Δ, map_Δ, aux_eq_lem_15734] at h
    simpa using h.symm

private lemma eq_of_weierstrass_lem_77 (h_step_51550 : weierstrassPrimeDef_29) (hp : 5 ≤ p) {A B : ℤ}
    (h_step_23599 : aux_sym_5260 p A B) (hD : aux_sym_2112 A B ≠ 0) {W : WeierstrassCurve ℤ_[p]}
    {κ : KodairaSymbolInternal} (hW : IsModelOfInternal W ((weierstrassDef_71 A B).baseChange ℚ_[p]))
    (hκ : weierstrassDef_58 W κ) : auxDef_1166 p A B + κ.auxDef_7558 = W.Δ.valuation + 1 := by
  obtain ⟨u, hu, hc₄, h_step_48336, hΔ⟩ := ne_zero_of_weierstrass_lem_2 hW
  have h_step_46560 : W.Δ ≠ 0 := fun h ↦ by simp [h, hu, hD] at hΔ
  have h_step_41375 : ‖(48 : ℚ_[p])‖ = 1 := by simpa using norm_eq_lem_89 hp 4 1
  have h_step_22436 : ‖(864 : ℚ_[p])‖ = 1 := by simpa using norm_eq_lem_89 hp 5 3
  have h_step_21519 : ‖(16 : ℚ_[p])‖ = 1 := by simpa using norm_eq_lem_89 hp 4 0
  have h_step_17931 : ‖(W.c₄ : ℚ_[p])‖ = ‖u‖ ^ 4 * ‖(A : ℚ_[p])‖ := by simp [hc₄, h_step_41375]
  have h_step_19563 : ‖(W.c₆ : ℚ_[p])‖ = ‖u‖ ^ 6 * ‖(B : ℚ_[p])‖ := by simp [h_step_48336, h_step_22436]
  have h_step_49324 : ‖(W.Δ : ℚ_[p])‖ = ‖u‖ ^ 12 * ‖(aux_sym_2112 A B : ℚ_[p])‖ := by simp [hΔ, h_step_21519]
  obtain ⟨-, h₀, h₁, h₂⟩ := h_step_51550 p hp W κ h_step_46560 hκ
  rcases lt_trichotomy ‖u‖ 1 with hlt | heq | hgt
  · have hu' := norm_le_lem_101 hlt
    refine absurd ⟨of_norm_lem_29 ?_, of_norm_lem_29 ?_⟩ (h_step_51550 p hp W κ h_step_46560 hκ).1
    · rw [h_step_17931]
      exact (mul_le_of_le_one_right (by positivity) (Padic.norm_int_le_one A)).trans
        (pow_le_pow_left₀ (norm_nonneg _) hu' 4)
    · rw [h_step_49324]
      exact (mul_le_of_le_one_right (by positivity) (Padic.norm_int_le_one _)).trans
        (pow_le_pow_left₀ (norm_nonneg _) hu' 12)
  · have h_step_49276 : (p : ℤ_[p]) ∣ W.Δ ↔ (p : ℤ) ∣ aux_sym_2112 A B := by
      rw [← PadicInt.norm_lt_one_iff_dvd, PadicInt.norm_def, h_step_49324, heq, one_pow, one_mul,
        Padic.norm_intCast_lt_one_iff]
    have h_step_30201 : (p : ℤ_[p]) ∣ W.c₄ ↔ (p : ℤ) ∣ A := by
      rw [← PadicInt.norm_lt_one_iff_dvd, PadicInt.norm_def, h_step_17931, heq, one_pow, one_mul,
        Padic.norm_intCast_lt_one_iff]
    have h₅ : ¬ p < 5 := by omega
    simp only [auxDef_1166, h₅, ↓reduceIte]
    split_ifs with h_step_13365 h_step_35244
    · exact h₂ (h_step_49276.2 h_step_13365) (h_step_30201.2 h_step_35244)
    · exact h₁ (h_step_49276.2 h_step_13365) (mt h_step_30201.1 h_step_35244)
    · exact (zero_add _).trans (h₀ (mt h_step_49276.1 h_step_13365))
  · have hu' : ‖u⁻¹‖ ≤ (p : ℝ)⁻¹ :=
      norm_le_lem_101 (by simpa using inv_lt_one_of_one_lt₀ hgt)
    have hbound {x : ℚ_[p]} {y : ℤ} {n : ℕ} (hx : ‖x‖ ≤ 1) (h : ‖x‖ = ‖u‖ ^ n * ‖(y : ℚ_[p])‖) :
        ‖(y : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ ^ n := by
      have : ‖(y : ℚ_[p])‖ = ‖u⁻¹‖ ^ n * ‖x‖ := by
        rw [h, norm_inv, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ (norm_ne_zero_iff.2 hu))]
      rw [this]
      exact (mul_le_of_le_one_right (by positivity) hx).trans
        (pow_le_pow_left₀ (norm_nonneg _) hu' n)
    exact (h_step_23599 ⟨of_norm_lem_20 (hbound (PadicInt.norm_le_one W.c₄) h_step_17931),
      of_norm_lem_20 (hbound (PadicInt.norm_le_one W.c₆) h_step_19563)⟩).elim

theorem aux_lem_27226 : auxDef_4763 := by
  intro h_step_35923 h_step_51550 p hp aux_sym_8215 A B h_step_23599 hD
  have : Fact p.Prime := ⟨hp⟩
  have key {W : WeierstrassCurve ℤ_[p]} {κ : KodairaSymbolInternal} :=
    eq_of_weierstrass_lem_77 (W := W) (κ := κ) h_step_51550 aux_sym_8215 h_step_23599 hD
  have hE : ((weierstrassDef_71 A B).baseChange ℚ_[p]).Δ ≠ 0 := by
    rw [baseChange, map_Δ, aux_eq_lem_15734]
    simpa using hD
  obtain ⟨W, κ, hW, hκ⟩ := h_step_35923 p _ hE
  have hmem : auxDef_1166 p A B ∈ oggValues_2 ((weierstrassDef_71 A B).baseChange ℚ_[p]) :=
    ⟨W, κ, hW, hκ, key hW hκ⟩
  obtain ⟨W', κ', hW', hκ', hf⟩ := Nat.sInf_mem ⟨_, hmem⟩
  simp only [aux_sym_10456, hp, ↓reduceDIte]
  exact Nat.add_right_cancel (hf.trans (key hW' hκ').symm)

end AuxNs3019.AuxNs531
