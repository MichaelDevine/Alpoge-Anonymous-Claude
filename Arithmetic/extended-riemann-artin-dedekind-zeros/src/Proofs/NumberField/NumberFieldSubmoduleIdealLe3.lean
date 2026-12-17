module
public import Proofs.NumberField.NumberFieldFinsetSum2
public import Proofs.NumberField.NumberFieldFinrankLinearMapEq3

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs1072
open aux_sym_4249 aux_sym_4249.aux_sym_1256

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : AuxNs6046 b c)

theorem ideal_le_of_coprime_card_lem {N₀ : ℕ} [NeZero N₀] (hN₀ : Nat.Coprime N₀ G.q₀) {A : ℝ} (hA : 0 ≤ A)
    (hnorm : (Ideal.absNorm (Ideal.span {G.aux_sym_246, (G.S : 𝓞 L)}) : ℝ) ≤ A ^ Fintype.card D) :
    ∃ rep : aux_sym_8728 D N₀ → 𝓞 L, ∀ r, rep r ∈ Ideal.span {G.aux_sym_246, (G.S : 𝓞 L)} ∧ zmodDef_268 b N₀ (rep r) = r ∧
      (finsetDef_86 b (rep r) : ℝ) ≤ c * A * N₀ := by
  classical
  set 𝔞 : Ideal (𝓞 L) := Ideal.span {G.aux_sym_246, (G.S : 𝓞 L)} with h_step_7294
  set 𝔫 : Ideal (𝓞 L) := Ideal.span {((N₀ : ℕ) : 𝓞 L)} with h_step_3566
  have hd : Fintype.card D ≠ 0 := by
    haveI := b.index_nonempty
    exact Fintype.card_ne_zero
  have h_step_2412 : ((N₀ : ℕ) : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N₀)
  have h_step_50788 : ((G.S : ℕ) : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ G.q₀.2.ne_zero)
  have h_step_34360 : ((G.S : ℕ) : 𝓞 L) ∈ 𝔞 := Ideal.subset_span (by simp)
  have h_step_9438 : 𝔞 ≠ ⊥ := fun h => h_step_50788 ((Submodule.eq_bot_iff _).1 h _ h_step_34360)
  have h_step_26517 : 𝔫 ≠ ⊥ := by
    rw [h_step_3566, Ne, Ideal.span_singleton_eq_bot]
    exact h_step_2412
  have h_step_54452 : 𝔞 * 𝔫 ≠ ⊥ := by
    rw [Ne, Ideal.mul_eq_bot]
    tauto
  have hcop : Nat.Coprime N₀ G.S := Nat.Coprime.pow_right _ hN₀
  have h_step_20222 : (N₀ : ℤ) * Nat.gcdA N₀ G.S + (G.S : ℤ) * Nat.gcdB N₀ G.S = 1 := by
    have h := Nat.gcd_eq_gcd_ab N₀ G.S
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    exact h.symm
  have h1 : ((N₀ : ℕ) : 𝓞 L) * ((Nat.gcdA N₀ G.S : ℤ) : 𝓞 L)
      + ((G.S : ℕ) : 𝓞 L) * ((Nat.gcdB N₀ G.S : ℤ) : 𝓞 L) = 1 := by
    have h := congrArg (fun z : ℤ => (z : 𝓞 L)) h_step_20222
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one] at h
    exact h
  obtain ⟨x, hxa, hxd⟩ : ∃ x : aux_sym_8728 D N₀ → 𝓞 L, (∀ r, x r ∈ 𝔞) ∧ ∀ r, aux_sym_1850 b r - x r ∈ 𝔫 := by
    refine ⟨fun r => ((G.S : ℕ) : 𝓞 L) * ((Nat.gcdB N₀ G.S : ℤ) : 𝓞 L) * aux_sym_1850 b r, fun r => ?_, fun r => ?_⟩
    · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h_step_34360)
    · have he : aux_sym_1850 b r - ((G.S : ℕ) : 𝓞 L) * ((Nat.gcdB N₀ G.S : ℤ) : 𝓞 L) * aux_sym_1850 b r
          = ((N₀ : ℕ) : 𝓞 L) * (((Nat.gcdA N₀ G.S : ℤ) : 𝓞 L) * aux_sym_1850 b r) := by
        linear_combination (-(aux_sym_1850 b r)) * h1
      rw [he, h_step_3566]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  obtain ⟨aux_sym_4390, h_step_2294, hsize⟩ := G.law.aux_lem_93 h_step_54452
  have h_step_42136 : (Ideal.absNorm (𝔞 * 𝔫) : ℝ) ≤ (A * N₀) ^ Fintype.card D := by
    rw [map_mul, h_step_3566, Ideal.absNorm_span_natCast, Module.finrank_eq_card_basis b, Nat.cast_mul,
      Nat.cast_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right hnorm (by positivity)
  have aux_sym_5102 : (Ideal.absNorm (𝔞 * 𝔫) : ℝ) ^ ((1 : ℝ) / Fintype.card D) ≤ A * N₀ := by
    calc (Ideal.absNorm (𝔞 * 𝔫) : ℝ) ^ ((1 : ℝ) / Fintype.card D)
        ≤ ((A * N₀) ^ Fintype.card D) ^ ((1 : ℝ) / Fintype.card D) :=
          Real.rpow_le_rpow (by positivity) h_step_42136 (by positivity)
      _ = A * N₀ := by rw [one_div]; exact Real.pow_rpow_inv_natCast (by positivity) hd
  have hc : 0 ≤ c := le_trans zero_le_one G.law.one_le
  have h_step_12728 : 𝔞 * 𝔫 ≤ 𝔞 := Ideal.mul_le_left
  have h_step_38132 : 𝔞 * 𝔫 ≤ 𝔫 := Ideal.mul_le_right
  refine ⟨fun r => aux_sym_4390 (Ideal.Quotient.mk (𝔞 * 𝔫) (x r)), fun r => ⟨?_, ?_, ?_⟩⟩
  · have hy := (Ideal.Quotient.eq).1 (h_step_2294 (Ideal.Quotient.mk (𝔞 * 𝔫) (x r)))
    have h := Ideal.add_mem 𝔞 (h_step_12728 hy) (hxa r)
    rwa [sub_add_cancel] at h
  · have hy := (Ideal.Quotient.eq).1 (h_step_2294 (Ideal.Quotient.mk (𝔞 * 𝔫) (x r)))
    have hmem := Ideal.sub_mem 𝔫 (h_step_38132 hy) (hxd r)
    rw [sub_sub_sub_cancel_right] at hmem
    have hz := (aux_iff_lem_1756 b N₀ _).2 hmem
    calc zmodDef_268 b N₀ (aux_sym_4390 (Ideal.Quotient.mk (𝔞 * 𝔫) (x r)))
        = zmodDef_268 b N₀ ((aux_sym_4390 (Ideal.Quotient.mk (𝔞 * 𝔫) (x r)) - aux_sym_1850 b r) + aux_sym_1850 b r) := by
          rw [sub_add_cancel]
      _ = r := by rw [aux_eq_lem_9790, hz, aux_eq_lem_2846, zero_add]
  · calc (finsetDef_86 b (aux_sym_4390 (Ideal.Quotient.mk (𝔞 * 𝔫) (x r))) : ℝ)
        ≤ c * (Ideal.absNorm (𝔞 * 𝔫) : ℝ) ^ ((1 : ℝ) / Fintype.card D) := hsize _
      _ ≤ c * (A * N₀) := mul_le_mul_of_nonneg_left aux_sym_5102 hc
      _ = c * A * N₀ := by ring

end aux_sym_9833.Field.AuxNs1072
