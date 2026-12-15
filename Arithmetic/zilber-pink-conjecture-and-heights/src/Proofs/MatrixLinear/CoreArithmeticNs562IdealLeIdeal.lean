module
public import Proofs.CoreArithmetic.CoreArithmeticNs562Lam
public import Proofs.CoreArithmetic.FieldRingArtinGaloisEq

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace AnalyticZeroFree.Field.CoreArithmeticNs562
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : CoreArithmeticNs3528 b c)

theorem ideal_le_of_ideal_norm_lem {N₀ : ℕ} [NeZero N₀] (hN₀ : Nat.Coprime N₀ G.q₀) {A : ℝ} (hA : 0 ≤ A)
    (hnorm : (Ideal.absNorm (Ideal.span {G.artinGaloisDef_44, (G.S : 𝓞 L)}) : ℝ) ≤ A ^ Fintype.card D) :
    ∃ rep : convexMeasureDef_696 D N₀ → 𝓞 L, ∀ r, rep r ∈ Ideal.span {G.artinGaloisDef_44, (G.S : 𝓞 L)} ∧ zmodDef_370 b N₀ (rep r) = r ∧
      (coreArithmeticDef_548 b (rep r) : ℝ) ≤ c * A * N₀ := by
  classical
  set 𝔞 : Ideal (𝓞 L) := Ideal.span {G.artinGaloisDef_44, (G.S : 𝓞 L)} with h_step_hyp_8306
  set 𝔫 : Ideal (𝓞 L) := Ideal.span {((N₀ : ℕ) : 𝓞 L)} with h_step_hyp_4048
  have hd : Fintype.card D ≠ 0 := by
    haveI := b.index_nonempty
    exact Fintype.card_ne_zero
  have h_ne_zero_hyp_86 : ((N₀ : ℕ) : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N₀)
  have h_nonempty_hyp_44 : ((G.S : ℕ) : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ G.q₀.2.ne_zero)
  have h_mem_hyp_2668 : ((G.S : ℕ) : 𝓞 L) ∈ 𝔞 := Ideal.subset_span (by simp)
  have h_ne_hyp_68 : 𝔞 ≠ ⊥ := fun h => h_nonempty_hyp_44 ((Submodule.eq_bot_iff _).1 h _ h_mem_hyp_2668)
  have h_ne_hyp_216 : 𝔫 ≠ ⊥ := by
    rw [h_step_hyp_4048, Ne, Ideal.span_singleton_eq_bot]
    exact h_ne_zero_hyp_86
  have h_ne_hyp_444 : 𝔞 * 𝔫 ≠ ⊥ := by
    rw [Ne, Ideal.mul_eq_bot]
    tauto
  have hcop : Nat.Coprime N₀ G.S := Nat.Coprime.pow_right _ hN₀
  have h_step_hyp_22856 : (N₀ : ℤ) * Nat.gcdA N₀ G.S + (G.S : ℤ) * Nat.gcdB N₀ G.S = 1 := by
    have h := Nat.gcd_eq_gcd_ab N₀ G.S
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    exact h.symm
  have h1 : ((N₀ : ℕ) : 𝓞 L) * ((Nat.gcdA N₀ G.S : ℤ) : 𝓞 L)
      + ((G.S : ℕ) : 𝓞 L) * ((Nat.gcdB N₀ G.S : ℤ) : 𝓞 L) = 1 := by
    have h := congrArg (fun z : ℤ => (z : 𝓞 L)) h_step_hyp_22856
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one] at h
    exact h
  obtain ⟨x, hxa, hxd⟩ : ∃ x : convexMeasureDef_696 D N₀ → 𝓞 L, (∀ r, x r ∈ 𝔞) ∧ ∀ r, core_arithmetic_iff_lem_206 b r - x r ∈ 𝔫 := by
    refine ⟨fun r => ((G.S : ℕ) : 𝓞 L) * ((Nat.gcdB N₀ G.S : ℤ) : 𝓞 L) * core_arithmetic_iff_lem_206 b r, fun r => ?_, fun r => ?_⟩
    · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h_mem_hyp_2668)
    · have he : core_arithmetic_iff_lem_206 b r - ((G.S : ℕ) : 𝓞 L) * ((Nat.gcdB N₀ G.S : ℤ) : 𝓞 L) * core_arithmetic_iff_lem_206 b r
          = ((N₀ : ℕ) : 𝓞 L) * (((Nat.gcdA N₀ G.S : ℤ) : 𝓞 L) * core_arithmetic_iff_lem_206 b r) := by
        linear_combination (-(core_arithmetic_iff_lem_206 b r)) * h1
      rw [he, h_step_hyp_4048]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  obtain ⟨val_fld_2600, h_exp_eq_hyp, hsize⟩ := G.law.core_arithmetic_exists_of_abs_lem h_ne_hyp_444
  have h_log_height_hyp_62 : (Ideal.absNorm (𝔞 * 𝔫) : ℝ) ≤ (A * N₀) ^ Fintype.card D := by
    rw [map_mul, h_step_hyp_4048, Ideal.absNorm_span_natCast, Module.finrank_eq_card_basis b, Nat.cast_mul,
      Nat.cast_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right hnorm (by positivity)
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : (Ideal.absNorm (𝔞 * 𝔫) : ℝ) ^ ((1 : ℝ) / Fintype.card D) ≤ A * N₀ := by
    calc (Ideal.absNorm (𝔞 * 𝔫) : ℝ) ^ ((1 : ℝ) / Fintype.card D)
        ≤ ((A * N₀) ^ Fintype.card D) ^ ((1 : ℝ) / Fintype.card D) :=
          Real.rpow_le_rpow (by positivity) h_log_height_hyp_62 (by positivity)
      _ = A * N₀ := by rw [one_div]; exact Real.pow_rpow_inv_natCast (by positivity) hd
  have hc : 0 ≤ c := le_trans zero_le_one G.law.one_le
  have h_le_hyp_3502 : 𝔞 * 𝔫 ≤ 𝔞 := Ideal.mul_le_left
  have h_le_hyp_10674 : 𝔞 * 𝔫 ≤ 𝔫 := Ideal.mul_le_right
  refine ⟨fun r => val_fld_2600 (Ideal.Quotient.mk (𝔞 * 𝔫) (x r)), fun r => ⟨?_, ?_, ?_⟩⟩
  · have hy := (Ideal.Quotient.eq).1 (h_exp_eq_hyp (Ideal.Quotient.mk (𝔞 * 𝔫) (x r)))
    have h := Ideal.add_mem 𝔞 (h_le_hyp_3502 hy) (hxa r)
    rwa [sub_add_cancel] at h
  · have hy := (Ideal.Quotient.eq).1 (h_exp_eq_hyp (Ideal.Quotient.mk (𝔞 * 𝔫) (x r)))
    have hmem := Ideal.sub_mem 𝔫 (h_le_hyp_10674 hy) (hxd r)
    rw [sub_sub_sub_cancel_right] at hmem
    have hz := (combinatorics_graph_eq_lem_5302 b N₀ _).2 hmem
    calc zmodDef_370 b N₀ (val_fld_2600 (Ideal.Quotient.mk (𝔞 * 𝔫) (x r)))
        = zmodDef_370 b N₀ ((val_fld_2600 (Ideal.Quotient.mk (𝔞 * 𝔫) (x r)) - core_arithmetic_iff_lem_206 b r) + core_arithmetic_iff_lem_206 b r) := by
          rw [sub_add_cancel]
      _ = r := by rw [combinatorics_graph_eq_lem_3650, hz, zmod_eq_lem_198, zero_add]
  · calc (coreArithmeticDef_548 b (val_fld_2600 (Ideal.Quotient.mk (𝔞 * 𝔫) (x r))) : ℝ)
        ≤ c * (Ideal.absNorm (𝔞 * 𝔫) : ℝ) ^ ((1 : ℝ) / Fintype.card D) := hsize _
      _ ≤ c * (A * N₀) := mul_le_mul_of_nonneg_left witt_subspace_prop_of_mvpoly_poly_lem_138 hc
      _ = c * A * N₀ := by ring

end AnalyticZeroFree.Field.CoreArithmeticNs562
