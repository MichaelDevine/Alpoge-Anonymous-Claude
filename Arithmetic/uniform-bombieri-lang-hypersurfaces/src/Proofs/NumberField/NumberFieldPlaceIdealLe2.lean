module
public import Proofs.Scheme.SchemeNumberFieldPlace

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs1230
open NumberField Module aux_sym_5167.AuxNs416

variable {F : Type} [Field F] [NumberField F]
private lemma aux_sym_5597 (v : FinitePlace F) (n : ℕ) : v (n : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  simpa using FinitePlace.norm_le_one F v.maximalIdeal (n : 𝓞 F)

private lemma lt_of_place_lem_22 (v : FinitePlace F) (N : ℕ+) : 0 < v ((N : ℕ) : F) :=
  FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr N.ne_zero)

private lemma eq_of_place_lem_9 (v : InfinitePlace F) (N : ℕ+) :
    aux_sym_9762.bound (Sum.inl v : aux_sym_9762 F) N = ((N : ℕ) : ℝ) ^ v.mult := by
  have h1 : (1 : ℝ) ≤ ((N : ℕ) : ℝ) ^ v.mult := one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr N.ne_zero)
  simp only [aux_sym_9762.bound, aux_sym_9762.norm, InfinitePlace.map_natCast]
  exact max_eq_left ((inv_le_one_of_one_le₀ h1).trans h1)

private lemma eq_of_place_lem_80 (v : FinitePlace F) (N : ℕ+) :
    aux_sym_9762.bound (Sum.inr v : aux_sym_9762 F) N = (v ((N : ℕ) : F))⁻¹ := by
  have h0 := lt_of_place_lem_22 v N
  have h1 := aux_sym_5597 v (N : ℕ)
  simp only [aux_sym_9762.bound, aux_sym_9762.norm]
  exact max_eq_right (h1.trans (one_le_inv₀ h0 |>.mpr h1))

theorem aux_le_lem_7521 (w : aux_sym_9762 F) (N : ℕ+) : 1 ≤ w.bound N := by
  rcases w with v | v
  · rw [eq_of_place_lem_9]
    exact one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr N.ne_zero)
  · rw [eq_of_place_lem_80]
    exact (one_le_inv₀ (lt_of_place_lem_22 v N)).mpr (aux_sym_5597 v _)

theorem aux_lem_30146 (w : aux_sym_9762 F) (N N' : ℕ+) : w.bound (N * N') = w.bound N * w.bound N' := by
  rcases w with v | v
  · simp only [eq_of_place_lem_9, PNat.mul_coe, Nat.cast_mul, mul_pow]
  · simp only [eq_of_place_lem_80, PNat.mul_coe, Nat.cast_mul, map_mul, mul_inv]

theorem aux_le_lem_7951 (w : aux_sym_9762 F) : 0 ≤ w.aux_sym_4393 := by
  rcases w with v | v
  · exact le_rfl
  · exact Real.log_natCast_nonneg _

theorem log_le_lem_344 (w : aux_sym_9762 F) (N : ℕ+) (h : w.bound N ≠ 1) : w.aux_sym_4393 ≤ Real.log (w.bound N) := by
  rcases w with v | v
  · exact Real.log_nonneg (aux_le_lem_7521 _ N)
  · rw [eq_of_place_lem_80] at h ⊢
    have hN : ((N : ℕ) : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
    have key := FinitePlace.apply_mul_absNorm_pow_eq_one v hN
    simp only [map_natCast] at key
    set m := multiplicity v.maximalIdeal.asIdeal (Ideal.span {((N : ℕ) : 𝓞 F)})
    have hm : m ≠ 0 := by
      rintro hm
      rw [hm, pow_zero, mul_one] at key
      exact h (by rw [key, inv_one])
    have hinv : (v ((N : ℕ) : F))⁻¹ = (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ m :=
      inv_eq_of_mul_eq_one_right key
    have hA : (1 : ℝ) ≤ Ideal.absNorm v.maximalIdeal.asIdeal := by
      exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
    rw [hinv]
    exact Real.log_le_log (by linarith) (le_self_pow₀ hA hm)
end aux_sym_5167.AuxNs416.AuxNs1230
