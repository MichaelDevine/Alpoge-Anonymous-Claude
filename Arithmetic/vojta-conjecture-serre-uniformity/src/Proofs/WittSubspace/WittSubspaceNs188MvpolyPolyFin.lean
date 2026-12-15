module
public import Proofs.SchemesCurves.CompleteVarietiesPlace

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.WittSubspaceNs188
open NumberField Module Arithmetic2.CompleteVarieties

variable {F : Type} [Field F] [NumberField F]
private lemma mvpoly_poly_fin_place_le_lem (v : FinitePlace F) (n : ℕ) : v (n : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  simpa using FinitePlace.norm_le_one F v.maximalIdeal (n : 𝓞 F)

private lemma inf_place_fin_place_lt_lem (v : FinitePlace F) (N : ℕ+) : 0 < v ((N : ℕ) : F) :=
  FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr N.ne_zero)

private lemma witt_subspace_eq_of_inf_place_lem_4 (v : InfinitePlace F) (N : ℕ+) :
    Place.bound (Sum.inl v : Place F) N = ((N : ℕ) : ℝ) ^ v.mult := by
  have h1 : (1 : ℝ) ≤ ((N : ℕ) : ℝ) ^ v.mult := one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr N.ne_zero)
  simp only [Place.bound, Place.norm, InfinitePlace.map_natCast]
  exact max_eq_left ((inv_le_one_of_one_le₀ h1).trans h1)

private lemma witt_subspace_eq_of_fin_place_lem_72 (v : FinitePlace F) (N : ℕ+) :
    Place.bound (Sum.inr v : Place F) N = (v ((N : ℕ) : F))⁻¹ := by
  have h0 := inf_place_fin_place_lt_lem v N
  have h1 := mvpoly_poly_fin_place_le_lem v (N : ℕ)
  simp only [Place.bound, Place.norm]
  exact max_eq_right (h1.trans (one_le_inv₀ h0 |>.mpr h1))

theorem log_le_lem_1168 (w : Place F) (N : ℕ+) : 1 ≤ w.bound N := by
  rcases w with v | v
  · rw [witt_subspace_eq_of_inf_place_lem_4]
    exact one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr N.ne_zero)
  · rw [witt_subspace_eq_of_fin_place_lem_72]
    exact (one_le_inv₀ (inf_place_fin_place_lt_lem v N)).mpr (mvpoly_poly_fin_place_le_lem v _)

theorem abs_le_lem_2238 (w : Place F) (N N' : ℕ+) : w.bound (N * N') = w.bound N * w.bound N' := by
  rcases w with v | v
  · simp only [witt_subspace_eq_of_inf_place_lem_4, PNat.mul_coe, Nat.cast_mul, mul_pow]
  · simp only [witt_subspace_eq_of_fin_place_lem_72, PNat.mul_coe, Nat.cast_mul, map_mul, mul_inv]

theorem log_ne_zero_lem_22 (w : Place F) : 0 ≤ w.logNorm := by
  rcases w with v | v
  · exact le_rfl
  · exact Real.log_natCast_nonneg _

theorem log_abs_ne_zero_lem_4 (w : Place F) (N : ℕ+) (h : w.bound N ≠ 1) : w.logNorm ≤ Real.log (w.bound N) := by
  rcases w with v | v
  · exact Real.log_nonneg (log_le_lem_1168 _ N)
  · rw [witt_subspace_eq_of_fin_place_lem_72] at h ⊢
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
end Arithmetic2.CompleteVarieties.WittSubspaceNs188
