module
public import Proofs.WittSubspace.WittSubspaceNs188FinPlaceFinite

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.WittSubspaceNs188
open NumberField Module Arithmetic2.CompleteVarieties

variable {F : Type} [Field F] [NumberField F]

private lemma witt_subspace_ne_zero_lem_164 (w : Place F) (N : ℕ+) : 0 < w.norm ((N : ℕ) : F) := by
  have hx : ((N : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 N.ne_zero
  rcases w with v | v
  · exact pow_pos (v.pos_iff.2 hx) _
  · exact FinitePlace.pos_iff.2 hx

private lemma log_abs_eq_lem_4 (w : Place F) (N : ℕ+) :
    Real.log (w.bound N) = |Real.log (w.norm ((N : ℕ) : F))| := by
  have ha := witt_subspace_ne_zero_lem_164 w N
  rw [Place.bound, abs_eq_max_neg, ← Real.log_inv]
  rcases le_total (w.norm ((N : ℕ) : F)) (w.norm ((N : ℕ) : F))⁻¹ with h | h
  · rw [max_eq_right h, max_eq_right (Real.log_le_log ha h)]
  · rw [max_eq_left h, max_eq_left (Real.log_le_log (inv_pos.2 ha) h)]

private lemma log_eq_of_inf_place_lem_8 (v : InfinitePlace F) (N : ℕ+) :
    Real.log (Place.norm (Sum.inl v : Place F) ((N : ℕ) : F)) = v.mult * Real.log (N : ℕ) := by
  simp only [Place.norm, InfinitePlace.map_natCast, Real.log_pow]

private lemma prime_spectrum_inf_place_fin_place_le_lem (v : FinitePlace F) (N : ℕ+) : Place.norm (Sum.inr v : Place F) ((N : ℕ) : F) ≤ 1 := by
  simp only [Place.norm]
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding]
  apply HeightOneSpectrum.adicAbv_natCast_le_one

private lemma inf_place_finrank_eq_of_sum_lem_8 (N : ℕ+) :
    ∑ v : InfinitePlace F, Real.log (Place.norm (Sum.inl v : Place F) ((N : ℕ) : F)) =
      finrank ℚ F * Real.log (N : ℕ) := by
  simp only [log_eq_of_inf_place_lem_8]
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]

theorem finrank_log_eq_of_sum_lem (N : ℕ+) :
    ∑ᶠ w : Place F, Real.log (w.bound N) = 2 * finrank ℚ F * Real.log (N : ℕ) := by
  have hx : ((N : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 N.ne_zero
  have hfin : {v : FinitePlace F | Place.norm (Sum.inr v : Place F) ((N : ℕ) : F) ≠ 1}.Finite :=
    (inf_place_fin_place_log_ne_zero_lem hx).preimage Sum.inr_injective.injOn
  have hsupp : (fun v : FinitePlace F => Real.log (Place.norm (Sum.inr v : Place F) ((N : ℕ) : F))).support.Finite :=
    hfin.subset fun v core_arithmetic_eq_lem_15176 h => core_arithmetic_eq_lem_15176 (by beta_reduce; rw [h, Real.log_one])
  have h_fin_place_log_eq_hyp_22 : (fun v : FinitePlace F => Real.log (Place.bound (Sum.inr v : Place F) N)).support.Finite :=
    hfin.subset fun v core_arithmetic_eq_lem_15176 h => core_arithmetic_eq_lem_15176 (by beta_reduce; rw [log_abs_eq_lem_4, h, Real.log_one, abs_zero])
  have mvpoly_poly_tot_deg_le_lem_206 := fin_place_log_eq_zero_of_sum_lem hx
  rw [fin_place_finite_of_inf_place_lem _ hsupp, inf_place_finrank_eq_of_sum_lem_8] at mvpoly_poly_tot_deg_le_lem_206
  have hinl : ∀ v : InfinitePlace F, Real.log (Place.bound (Sum.inl v : Place F) N) =
      Real.log (Place.norm (Sum.inl v : Place F) ((N : ℕ) : F)) := fun v => by
    rw [log_abs_eq_lem_4, abs_of_nonneg]
    rw [log_eq_of_inf_place_lem_8]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (Nat.one_le_cast.2 N.pos))
  have hinr : ∀ v : FinitePlace F, Real.log (Place.bound (Sum.inr v : Place F) N) =
      -Real.log (Place.norm (Sum.inr v : Place F) ((N : ℕ) : F)) := fun v => by
    rw [log_abs_eq_lem_4, abs_of_nonpos (Real.log_nonpos (witt_subspace_ne_zero_lem_164 _ N).le (prime_spectrum_inf_place_fin_place_le_lem v N))]
  rw [fin_place_finite_of_inf_place_lem _ h_fin_place_log_eq_hyp_22]
  simp only [hinl, hinr, inf_place_finrank_eq_of_sum_lem_8, finsum_neg_distrib]
  linarith
end Arithmetic2.CompleteVarieties.WittSubspaceNs188
