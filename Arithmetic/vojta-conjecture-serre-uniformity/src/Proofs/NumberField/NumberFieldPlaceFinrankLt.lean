module
public import Proofs.NumberField.NumberFieldPlaceNormEq3

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs1230
open NumberField Module aux_sym_5167.AuxNs416

variable {F : Type} [Field F] [NumberField F]

private lemma norm_lt_lem_19 (w : aux_sym_9762 F) (N : ℕ+) : 0 < w.norm ((N : ℕ) : F) := by
  have hx : ((N : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 N.ne_zero
  rcases w with v | v
  · exact pow_pos (v.pos_iff.2 hx) _
  · exact FinitePlace.pos_iff.2 hx

private lemma norm_log_eq_lem_2 (w : aux_sym_9762 F) (N : ℕ+) :
    Real.log (w.bound N) = |Real.log (w.norm ((N : ℕ) : F))| := by
  have ha := norm_lt_lem_19 w N
  rw [aux_sym_9762.bound, abs_eq_max_neg, ← Real.log_inv]
  rcases le_total (w.norm ((N : ℕ) : F)) (w.norm ((N : ℕ) : F))⁻¹ with h | h
  · rw [max_eq_right h, max_eq_right (Real.log_le_log ha h)]
  · rw [max_eq_left h, max_eq_left (Real.log_le_log (inv_pos.2 ha) h)]

private lemma norm_log_eq_of_place_lem (v : InfinitePlace F) (N : ℕ+) :
    Real.log (aux_sym_9762.norm (Sum.inl v : aux_sym_9762 F) ((N : ℕ) : F)) = v.mult * Real.log (N : ℕ) := by
  simp only [aux_sym_9762.norm, InfinitePlace.map_natCast, Real.log_pow]

private lemma norm_le_of_place_lem (v : FinitePlace F) (N : ℕ+) : aux_sym_9762.norm (Sum.inr v : aux_sym_9762 F) ((N : ℕ) : F) ≤ 1 := by
  simp only [aux_sym_9762.norm]
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding]
  apply HeightOneSpectrum.adicAbv_natCast_le_one

private lemma place_finrank_lem_12 (N : ℕ+) :
    ∑ v : InfinitePlace F, Real.log (aux_sym_9762.norm (Sum.inl v : aux_sym_9762 F) ((N : ℕ) : F)) =
      finrank ℚ F * Real.log (N : ℕ) := by
  simp only [norm_log_eq_of_place_lem]
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]

theorem finrank_log_eq_lem_7 (N : ℕ+) :
    ∑ᶠ w : aux_sym_9762 F, Real.log (w.bound N) = 2 * finrank ℚ F * Real.log (N : ℕ) := by
  have hx : ((N : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 N.ne_zero
  have hfin : {v : FinitePlace F | aux_sym_9762.norm (Sum.inr v : aux_sym_9762 F) ((N : ℕ) : F) ≠ 1}.Finite :=
    (norm_ne_lem hx).preimage Sum.inr_injective.injOn
  have hsupp : (fun v : FinitePlace F => Real.log (aux_sym_9762.norm (Sum.inr v : aux_sym_9762 F) ((N : ℕ) : F))).support.Finite :=
    hfin.subset fun v aux_sym_6589 h => aux_sym_6589 (by beta_reduce; rw [h, Real.log_one])
  have h_step_42810 : (fun v : FinitePlace F => Real.log (aux_sym_9762.bound (Sum.inr v : aux_sym_9762 F) N)).support.Finite :=
    hfin.subset fun v aux_sym_6589 h => aux_sym_6589 (by beta_reduce; rw [norm_log_eq_lem_2, h, Real.log_one, abs_zero])
  have aux_sym_8200 := norm_log_eq_zero_lem hx
  rw [place_sum_eq_lem _ hsupp, place_finrank_lem_12] at aux_sym_8200
  have hinl : ∀ v : InfinitePlace F, Real.log (aux_sym_9762.bound (Sum.inl v : aux_sym_9762 F) N) =
      Real.log (aux_sym_9762.norm (Sum.inl v : aux_sym_9762 F) ((N : ℕ) : F)) := fun v => by
    rw [norm_log_eq_lem_2, abs_of_nonneg]
    rw [norm_log_eq_of_place_lem]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (Nat.one_le_cast.2 N.pos))
  have hinr : ∀ v : FinitePlace F, Real.log (aux_sym_9762.bound (Sum.inr v : aux_sym_9762 F) N) =
      -Real.log (aux_sym_9762.norm (Sum.inr v : aux_sym_9762 F) ((N : ℕ) : F)) := fun v => by
    rw [norm_log_eq_lem_2, abs_of_nonpos (Real.log_nonpos (norm_lt_lem_19 _ N).le (norm_le_of_place_lem v N))]
  rw [place_sum_eq_lem _ h_step_42810]
  simp only [hinl, hinr, place_finrank_lem_12, finsum_neg_distrib]
  linarith
end aux_sym_5167.AuxNs416.AuxNs1230
