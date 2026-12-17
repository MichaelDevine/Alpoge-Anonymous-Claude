module

public import Proofs.Measure.MeasurableMeasureZmod7

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028.AuxNs647
variable {R : AuxNs6363}

theorem aux_lem_476 {q : ℕ × Nat.Primes → Prop} (h : ∀ᶠ p in R.filterComapDef, q p) :
    ∀ᶠ i in (R.U : Filter ℕ), ∃ P, q (i, P) := by
  by_contra none
  obtain ⟨p, hp, hp'⟩ := (h.and (R.tendsto_filter_lem_3.eventually (Ultrafilter.eventually_not.2 none))).exists
  exact hp' ⟨p.2, hp⟩

theorem aux_lem_8746 {σ : Type} [Fintype σ] (d d' : DecidableEq σ) {Z : σ → auxDef_6683} {E}
    (h : @AuxNs6363.aux_sym_7357 R σ _ d Z E) : @AuxNs6363.aux_sym_7357 R σ _ d' Z E :=
  Subsingleton.elim d d' ▸ h

theorem tendsto_log_lem :
    Tendsto (fun p : ℕ × Nat.Primes => Real.log ((p.2 : ℕ) ^ R.n : ℕ) / R.J p.1) R.filterComapDef (𝓝 0) := by
  have aux_sym_5952 := AuxNs6363.tendsto_filter_lem_9.comp R.tendsto_filter_lem_3
  have sq := (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp aux_sym_5952
  refine squeeze_zero' ?_ ?_ sq
  · filter_upwards [aux_sym_5952.eventually_ge_atTop 0] with p hp using div_nonneg (Real.log_natCast_nonneg _) hp
  · filter_upwards [aux_sym_5952.eventually_ge_atTop 1, AuxNs594.eventually_exp_le_lem (R := R)] with p hp hle
    have pos : (0 : ℝ) < ((p.2 : ℕ) ^ R.n : ℕ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
    refine div_le_div_of_nonneg_right ((Real.log_le_iff_le_exp pos).2 (le_trans ?_ hle)) (zero_le_one.trans hp)
    exact le_mul_of_one_le_left pos.le hp

theorem tendsto_nhds_lem_220 {D : ∀ p : ℕ × Nat.Primes, aux_sym_1797 → ZMod ((p.2 : ℕ) ^ R.n)} (l : ∀ᶠ p in R.filterComapDef, Loc (D p))
    (h : (fun p => aux_sym_297 fun ω => D p ω ≠ 0) =O[R.filterComapDef] fun p => 1 / R.J p.1) :
    Tendsto (fun p => aux_sym_1256.H (D p)) R.filterComapDef (𝓝 0) := by
  have small : Tendsto (fun p => aux_sym_297 fun ω => D p ω ≠ 0) R.filterComapDef (𝓝 0) :=
    h.trans_tendsto (tendsto_const_nhds.div_atTop (AuxNs6363.tendsto_filter_lem_9.comp R.tendsto_filter_lem_3))
  have binary := (Real.binEntropy_continuous.tendsto' 0 0 Real.binEntropy_zero).comp small
  have count : Tendsto (fun p => (aux_sym_297 fun ω => D p ω ≠ 0) * Real.log ((p.2 : ℕ) ^ R.n : ℕ)) R.filterComapDef (𝓝 0) :=
    (h.mul (isBigO_refl _ _)).trans_tendsto (tendsto_log_lem.congr fun p => (one_div_mul_eq_div _ _).symm)
  refine squeeze_zero' (.of_forall fun p => aux_sym_1256.aux_le_lem_8290 _) (l.mono fun p hp => ?_) (by simpa using binary.add count)
  simpa [ZMod.card] using aux_sym_1256.log_card_le_lem_33 hp 0

theorem tendsto_nhds_lem_218 {Z : Unit → auxDef_6683} {E E'} (h : R.aux_sym_7357 Z E) (h' : R.aux_sym_7357 Z E') :
    Tendsto (fun p => aux_sym_1256.H fun ω => E p () ω - E' p () ω) R.filterComapDef (𝓝 0) := by
  refine tendsto_nhds_lem_220 ((h.1.and h'.1).mono fun p hp => (hp.1.1.aux_sym_352 hp.2.1).comp fun c => c.1 () - c.2 ()) ?_
  refine AuxNs594.of_eventually_filter_lem_45 (h.2.add h'.2) (fun _ => AuxNs594.aux_sym_9130 _) (.of_forall fun p => ?_)
  refine le_trans (measureReal_mono fun ω hω => ?_) (measureReal_union_le _ _)
  by_contra agree
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_not] at agree
  exact hω (by rw [agree.1, agree.2, sub_self])

end aux_sym_4249.AuxNs1028.AuxNs647
