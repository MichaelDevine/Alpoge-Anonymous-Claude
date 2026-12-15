module

public import Proofs.ConvexMeasure.HeightsConvexMeasureEqPart2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights.TensorLiouvilleNs26
variable {R : ConvexMeasureNs2052}

theorem prime_lt_of_fin_place_lem {q : ℕ × Nat.Primes → Prop} (h : ∀ᶠ p in R.primeDef_32, q p) :
    ∀ᶠ i in (R.U : Filter ℕ), ∃ P, q (i, P) := by
  by_contra none
  obtain ⟨p, hp, hp'⟩ := (h.and (R.tendsto_eventually_lem_6.eventually (Ultrafilter.eventually_not.2 none))).exists
  exact hp' ⟨p.2, hp⟩

theorem tensor_liouville_prop_lem_70 {σ : Type} [Fintype σ] (d d' : DecidableEq σ) {Z : σ → convexMeasureDef_416} {E}
    (h : @ConvexMeasureNs2052.ConvexMeasureNs1482 R σ _ d Z E) : @ConvexMeasureNs2052.ConvexMeasureNs1482 R σ _ d' Z E :=
  Subsingleton.elim d d' ▸ h

theorem tendsto_log_prime_eq_lem_2 :
    Tendsto (fun p : ℕ × Nat.Primes => Real.log ((p.2 : ℕ) ^ R.n : ℕ) / R.J p.1) R.primeDef_32 (𝓝 0) := by
  have matrix_eq_zero_lem_168 := ConvexMeasureNs2052.tendsto_abs_eventually_lem_2.comp R.tendsto_eventually_lem_6
  have sq := (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp matrix_eq_zero_lem_168
  refine squeeze_zero' ?_ ?_ sq
  · filter_upwards [matrix_eq_zero_lem_168.eventually_ge_atTop 0] with p hp using div_nonneg (Real.log_natCast_nonneg _) hp
  · filter_upwards [matrix_eq_zero_lem_168.eventually_ge_atTop 1, ConvexMeasureIndexNs.exp_eventually_lem_14 (R := R)] with p hp hle
    have pos : (0 : ℝ) < ((p.2 : ℕ) ^ R.n : ℕ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
    refine div_le_div_of_nonneg_right ((Real.log_le_iff_le_exp pos).2 (le_trans ?_ hle)) (zero_le_one.trans hp)
    exact le_mul_of_one_le_left pos.le hp

theorem tendsto_eq_of_prime_zmod_lem {D : ∀ p : ℕ × Nat.Primes, towerBound → ZMod ((p.2 : ℕ) ^ R.n)} (l : ∀ᶠ p in R.primeDef_32, Loc (D p))
    (h : (fun p => card_abs_prod_le_lem fun ω => D p ω ≠ 0) =O[R.primeDef_32] fun p => 1 / R.J p.1) :
    Tendsto (fun p => MatrixLinearNs370.H (D p)) R.primeDef_32 (𝓝 0) := by
  have small : Tendsto (fun p => card_abs_prod_le_lem fun ω => D p ω ≠ 0) R.primeDef_32 (𝓝 0) :=
    h.trans_tendsto (tendsto_const_nhds.div_atTop (ConvexMeasureNs2052.tendsto_abs_eventually_lem_2.comp R.tendsto_eventually_lem_6))
  have binary := (Real.binEntropy_continuous.tendsto' 0 0 Real.binEntropy_zero).comp small
  have count : Tendsto (fun p => (card_abs_prod_le_lem fun ω => D p ω ≠ 0) * Real.log ((p.2 : ℕ) ^ R.n : ℕ)) R.primeDef_32 (𝓝 0) :=
    (h.mul (isBigO_refl _ _)).trans_tendsto (tendsto_log_prime_eq_lem_2.congr fun p => (one_div_mul_eq_div _ _).symm)
  refine squeeze_zero' (.of_forall fun p => MatrixLinearNs370.log_le_lem_1278 _) (l.mono fun p hp => ?_) (by simpa using binary.add count)
  simpa [ZMod.card] using MatrixLinearNs370.log_card_ne_lem_2 hp 0

theorem tendsto_eq_lem_440 {Z : Unit → convexMeasureDef_416} {E E'} (h : R.ConvexMeasureNs1482 Z E) (h' : R.ConvexMeasureNs1482 Z E') :
    Tendsto (fun p => MatrixLinearNs370.H fun ω => E p () ω - E' p () ω) R.primeDef_32 (𝓝 0) := by
  refine tendsto_eq_of_prime_zmod_lem ((h.1.and h'.1).mono fun p hp => (hp.1.1.mvpoly_poly_eq_lem_28 hp.2.1).comp fun c => c.1 () - c.2 ()) ?_
  refine ConvexMeasureIndexNs.convex_measure_eq_lem_7324 (h.2.add h'.2) (fun _ => ConvexMeasureIndexNs.convex_measure_le_lem_3616 _) (.of_forall fun p => ?_)
  refine le_trans (measureReal_mono fun ω hω => ?_) (measureReal_union_le _ _)
  by_contra agree
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_not] at agree
  exact hω (by rw [agree.1, agree.2, sub_self])

end PlacedTensorLiouville.Heights.TensorLiouvilleNs26
