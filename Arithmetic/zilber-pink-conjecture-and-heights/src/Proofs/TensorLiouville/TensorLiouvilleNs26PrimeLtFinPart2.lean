module
public import Proofs.ConvexMeasure.HeightsConvexMeasureEqPart5

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights.TensorLiouvilleNs26
variable {R : ConvexMeasureNs2052}

theorem prime_lt_of_fin_place_lem {q : ℕ × Nat.Primes → Prop} (h : ∀ᶠ p in R.primeDef_32, q p) :
    ∀ᶠ i in (R.U : Filter ℕ), ∃ P, q (i, P) := by
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨p, hp, hq⟩ :=
    ((R.tendsto_eventually_lem_6.eventually (Ultrafilter.eventually_not.2 coeff_ne_zero_of_val_lem)).and h).exists
  exact hp ⟨p.2, hq⟩

theorem tensor_liouville_prop_lem_70 {σ : Type} [Fintype σ] (d d' : DecidableEq σ) {Z : σ → convexMeasureDef_416} {E}
    (h : @ConvexMeasureNs2052.ConvexMeasureNs1482 R σ _ d Z E) : @ConvexMeasureNs2052.ConvexMeasureNs1482 R σ _ d' Z E := by
  obtain rfl := Subsingleton.elim d d'
  exact h

theorem tendsto_log_prime_eq_lem_2 :
    Tendsto (fun p : ℕ × Nat.Primes => Real.log ((p.2 : ℕ) ^ R.n : ℕ) / R.J p.1) R.primeDef_32 (𝓝 0) := by
  have matrix_eq_zero_lem_168 := ConvexMeasureNs2052.tendsto_abs_eventually_lem_2 (R := R)
  have h_le_hyp_860 : Tendsto (fun i => R.n * (Real.log (2 * R.J i ^ 10) / R.J i))
      (R.U : Filter ℕ) (𝓝 0) := by
    have hl := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp matrix_eq_zero_lem_168
    have h2 : Tendsto (fun i => Real.log 2 / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
      tendsto_const_nhds.div_atTop matrix_eq_zero_lem_168
    refine Tendsto.congr' ?_ (by simpa using (h2.add (hl.const_mul 10)).const_mul (R.n : ℝ))
    filter_upwards [matrix_eq_zero_lem_168.eventually_gt_atTop 0] with i hi
    rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow]
    push_cast
    ring
  have hmem : ∀ᶠ p in R.primeDef_32, (p.2 : ℕ) ∈ R.coreArithmeticDef_804 p.1 :=
    R.prime_prop_lem_14.2 (R.prime_eventually_lem_12.mono fun _ hp _ => hp)
  refine squeeze_zero' ?_ ?_ (h_le_hyp_860.comp R.tendsto_eventually_lem_6)
  · filter_upwards [R.tendsto_eventually_lem_6.eventually (matrix_eq_zero_lem_168.eventually_gt_atTop 0)] with p hp
    exact div_nonneg (Real.log_natCast_nonneg _) hp.le
  · filter_upwards [hmem, R.tendsto_eventually_lem_6.eventually (matrix_eq_zero_lem_168.eventually_ge_atTop 1)] with p hp h1
    have hP := (R.matrix_linear_mem_lem_464 hp h1).2.2.1
    have hpos : (0 : ℝ) < (p.2 : ℕ) := by exact_mod_cast p.2.2.pos
    simp only [Function.comp_apply]
    rw [Nat.cast_pow, Real.log_pow, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Real.log_le_log hpos hP) (by linarith)) (Nat.cast_nonneg _)

theorem tendsto_eq_of_prime_zmod_lem {D : ∀ p : ℕ × Nat.Primes, towerBound → ZMod ((p.2 : ℕ) ^ R.n)} (l : ∀ᶠ p in R.primeDef_32, Loc (D p))
    (h : (fun p => card_abs_prod_le_lem fun ω => D p ω ≠ 0) =O[R.primeDef_32] fun p => 1 / R.J p.1) :
    Tendsto (fun p => MatrixLinearNs370.H (D p)) R.primeDef_32 (𝓝 0) := by
  have h_lt_hyp_1466 : Tendsto (fun p : ℕ × Nat.Primes => 1 / R.J p.1) R.primeDef_32 (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp ((ConvexMeasureNs2052.tendsto_abs_eventually_lem_2 (R := R)).comp R.tendsto_eventually_lem_6)
  have hε : Tendsto (fun p => card_abs_prod_le_lem fun ω => D p ω ≠ 0) R.primeDef_32 (𝓝 0) := h.trans_tendsto h_lt_hyp_1466
  have diff_on_diff_exists_lem_8 : Tendsto (fun p => (card_abs_prod_le_lem fun ω => D p ω ≠ 0) * Real.log (((p.2 : ℕ) ^ R.n : ℕ) : ℝ))
      R.primeDef_32 (𝓝 0) := by
    refine (h.mul (isBigO_refl
      (fun p : ℕ × Nat.Primes => Real.log (((p.2 : ℕ) ^ R.n : ℕ) : ℝ)) _)).trans_tendsto ?_
    exact (tendsto_log_prime_eq_lem_2 (R := R)).congr fun p => by ring
  have hsum := ((Real.binEntropy_continuous.tendsto 0).comp hε).add diff_on_diff_exists_lem_8
  rw [Real.binEntropy_zero, zero_add] at hsum
  refine squeeze_zero' (Eventually.of_forall fun p => MatrixLinearNs370.log_le_lem_1278 _) ?_ hsum
  filter_upwards [l] with p hp
  have hF := MatrixLinearNs370.log_card_ne_lem_2 hp 0
  rw [ZMod.card] at hF
  exact hF

theorem tendsto_eq_lem_440 {Z : Unit → convexMeasureDef_416} {E E'} (h : R.ConvexMeasureNs1482 Z E) (h' : R.ConvexMeasureNs1482 Z E') :
    Tendsto (fun p => MatrixLinearNs370.H fun ω => E p () ω - E' p () ω) R.primeDef_32 (𝓝 0) := by
  refine tendsto_eq_of_prime_zmod_lem ?_ ?_
  · filter_upwards [h.1, h'.1] with p hp hp'
    exact (hp.1.mvpoly_poly_eq_lem_28 hp'.1).comp fun x => x.1 () - x.2 ()
  refine (isBigO_of_le _ fun p => ?_).trans (h.2.add h'.2)
  have hle : (card_abs_prod_le_lem fun ω => E p () ω - E' p () ω ≠ 0) ≤
      (card_abs_prod_le_lem fun ω => ∃ α, E p α ω ≠ (Z α p.1 ω : ZMod _)) +
        card_abs_prod_le_lem fun ω => ∃ α, E' p α ω ≠ (Z α p.1 ω : ZMod _) := by
    refine (measureReal_mono fun ω (hω : E p () ω - E' p () ω ≠ 0) => ?_).trans
      (measureReal_union_le _ _)
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_not] at hn
    exact hω (by rw [hn.1 (), hn.2 (), sub_self])
  have h0 : ∀ A : towerBound → Prop, 0 ≤ card_abs_prod_le_lem A := fun _ => measureReal_nonneg
  rw [Real.norm_of_nonneg (h0 _), Real.norm_of_nonneg (add_nonneg (h0 _) (h0 _))]
  exact hle

end PlacedTensorLiouville.Heights.TensorLiouvilleNs26
