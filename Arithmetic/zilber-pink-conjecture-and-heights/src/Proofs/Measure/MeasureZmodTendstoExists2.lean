module
public import Proofs.Measure.MeasurableMeasureZmod38

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028.AuxNs647
variable {R : AuxNs6363}

theorem aux_lem_476 {q : ℕ × Nat.Primes → Prop} (h : ∀ᶠ p in R.filterComapDef, q p) :
    ∀ᶠ i in (R.U : Filter ℕ), ∃ P, q (i, P) := by
  by_contra aux_sym_8036
  obtain ⟨p, hp, hq⟩ :=
    ((R.tendsto_filter_lem_3.eventually (Ultrafilter.eventually_not.2 aux_sym_8036)).and h).exists
  exact hp ⟨p.2, hq⟩

theorem aux_lem_8746 {σ : Type} [Fintype σ] (d d' : DecidableEq σ) {Z : σ → auxDef_6683} {E}
    (h : @AuxNs6363.aux_sym_7357 R σ _ d Z E) : @AuxNs6363.aux_sym_7357 R σ _ d' Z E := by
  obtain rfl := Subsingleton.elim d d'
  exact h

theorem tendsto_log_lem :
    Tendsto (fun p : ℕ × Nat.Primes => Real.log ((p.2 : ℕ) ^ R.n : ℕ) / R.J p.1) R.filterComapDef (𝓝 0) := by
  have aux_sym_5952 := AuxNs6363.tendsto_filter_lem_9 (R := R)
  have h_step_3053 : Tendsto (fun i => R.n * (Real.log (2 * R.J i ^ 10) / R.J i))
      (R.U : Filter ℕ) (𝓝 0) := by
    have hl := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp aux_sym_5952
    have h2 : Tendsto (fun i => Real.log 2 / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
      tendsto_const_nhds.div_atTop aux_sym_5952
    refine Tendsto.congr' ?_ (by simpa using (h2.add (hl.const_mul 10)).const_mul (R.n : ℝ))
    filter_upwards [aux_sym_5952.eventually_gt_atTop 0] with i hi
    rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow]
    push_cast
    ring
  have hmem : ∀ᶠ p in R.filterComapDef, (p.2 : ℕ) ∈ R.aux_sym_3054 p.1 :=
    R.prime_eventually_iff_lem.2 (R.eventually_mem_lem_5.mono fun _ hp _ => hp)
  refine squeeze_zero' ?_ ?_ (h_step_3053.comp R.tendsto_filter_lem_3)
  · filter_upwards [R.tendsto_filter_lem_3.eventually (aux_sym_5952.eventually_gt_atTop 0)] with p hp
    exact div_nonneg (Real.log_natCast_nonneg _) hp.le
  · filter_upwards [hmem, R.tendsto_filter_lem_3.eventually (aux_sym_5952.eventually_ge_atTop 1)] with p hp h1
    have hP := (R.aux_lem_5941 hp h1).2.2.1
    have hpos : (0 : ℝ) < (p.2 : ℕ) := by exact_mod_cast p.2.2.pos
    simp only [Function.comp_apply]
    rw [Nat.cast_pow, Real.log_pow, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Real.log_le_log hpos hP) (by linarith)) (Nat.cast_nonneg _)

theorem tendsto_nhds_lem_220 {D : ∀ p : ℕ × Nat.Primes, aux_sym_1797 → ZMod ((p.2 : ℕ) ^ R.n)} (l : ∀ᶠ p in R.filterComapDef, Loc (D p))
    (h : (fun p => aux_sym_297 fun ω => D p ω ≠ 0) =O[R.filterComapDef] fun p => 1 / R.J p.1) :
    Tendsto (fun p => aux_sym_1256.H (D p)) R.filterComapDef (𝓝 0) := by
  have h_step_35628 : Tendsto (fun p : ℕ × Nat.Primes => 1 / R.J p.1) R.filterComapDef (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp ((AuxNs6363.tendsto_filter_lem_9 (R := R)).comp R.tendsto_filter_lem_3)
  have hε : Tendsto (fun p => aux_sym_297 fun ω => D p ω ≠ 0) R.filterComapDef (𝓝 0) := h.trans_tendsto h_step_35628
  have aux_sym_5417 : Tendsto (fun p => (aux_sym_297 fun ω => D p ω ≠ 0) * Real.log (((p.2 : ℕ) ^ R.n : ℕ) : ℝ))
      R.filterComapDef (𝓝 0) := by
    refine (h.mul (isBigO_refl
      (fun p : ℕ × Nat.Primes => Real.log (((p.2 : ℕ) ^ R.n : ℕ) : ℝ)) _)).trans_tendsto ?_
    exact (tendsto_log_lem (R := R)).congr fun p => by ring
  have hsum := ((Real.binEntropy_continuous.tendsto 0).comp hε).add aux_sym_5417
  rw [Real.binEntropy_zero, zero_add] at hsum
  refine squeeze_zero' (Eventually.of_forall fun p => aux_sym_1256.aux_le_lem_8290 _) ?_ hsum
  filter_upwards [l] with p hp
  have hF := aux_sym_1256.log_card_le_lem_33 hp 0
  rw [ZMod.card] at hF
  exact hF

theorem tendsto_nhds_lem_218 {Z : Unit → auxDef_6683} {E E'} (h : R.aux_sym_7357 Z E) (h' : R.aux_sym_7357 Z E') :
    Tendsto (fun p => aux_sym_1256.H fun ω => E p () ω - E' p () ω) R.filterComapDef (𝓝 0) := by
  refine tendsto_nhds_lem_220 ?_ ?_
  · filter_upwards [h.1, h'.1] with p hp hp'
    exact (hp.1.aux_sym_352 hp'.1).comp fun x => x.1 () - x.2 ()
  refine (isBigO_of_le _ fun p => ?_).trans (h.2.add h'.2)
  have hle : (aux_sym_297 fun ω => E p () ω - E' p () ω ≠ 0) ≤
      (aux_sym_297 fun ω => ∃ α, E p α ω ≠ (Z α p.1 ω : ZMod _)) +
        aux_sym_297 fun ω => ∃ α, E' p α ω ≠ (Z α p.1 ω : ZMod _) := by
    refine (measureReal_mono fun ω (hω : E p () ω - E' p () ω ≠ 0) => ?_).trans
      (measureReal_union_le _ _)
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_not] at hn
    exact hω (by rw [hn.1 (), hn.2 (), sub_self])
  have h0 : ∀ A : aux_sym_1797 → Prop, 0 ≤ aux_sym_297 A := fun _ => measureReal_nonneg
  rw [Real.norm_of_nonneg (h0 _), Real.norm_of_nonneg (add_nonneg (h0 _) (h0 _))]
  exact hle

end aux_sym_4249.AuxNs1028.AuxNs647
