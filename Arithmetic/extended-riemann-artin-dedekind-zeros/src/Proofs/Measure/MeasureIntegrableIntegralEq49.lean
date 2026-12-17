module

public import Proofs.Measure.MeasureIntegrableIntegral103
public import Proofs.Measure.MeasureIntegrableIntegralLe61

@[expose] public section

namespace aux_sym_9833

open Real MeasureTheory Filter Topology Set

theorem prime_sum_eq_lem_2 (f : ℕ → ℝ) :
    ∑' p : Nat.Primes, f p = ∑' n : ℕ, if n.Prime then f n else 0 := by
  rw [show (∑' n : ℕ, if n.Prime then f n else 0) = ∑' n : ℕ, {p : ℕ | p.Prime}.indicator f n from
    tsum_congr fun n => by simp [Set.indicator_apply]]
  exact tsum_subtype {p : ℕ | p.Prime} f

theorem integral_log_lem_5 {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) {x x' : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x') :
    ∫ v in Ioi (Real.log x), (auxDef_4552 (Real.log x) v - auxDef_4552 (Real.log x') v) *
        primeLogFinsetDef a (rexp v) =
      ∑' p : Nat.Primes, a p * Real.log p *
        (integralDef_11 (x / p) / x - integralDef_11 (x' / p) / x') := by
  have hx0 : 0 < x := by linarith
  have ht : 0 ≤ Real.log x := Real.log_nonneg hx
  have h_step_36891 : Real.log x ≤ Real.log x' := Real.log_le_log hx0 hxx
  set t := Real.log x with h_step_26333
  set t' := Real.log x' with h_step_52372
  set F : ℕ → ℝ → ℝ := fun n v => if n.Prime then a n * Real.log n *
    (max (v - Real.log n) 0 * auxDef_4552 t v - max (v - Real.log n) 0 * auxDef_4552 t' v) else 0
    with hF
  have hint : ∀ n, Integrable (F n) (volume.restrict (Ioi t)) := by
    intro n
    by_cases hn : n.Prime
    · simp only [hF, hn, ↓reduceIte]
      exact ((integrable_lem_29 _ t ht).sub
        (integrable_lem_29 _ t' ht)).const_mul _
    · simp only [hF, hn, ↓reduceIte]
      exact integrable_zero _ _ _
  have aux_sym_1515 : ∀ n, ∫ v in Ioi t, F n v = if n.Prime then a n * Real.log n *
      (integralDef_11 (x / n) / x - integralDef_11 (x' / n) / x') else 0 := by
    intro n
    by_cases hn : n.Prime
    · simp only [hF, hn, ↓reduceIte]
      have aux_sym_1930 : (0 : ℝ) < n := by exact_mod_cast hn.pos
      rw [integral_const_mul, integral_sub (integrable_lem_29 _ t ht)
        (integrable_lem_29 _ t' ht), ← integral_log_lem_4 hx0 aux_sym_1930
        le_rfl, ← integral_log_lem_4 (hx0.trans_le hxx) aux_sym_1930 h_step_36891]
    · simp [hF, hn]
  have aux_sym_2555 : ∀ n v, 0 ≤ F n v := by
    intro n v
    simp only [hF]
    split_ifs with hn
    · refine mul_nonneg (mul_nonneg (ha n) (Real.log_natCast_nonneg n)) ?_
      rw [← mul_sub]
      exact mul_nonneg (le_max_right _ _) (aux_le_lem_10273 h_step_36891 v).1
    · exact le_rfl
  have hW : IntegrableOn (fun v => (auxDef_4552 t v - auxDef_4552 t' v) *
      primeLogFinsetDef a (rexp v)) (Ioi t) :=
    integrable_log_of_continuous_lem_2 hx hxx (continuous_exp_lem_5 a)
      (exp_le_lem_91 ha)
      (fun v => (exp_le_lem_358 ha' v).trans (exp_log_le_lem_16 v))
  have aux_sym_11019 : ∀ N v, ∑ n ∈ Finset.range N, F n v ≤
      (auxDef_4552 t v - auxDef_4552 t' v) * primeLogFinsetDef a (rexp v) := by
    intro N v
    obtain ⟨K, hK⟩ := exists_nat_gt (rexp v)
    have hK' : rexp v < (max K N : ℕ) + 1 := by
      have : (K : ℝ) ≤ (max K N : ℕ) := by exact_mod_cast le_max_left K N
      linarith
    rw [exp_log_eq_lem_8 a hK', Finset.mul_sum]
    have hsub : (Finset.range N).filter Nat.Prime ⊆ primeFinsetDef_19 (max K N) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_range] at hn
      simp only [primeFinsetDef_19, Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨hn.2.pos, (hn.1.le.trans (le_max_right K N))⟩, hn.2⟩
    calc ∑ n ∈ Finset.range N, F n v
        = ∑ n ∈ (Finset.range N).filter Nat.Prime, (auxDef_4552 t v - auxDef_4552 t' v) *
            (a n * Real.log n * max (v - Real.log n) 0) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun n _ => ?_
          simp only [hF]
          split_ifs
          · ring
          · rfl
      _ ≤ ∑ n ∈ primeFinsetDef_19 (max K N), (auxDef_4552 t v - auxDef_4552 t' v) *
            (a n * Real.log n * max (v - Real.log n) 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ =>
            mul_nonneg (aux_le_lem_10273 h_step_36891 v).1
              (mul_nonneg (mul_nonneg (ha n) (Real.log_natCast_nonneg n)) (le_max_right _ _))
  have h_step_1239 : Summable fun n => ∫ v in Ioi t, F n v := by
    refine summable_of_sum_range_le (c := ∫ v in Ioi t, (auxDef_4552 t v - auxDef_4552 t' v) *
      primeLogFinsetDef a (rexp v)) (fun n => setIntegral_nonneg measurableSet_Ioi
        fun v _ => aux_sym_2555 n v) fun N => ?_
    rw [← integral_finsetSum _ fun n _ => hint n]
    exact setIntegral_mono_on (integrable_finsetSum _ fun n _ => hint n) hW measurableSet_Ioi
      fun v _ => aux_sym_11019 N v
  have hnorm : ∀ n, ∫ v, ‖F n v‖ ∂(volume.restrict (Ioi t)) = ∫ v in Ioi t, F n v := fun n =>
    integral_congr_ae (Eventually.of_forall fun v => Real.norm_of_nonneg (aux_sym_2555 n v))
  have hsum : Summable fun n => ∫ v, ‖F n v‖ ∂(volume.restrict (Ioi t)) := by
    simp_rw [hnorm]
    exact h_step_1239
  have hex := integral_tsum_of_summable_integral_norm hint hsum
  have aux_sym_2202 : ∀ v, ∑' n, F n v =
      (auxDef_4552 t v - auxDef_4552 t' v) * primeLogFinsetDef a (rexp v) := by
    intro v
    obtain ⟨N, hN⟩ := exists_nat_gt (rexp v)
    have hz : ∀ n ∉ Finset.Ioc 0 N, F n v = 0 := by
      intro n hn
      simp only [hF]
      split_ifs with hp
      · have hn1 : N < n := by
          simp only [Finset.mem_Ioc, not_and, not_le] at hn
          exact hn hp.pos
        have hlt : v < Real.log n := by
          rw [Real.lt_log_iff_exp_lt (by exact_mod_cast hp.pos)]
          have h1 : (N : ℝ) < n := by exact_mod_cast hn1
          linarith
        rw [max_eq_right (by linarith)]
        ring
      · rfl
    rw [tsum_eq_sum hz, exp_log_eq_lem_8 a (N := N) (by linarith), Finset.mul_sum,
      primeFinsetDef_19, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [hF]
    split_ifs
    · ring
    · ring
  calc ∫ v in Ioi t, (auxDef_4552 t v - auxDef_4552 t' v) * primeLogFinsetDef a (rexp v)
      = ∫ v in Ioi t, ∑' n, F n v := by simp_rw [aux_sym_2202]
    _ = ∑' n, ∫ v in Ioi t, F n v := hex.symm
    _ = ∑' n : ℕ, if n.Prime then a n * Real.log n *
          (integralDef_11 (x / n) / x - integralDef_11 (x' / n) / x') else 0 :=
        tsum_congr aux_sym_1515
    _ = _ := (prime_sum_eq_lem_2 fun n => a n * Real.log n *
          (integralDef_11 (x / n) / x - integralDef_11 (x' / n) / x')).symm

theorem log_sum_lem_8 {a : ℕ → ℝ} {α : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1) {x x' : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x') :
    auxDef_5374 a α (Real.log x') - auxDef_5374 a α (Real.log x) =
      (∑' p : Nat.Primes, a p * Real.log p *
          (integralDef_11 (x / p) / x - integralDef_11 (x' / p) / x')) -
        4 * α * Real.log (x' / x) := by
  have hx0 : 0 < x := by linarith
  have ht : 0 ≤ Real.log x := Real.log_nonneg hx
  have h_step_36891 : Real.log x ≤ Real.log x' := Real.log_le_log hx0 hxx
  have h_step_15177 : Continuous fun v => primeLogFinsetDef a (rexp v) * rexp (-v) :=
    (continuous_exp_lem_5 a).mul (continuous_exp.comp continuous_neg)
  have h_step_28942 : ∀ v, |primeLogFinsetDef a (rexp v) * rexp (-v)| ≤ 2 := fun v => by
    simpa using exp_le_lem_253 ha ha' le_rfl zero_le_one v
  have aux_sym_8671 : IntegrableOn (fun v => primeLogFinsetDef a (rexp v) * rexp (-v) *
      (auxDef_7455 (Real.log x) v - auxDef_7455 (Real.log x') v)) (Ioi 0) :=
    ((integrable_of_continuous_lem_3 h_step_15177 h_step_28942 (Real.log x') 0).sub
      (integrable_of_continuous_lem_3 h_step_15177 h_step_28942 (Real.log x) 0)).congr_fun
      (fun v _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have aux_sym_10340 : IntegrableOn (fun v => α * (auxDef_7455 (Real.log x) v - auxDef_7455 (Real.log x') v))
      (Ioi 0) :=
    ((integrable_of_continuous_lem_3 (continuous_const (y := α)) (M := |α|)
      (fun _ => le_rfl) (Real.log x') 0).sub (integrable_of_continuous_lem_3
        (continuous_const (y := α)) (M := |α|) (fun _ => le_rfl) (Real.log x) 0)).congr_fun
      (fun v _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have aux_sym_6647 : ∫ v in Ioi 0, primeLogFinsetDef a (rexp v) * rexp (-v) *
      (auxDef_7455 (Real.log x) v - auxDef_7455 (Real.log x') v) =
      ∫ v in Ioi (Real.log x), (auxDef_4552 (Real.log x) v - auxDef_4552 (Real.log x') v) *
        primeLogFinsetDef a (rexp v) := by
    rw [← Ioc_union_Ioi_eq_Ioi ht, setIntegral_union
      (Ioc_disjoint_Ioi_same (a := (0 : ℝ)) (b := Real.log x)) measurableSet_Ioi
      (aux_sym_8671.mono_set (Ioc_union_Ioi_eq_Ioi ht ▸ subset_union_left))
      (aux_sym_8671.mono_set (Ioc_union_Ioi_eq_Ioi ht ▸ subset_union_right))]
    have hI : ∫ v in Ioc 0 (Real.log x), primeLogFinsetDef a (rexp v) * rexp (-v) *
        (auxDef_7455 (Real.log x) v - auxDef_7455 (Real.log x') v) = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioc fun v aux_sym_6589 => by
        rw [aux_eq_zero_lem_1014 aux_sym_6589.2, aux_eq_zero_lem_1014 (aux_sym_6589.2.trans h_step_36891), sub_zero, mul_zero]]
      exact integral_zero _ _
    rw [hI, zero_add]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    simp only [auxDef_4552]
    ring
  unfold auxDef_5374
  rw [integral_of_deriv_continuous_lem (aux_lem_14991 ha ha' hα hα')
    (deriv_exp_lem_3 a α) (continuous_exp_lem_6 a α)
    (exp_le_lem_253 ha ha' hα hα') ht h_step_36891]
  have hsplit : ∫ v in Ioi 0, (primeLogFinsetDef a (rexp v) * rexp (-v) - α) *
      (auxDef_7455 (Real.log x) v - auxDef_7455 (Real.log x') v) =
      (∫ v in Ioi 0, primeLogFinsetDef a (rexp v) * rexp (-v) *
        (auxDef_7455 (Real.log x) v - auxDef_7455 (Real.log x') v)) -
      ∫ v in Ioi 0, α * (auxDef_7455 (Real.log x) v - auxDef_7455 (Real.log x') v) := by
    rw [← integral_sub aux_sym_8671 aux_sym_10340]
    congr 1
    funext v
    ring
  rw [hsplit, integral_const_mul, integral_eq_lem_71 ht h_step_36891, aux_sym_6647,
    integral_log_lem_5 ha ha' hx hxx, Real.log_div (by linarith) hx0.ne']
  ring

end aux_sym_9833
