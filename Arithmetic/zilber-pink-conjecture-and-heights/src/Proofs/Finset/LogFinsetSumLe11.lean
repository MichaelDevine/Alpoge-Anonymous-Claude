module

public import Proofs.General.LogLe74

@[expose] public section

noncomputable section
namespace aux_sym_9833.AuxNs263
open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_10020

variable {A : aux_sym_279} (d : AuxNs273 A)

theorem aux_le_lem_4843 (k : ℕ) : (k : ℝ) ≤ (k : ℝ) ^ 3 := by
  rcases Nat.eq_zero_or_pos k with h | h
  · simp [h]
  · have : (1 : ℝ) ≤ k := by exact_mod_cast h
    have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ this
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ k)
    nlinarith

theorem log_le_lem_568 (a b : ℕ) : 0 ≤ Real.log (2 * ((a : ℝ) * b)) := by
  have h : (2 * ((a : ℝ) * b)) = ((2 * a * b : ℕ) : ℝ) := by push_cast; ring
  rw [h]; exact Real.log_natCast_nonneg _

theorem log_le_lem_792 (H a b : ℕ) : 0 ≤ Real.log (2 * (H : ℝ) * ((a : ℝ) * b)) := by
  have h : (2 * (H : ℝ) * ((a : ℝ) * b)) = ((2 * H * a * b : ℕ) : ℝ) := by push_cast; ring
  rw [h]; exact Real.log_natCast_nonneg _

theorem aux_lem_30974 {C : ℝ} (hC : 920 ≤ C) : d.logSumDef_27 C := by
  intro k E R p ν hR hc hp hν
  obtain ⟨𝔓, hd, h_step_56202⟩ := log_finset_le_lem_44 E hc hp
  have hdisj : ∀ v, Disjoint (𝔓 v) ν.supp := fun v =>
    Finset.disjoint_left.mpr fun ℓ h1 h2 => hν ℓ h2 v ((h_step_56202 v).1 ℓ h1)
  have hL : 0 ≤ Real.log (2 * (E.H : ℝ)) := log_le_lem_535 E.H
  have h_step_38346 : E.aux_sym_5734 = k * R := aux_eq_lem_5929 E hR
  have h_step_10213 : (E.aux_sym_5734 : ℝ) = k * R := by exact_mod_cast h_step_38346
  have hpe := aux_lem_25186 d (le_refl 200) E p ν 𝔓 hc hp hd hdisj
  have hg := log_sum_le_lem_16 d E ν
  rw [Finset.sum_neg_distrib] at hg
  have hfc : aux_sym_2804 (E.aux_sym_347 (aux_sym_154 p)).aux_sym_2728 ≤ E.aux_sym_5734 := AuxNs4796.aux_le_lem_2853 (AuxNs4796.aux_lem_3719 E hp)
  have aux_sym_1439 : ∀ v, aux_sym_2804 (E.z v).aux_sym_2728 ≤ R := fun v => by
    have := AuxNs4796.aux_le_lem_2853 (E.int v); rwa [hR v] at this
  have hnn : ∀ v, aux_sym_2804 (E.z v).aux_sym_2728 * aux_sym_2804 (E.aux_sym_347 (aux_sym_154 p)).aux_sym_2728 ≤ R * (k * R) := fun v => by
    rw [← h_step_10213]; exact mul_le_mul (aux_sym_1439 v) hfc dist_nonneg (Nat.cast_nonneg _)
  have h_step_9445 : ∑ v, ∑ ℓ ∈ 𝔓 v, A.logNnrealDef ℓ (E.u v p) (E.aux_sym_347 (aux_sym_154 p)) (E.z v) ≤
      ∑ v, A.aux_sym_5421 (E.u v p) (E.aux_sym_347 (aux_sym_154 p)) (E.z v) +
        k * (k * (2 * Real.log (2 * (E.H : ℝ))) * (R * (k * R))) := by
    have : ∀ v, ∑ ℓ ∈ 𝔓 v, A.logNnrealDef ℓ (E.u v p) (E.aux_sym_347 (aux_sym_154 p)) (E.z v) ≤
        A.aux_sym_5421 (E.u v p) (E.aux_sym_347 (aux_sym_154 p)) (E.z v) + k * (2 * Real.log (2 * (E.H : ℝ))) * (R * (k * R)) := by
      intro v
      have h1 := (h_step_56202 v).2.2 (E.aux_sym_347 (aux_sym_154 p)) (E.z v)
      have h3 : 0 ≤ (k : ℝ) * (2 * Real.log (2 * (E.H : ℝ))) := by positivity
      have := mul_le_mul_of_nonneg_left (hnn v) h3
      linarith
    calc _ ≤ ∑ v, (A.aux_sym_5421 (E.u v p) (E.aux_sym_347 (aux_sym_154 p)) (E.z v) +
          k * (2 * Real.log (2 * (E.H : ℝ))) * (R * (k * R))) := Finset.sum_le_sum fun v _ => this v
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm := log_le_lem_835 hC k R E.H (fun h => by rw [← h_step_38346] at h; exact AuxNs6798.aux_sym_6723 E h)
  have aux_sym_9572 := mul_nonneg (sq_nonneg ((k : ℝ) * R)) (log_le_lem_568 k R)
  have aux_sym_10464 := mul_nonneg (sq_nonneg ((k : ℝ) * R)) (log_le_lem_792 E.H k R)
  rw [h_step_10213] at hpe hg
  refine ⟨?_, fun v => ?_, fun v₀ hv₀ hlt => ?_⟩
  · have mid := sum_le_lem_413 E hp hR (ht p) (ln := fun v => logFinsetSumDef_25 (𝔓 v) (E.u v p))
      (δ := fun v => max (ht p - Real.log |(E.u v p : ℝ)|) 0 + k * (2 * Real.log (2 * (E.H : ℝ))))
      (fun v => add_nonneg (le_max_right _ _) (by positivity))
      (fun v => by
        have h1 := (h_step_56202 v).2.1
        have h2 := le_max_left (ht p - Real.log |(E.u v p : ℝ)|) 0
        linarith)
    beta_reduce at mid
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h_step_10213] at mid
    linarith [hpe.1]
  · have hu := AuxNs4796.aux_ne_zero_lem_900 E hp v
    have h1 := aux_sym_279.log_le_lem_790 hu (E.aux_sym_347 (aux_sym_154 p)) (E.z v)
    have h2 := log_le_lem_482 E hc hp v
    have aux_sym_1930 : 0 ≤ aux_sym_2804 (E.z v).aux_sym_2728 * aux_sym_2804 (E.aux_sym_347 (aux_sym_154 p)).aux_sym_2728 := mul_nonneg dist_nonneg dist_nonneg
    have h3 := mul_le_mul_of_nonneg_right h2 aux_sym_1930
    have h5 := mul_le_mul_of_nonneg_left (hnn v) hL
    have aux_sym_10106 : (k : ℝ) * (R ^ 2 * Real.log (2 * (E.H : ℝ))) ≤ (k : ℝ) ^ 3 * (R ^ 2 * Real.log (2 * (E.H : ℝ))) :=
      mul_le_mul_of_nonneg_right (aux_le_lem_4843 k) (by positivity)
    have h7 := le_abs_self (A.aux_sym_5421 (E.u v p) (E.aux_sym_347 (aux_sym_154 p)) (E.z v))
    have aux_sym_9278 : 0 ≤ (k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * (E.H : ℝ)) := by positivity
    nlinarith
  · have hu0 : E.u v₀ p = p.1 := by simp [AuxNs3693.u, hv₀]
    have hp1 : p.1 ≠ 0 := hu0 ▸ AuxNs4796.aux_ne_zero_lem_900 E hp v₀
    have hp2 : p.2 ≠ 0 := by
      intro h; rw [h] at hlt; simp at hlt
    have h_step_43670 : ht p = Real.log |(p.2 : ℝ)| := AuxNs4796.log_eq_lem_105 hlt
    have h_step_18414 : Real.log |((p.2 / p.1 : ℚ) : ℝ)| = Real.log |(p.2 : ℝ)| - Real.log |(p.1 : ℝ)| := by
      push_cast
      rw [abs_div, Real.log_div (abs_ne_zero.mpr (by exact_mod_cast hp2)) (abs_ne_zero.mpr (by exact_mod_cast hp1))]
    have mid := sum_le_lem_413 E hp hR (ht  p)
      (ln := fun v => logFinsetSumDef_25 (𝔓 v) (E.u v p) + if v = v₀ then Real.log |((p.2 / p.1 : ℚ) : ℝ)| else 0)
      (δ := fun v => (if v ≠ v₀ then max (ht p - Real.log |(E.u v p : ℝ)|) 0 else 0) +
        k * (2 * Real.log (2 * (E.H : ℝ))))
      (fun v => add_nonneg (by split_ifs <;> simp) (by positivity))
      (fun v => by
        have h1 := (h_step_56202 v).2.1
        by_cases aux_sym_6589 : v = v₀
        · subst aux_sym_6589
          simp only [ne_eq, eq_self_iff_true, not_true_eq_false, ite_true, ite_false]
          have h_step_48525 : Real.log |(E.u v p : ℝ)| = Real.log |(p.1 : ℝ)| := by rw [hu0]
          linarith
        · have h2 := le_max_left (ht p - Real.log |(E.u v p : ℝ)|) 0
          simp only [ne_eq, aux_sym_6589, not_false_eq_true, if_true, if_false]
          linarith)
    beta_reduce at mid
    have hsum : ∑ v, ((E.R v : ℝ) - (E.z v).aux_sym_181) *
        (logFinsetSumDef_25 (𝔓 v) (E.u v p) + if v = v₀ then Real.log |((p.2 / p.1 : ℚ) : ℝ)| else 0) =
        ∑ v, ((E.R v : ℝ) - (E.z v).aux_sym_181) * logFinsetSumDef_25 (𝔓 v) (E.u v p) +
          ((E.R v₀ : ℝ) - (E.z v₀).aux_sym_181) * Real.log |((p.2 / p.1 : ℚ) : ℝ)| := by
      simp [mul_add, Finset.sum_add_distrib, mul_ite]
    rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      h_step_10213] at mid
    have h_step_42036 := hpe.2 v₀ hv₀ hlt
    have hb : d.aux_sym_8246 (E.aux_sym_347 (aux_sym_154 p)) (E.z v₀) E.aux_sym_5734 (E.R v₀) (p.2 / p.1) =
        d.aux_sym_8246 (E.aux_sym_347 (aux_sym_154 p)) (E.z v₀) (k * R) R (p.2 / p.1) := by rw [h_step_38346, hR v₀]
    rw [hb] at h_step_42036
    rw [Finset.sum_filter]
    linarith

end aux_sym_9833.AuxNs263
