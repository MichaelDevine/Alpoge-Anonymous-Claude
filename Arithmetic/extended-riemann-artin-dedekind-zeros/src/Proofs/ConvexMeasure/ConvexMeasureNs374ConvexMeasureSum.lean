module

public import Proofs.ConvexMeasure.ConvexMeasureNs374ConvexMeasureLePart2
public import Proofs.ConvexMeasure.ConvexMeasureNs758MeasurableAbsSum
public import Proofs.CoreArithmetic.CoreArithmeticNs3480SumProdMem

@[expose] public section

namespace ArtinDedekindLSeries.ConvexMeasureNs374

open MeasureTheory ArtinDedekindLSeries.ConvexMeasureNs374.ConvexMeasureNs758 ArtinDedekindLSeries.ConvexMeasureNs374.CoreArithmeticNs3480

variable {G : Type*} [Group G] [Fintype G]

theorem convex_measure_prop_of_sum_lem_42 {κ : Type*} [Fintype κ] (sh : G → ℕ → ℝ) (K0 : ℕ)
    (T η : ℝ) (φ : G → ℕ → ℕ → ℕ → ℝ) (convexMeasureDef_462 : κ → G) (num : κ → ℕ) (S : κ → Finset ℕ)
    (w : κ → ℕ → ℝ) (a : κ → ℝ) (err : κ → ℕ → ℝ) (R : ℝ)
    (hw0 : ∀ i s, 0 ≤ w i s) (hw1 : ∀ i, ∑ s ∈ S i, w i s ≤ 1)
    (h_ne_zero_hyp_34 : ∀ τ b n k, 0 ≤ φ τ b n k)
    (hsupp : ∀ i, ∀ s ∈ S i, ∀ u, coreArithmeticDef_2130 η (φ (convexMeasureDef_462 i) ⌊(s : ℝ) * η⌋₊ (num i)) s u ≠ 0 →
      a i ≤ u ∧ u < a i + 1 / 2)
    (hQ : ∀ (J : Finset κ) (st : κ → ℕ), (∀ i ∈ J, st i ∈ S i) →
      IsLogPrimeSumLtPred2 sh K0 T (supp_subset_lem_56 η φ (fun i : J => convexMeasureDef_462 i) (fun i : J => num i)
          (fun i : J => st i)) ≤
        sumIntegralDef_10 T (supp_subset_lem_56 η φ (fun i : J => convexMeasureDef_462 i) (fun i : J => num i) (fun i : J => st i)) *
            mass_2 T (supp_subset_lem_56 η φ (fun i : J => convexMeasureDef_462 i) (fun i : J => num i)
              (fun i : J => st i)) / Fintype.card G +
          ∑ i ∈ J, err i (st i) +
          R * (1 + sumIntegralDef_10 T (supp_subset_lem_56 η φ (fun i : J => convexMeasureDef_462 i) (fun i : J => num i)
            (fun i : J => st i)))) :
    IsLogPrimeSumLtPred2 sh K0 T (convexMeasureDef_304 η φ convexMeasureDef_462 num S w) ≤
      sumIntegralDef_10 T (convexMeasureDef_304 η φ convexMeasureDef_462 num S w) * mass_2 T (convexMeasureDef_304 η φ convexMeasureDef_462 num S w) /
          Fintype.card G +
        ∑ i, ∑ s ∈ S i, w i s * (err i s +
          sumIntegralDef_10 T (convexMeasureDef_786 η φ (convexMeasureDef_462 i) (num i) s) *
            mass_2 T (convexMeasureDef_786 η φ (convexMeasureDef_462 i) (num i) s) / Fintype.card G) +
        R * (1 + sumIntegralDef_10 T (convexMeasureDef_304 η φ convexMeasureDef_462 num S w)) := by
  classical
  obtain ⟨t, ht⟩ : ∃ t : κ → Finset (Option ℕ), ∀ i, t i = Finset.insertNone (S i) :=
    ⟨fun i => Finset.insertNone (S i), fun _ => rfl⟩
  obtain ⟨p, hpn, hps⟩ : ∃ p : κ → Option ℕ → ℝ, (∀ i, p i none = 1 - ∑ s ∈ S i, w i s) ∧
      ∀ i s, p i (some s) = w i s :=
    ⟨fun i o => Option.elim o (1 - ∑ s ∈ S i, w i s) (w i), fun _ => rfl, fun _ _ => rfl⟩
  have hp1 : ∀ i, ∑ o ∈ t i, p i o = 1 := fun i => by
    rw [ht i, Finset.sum_insertNone, hpn]
    simp only [hps]
    ring
  have hp0 : ∀ i, ∀ o ∈ t i, 0 ≤ p i o := by
    intro i o _
    cases o with
    | none => rw [hpn]; linarith [hw1 i]
    | some s => rw [hps]; exact hw0 i s
  have hP0 : ∀ c ∈ Fintype.piFinset t, 0 ≤ ∏ k, p k (c k) := fun c hc =>
    Finset.prod_nonneg fun k _ => hp0 k (c k) (Fintype.mem_piFinset.mp hc k)
  obtain ⟨X, h_le_hyp_13642, hXs⟩ : ∃ X : κ → Option ℕ → G → ℝ → ℝ, (∀ i τ u, X i none τ u = 0) ∧
      ∀ i s τ u, X i (some s) τ u = convexMeasureDef_786 η φ (convexMeasureDef_462 i) (num i) s τ u :=
    ⟨fun i o => Option.elim o 0 (fun s => convexMeasureDef_786 η φ (convexMeasureDef_462 i) (num i) s),
      fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  have hXm : ∀ i o τ, Measurable (X i o τ) := by
    intro i o τ
    cases o with
    | none =>
      rw [show X i none τ = fun _ => 0 from funext (h_le_hyp_13642 i τ)]
      exact measurable_const
    | some s =>
      rw [show X i (some s) τ = convexMeasureDef_786 η φ (convexMeasureDef_462 i) (num i) s τ from funext (hXs i s τ)]
      exact measurable_prop_lem_68 _ _ _ _ _ _
  have h_le_hyp_11880 : ∀ i o τ, ∃ C : ℝ, ∀ u ≤ |T|, |X i o τ u| ≤ C := by
    intro i o τ
    cases o with
    | none => exact ⟨0, fun u _ => by rw [h_le_hyp_13642, abs_zero]⟩
    | some s =>
      obtain ⟨C, hC⟩ := abs_le_lem_924 η φ (convexMeasureDef_462 i) (num i) s τ |T|
      exact ⟨C, fun u hu => by rw [hXs]; exact hC u hu⟩
  have h_step_hyp_61424 : ∀ i o τ u, 0 ≤ X i o τ u := by
    intro i o τ u
    cases o with
    | none => simp [h_le_hyp_13642]
    | some s =>
      rw [hXs]
      unfold convexMeasureDef_786
      split_ifs
      · exact convex_measure_le_lem_1462 (fun k => h_ne_zero_hyp_34 _ _ _ k) _ _
      · exact le_rfl
  have h_exists_hyp_382 : ∀ i o τ, ∃ C : ℝ, ∀ u ≤ |T|, |p i o * X i o τ u| ≤ C := fun i o τ => by
    obtain ⟨D, hD⟩ := h_le_hyp_11880 i o τ
    exact ⟨|p i o| * D, fun u hu => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hD u hu) (abs_nonneg _)⟩
  have h_le_hyp_1480 : ∀ i τ, ∃ C : ℝ, ∀ u ≤ |T|, |∑ o ∈ t i, p i o * X i o τ u| ≤ C := fun i τ =>
    card_sum_mem_of_mvpoly_poly_lem (t i) (fun o u => p i o * X i o τ u) |T| fun o _ => h_exists_hyp_382 i o τ
  have h_log_le_hyp_598 : ∀ i τ, Measurable (fun u => ∑ o ∈ t i, p i o * X i o τ u) := fun i τ =>
    Finset.measurable_sum _ fun o _ => (hXm i o τ).const_mul _
  have h_log_supp_subset_hyp : ∀ i s τ v, convexMeasureDef_786 η φ (convexMeasureDef_462 i) (num i) s τ v ≠ 0 →
      convexMeasureDef_462 i = τ ∧ coreArithmeticDef_2130 η (φ (convexMeasureDef_462 i) ⌊(s : ℝ) * η⌋₊ (num i)) s v ≠ 0 := by
    intro i s τ v h
    by_cases hτ : convexMeasureDef_462 i = τ
    · subst hτ
      simpa [convexMeasureDef_786] using h
    · simp [convexMeasureDef_786, hτ] at h
  have h_mem_hyp_1406 : ∀ i, ∀ o ∈ t i, ∀ o' ∈ t i, ∀ d : ℝ, 1 / 2 < d → ∀ τ σ u,
      X i o τ (u - d) * X i o' σ u = 0 := by
    intro i o ho o' ho' d hd τ σ u
    cases o with
    | none => rw [h_le_hyp_13642, zero_mul]
    | some s =>
      cases o' with
      | none => rw [h_le_hyp_13642, mul_zero]
      | some s' =>
        rw [ht i] at ho ho'
        have hs : s ∈ S i := Finset.some_mem_insertNone.mp ho
        have hs' : s' ∈ S i := Finset.some_mem_insertNone.mp ho'
        rw [hXs, hXs]
        by_contra coeff_ne_zero_of_val_lem
        have h1 := (h_log_supp_subset_hyp i s τ (u - d) (left_ne_zero_of_mul coeff_ne_zero_of_val_lem)).2
        have h2 := (h_log_supp_subset_hyp i s' σ u (right_ne_zero_of_mul coeff_ne_zero_of_val_lem)).2
        have polynomial_rings_lt_lem_106 := (hsupp i s hs (u - d) h1).1
        have hb2 := (hsupp i s' hs' u h2).2
        linarith
  have diff_on_diff_exists_lem_8 : ∀ q : ℕ, q.Prime → ∀ j : ℕ, 1 ≤ j → 1 / 2 < (j : ℝ) * Real.log q := by
    intro q hq j hj
    have h2 : Real.log 2 ≤ Real.log q :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hq.two_le)
    have h3 := Real.log_two_gt_d9
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    nlinarith
  obtain ⟨F, hF⟩ : ∃ F : (κ → Option ℕ) → G → ℝ → ℝ, ∀ c τ u, F c τ u = ∑ i, X i (c i) τ u :=
    ⟨fun c τ u => ∑ i, X i (c i) τ u, fun _ _ _ => rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : G → ℝ → ℝ, ∀ τ u, M τ u = ∑ i, ∑ o ∈ t i, p i o * X i o τ u :=
    ⟨fun τ u => ∑ i, ∑ o ∈ t i, p i o * X i o τ u, fun _ _ => rfl⟩
  have h_eq_hyp_1120 : ∀ c τ, Measurable (F c τ) := fun c τ => by
    rw [show F c τ = fun u => ∑ i, X i (c i) τ u from funext (hF c τ)]
    exact Finset.measurable_sum _ fun i _ => hXm i (c i) τ
  have h_step_hyp_11026 : ∀ c τ, ∃ C : ℝ, ∀ u ≤ |T|, |F c τ u| ≤ C := fun c τ => by
    obtain ⟨C, hC⟩ := card_sum_mem_of_mvpoly_poly_lem Finset.univ (fun i u => X i (c i) τ u) |T| fun i _ => h_le_hyp_11880 i (c i) τ
    exact ⟨C, fun u hu => by rw [hF]; exact hC u hu⟩
  have h_eq_hyp_8354 : convexMeasureDef_304 η φ convexMeasureDef_462 num S w = M := by
    funext τ u
    rw [hM]
    unfold convexMeasureDef_304
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ht i, Finset.sum_insertNone]
    simp only [h_le_hyp_13642, hXs, hps, mul_zero, zero_add]
    by_cases h : convexMeasureDef_462 i = τ
    · subst h
      simp [convexMeasureDef_786]
    · simp [convexMeasureDef_786, h]
  have matrix_linear_eq_lem_12664 : ∀ c ∈ Fintype.piFinset t, IsLogPrimeSumLtPred2 sh K0 T (F c) ≤
      sumIntegralDef_10 T (F c) * mass_2 T (F c) / Fintype.card G + ∑ i, Option.elim (c i) 0 (err i) +
        R * (1 + sumIntegralDef_10 T (F c)) := by
    intro c hc
    have hmem : ∀ i, c i ∈ Finset.insertNone (S i) := fun i => by
      rw [← ht i]; exact Fintype.mem_piFinset.mp hc i
    have matrix_eq_zero_lem_168 : ∀ i ∈ Finset.univ.filter (fun i => (c i).isSome), (c i).getD 0 ∈ S i := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hi
      have h := hmem i
      rw [hs] at h ⊢
      exact Finset.some_mem_insertNone.mp h
    have h := hQ (Finset.univ.filter (fun i => (c i).isSome)) (fun i => (c i).getD 0) matrix_eq_zero_lem_168
    have hcol : supp_subset_lem_56 η φ (fun i : (Finset.univ.filter (fun i => (c i).isSome)) => convexMeasureDef_462 i)
        (fun i : (Finset.univ.filter (fun i => (c i).isSome)) => num i)
        (fun i : (Finset.univ.filter (fun i => (c i).isSome)) => (c i).getD 0) = F c := by
      funext τ u
      rw [hF]
      unfold supp_subset_lem_56
      rw [Finset.sum_filter, Finset.sum_coe_sort (Finset.univ.filter (fun i => (c i).isSome))
        (fun i => if convexMeasureDef_462 i = τ then
          coreArithmeticDef_2130 η (φ τ ⌊(((c i).getD 0 : ℕ) : ℝ) * η⌋₊ (num i)) ((c i).getD 0) u else 0),
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases hci : c i with _ | s
      · simp [h_le_hyp_13642]
      · simp [hXs, convexMeasureDef_786]
    have h_sum_hyp_8 : ∑ i ∈ Finset.univ.filter (fun i => (c i).isSome), err i ((c i).getD 0) =
        ∑ i, Option.elim (c i) 0 (err i) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases c i with _ | s <;> simp
    rw [hcol, h_sum_hyp_8] at h
    exact h
  have h_step_hyp_56518 : ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * IsLogPrimeSumLtPred2 sh K0 T (F c) =
      IsLogPrimeSumLtPred2 sh K0 T M := by
    unfold IsLogPrimeSumLtPred2
    conv_lhs => rw [sum_mem_lem_1282]
    refine Finset.sum_congr rfl fun q hq => ?_
    conv_lhs => rw [sum_mem_lem_1282]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hd : 1 / 2 < (j : ℝ) * Real.log q :=
      diff_on_diff_exists_lem_8 q (Finset.mem_filter.mp hq).2.1 j (Finset.mem_Icc.mp hj).1
    have core_arithmetic_exists_lem_828 : 0 ≤ (j : ℝ) * Real.log q := by linarith
    conv_lhs => rw [sum_mem_lem_1412]
    congr 1
    conv_lhs => rw [sum_mem_lem_1282]
    refine Finset.sum_congr rfl fun g _ => ?_
    conv_lhs => rw [sum_mem_lem_1412]
    congr 1
    conv_lhs => rw [sum_mem_lem_1282]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.sum_congr rfl fun c _ => (intervalIntegral.integral_const_mul (∏ k, p k (c k)) _).symm,
      ← intervalIntegral.integral_finsetSum fun c _ => by
        obtain ⟨C, hC⟩ := h_step_hyp_11026 c τ
        obtain ⟨D, hD⟩ := h_step_hyp_11026 c (g ^ j * τ)
        exact (integrable_exp_eq_of_measurable_abs_lem (h_eq_hyp_1120 c τ) (h_eq_hyp_1120 c _) core_arithmetic_exists_lem_828 hC hD).const_mul _]
    refine intervalIntegral.integral_congr fun u _ => ?_
    have matrix_linear_eq_lem_13028 : ∑ i, (∑ o ∈ t i, p i o * X i o τ (u - j * Real.log q)) *
        (∑ o ∈ t i, p i o * X i o (g ^ j * τ) u) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Finset.sum_mul_sum]
      refine Finset.sum_eq_zero fun o ho => Finset.sum_eq_zero fun o' ho' => ?_
      have h0 := h_mem_hyp_1406 i o ho o' ho' _ hd τ (g ^ j * τ) u
      calc p i o * X i o τ (u - j * Real.log q) * (p i o' * X i o' (g ^ j * τ) u)
          = p i o * p i o' * (X i o τ (u - j * Real.log q) * X i o' (g ^ j * τ) u) := by ring
        _ = 0 := by rw [h0, mul_zero]
    have hz2 : ∑ i, ∑ o ∈ t i, p i o * (X i o τ (u - j * Real.log q) * X i o (g ^ j * τ) u) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun o ho => by
        rw [h_mem_hyp_1406 i o ho o ho _ hd τ (g ^ j * τ) u, mul_zero]
    calc ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) *
          (F c τ (u - j * Real.log q) * F c (g ^ j * τ) u * Real.exp (-u))
        = (∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) *
            ((∑ i, X i (c i) τ (u - j * Real.log q)) * ∑ l, X l (c l) (g ^ j * τ) u)) *
              Real.exp (-u) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [hF, hF]
          ring
      _ = M τ (u - j * Real.log q) * M (g ^ j * τ) u * Real.exp (-u) := by
          rw [sum_prod_mem_lem_170 t p hp1 (fun i o => X i o τ (u - j * Real.log q))
            (fun i o => X i o (g ^ j * τ) u), matrix_linear_eq_lem_13028, hz2, hM, hM]
          ring
  have h_step_hyp_51080 : ∀ c, sumIntegralDef_10 T (F c) = ∑ i, sumIntegralDef_10 T (X i (c i)) := fun c => by
    rw [show F c = fun τ u => ∑ i, X i (c i) τ u from funext fun τ => funext (hF c τ)]
    exact sum_mem_of_measurable_abs_lem _ T (fun i => X i (c i)) (fun i _ τ => hXm i (c i) τ) (fun i _ τ => h_le_hyp_11880 i (c i) τ)
  have h_mem_hyp_444 : ∀ c, mass_2 T (F c) = ∑ i, mass_2 T (X i (c i)) := fun c => by
    rw [show F c = fun τ u => ∑ i, X i (c i) τ u from funext fun τ => funext (hF c τ)]
    exact sum_eq_of_cont_measurable_lem _ T (fun i => X i (c i)) (fun i _ τ => hXm i (c i) τ) (fun i _ τ => h_le_hyp_11880 i (c i) τ)
  have h_step_hyp_25516 : M = fun τ u => ∑ i, ∑ o ∈ t i, p i o * X i o τ u := funext fun τ => funext (hM τ)
  have h_step_hyp_59732 : sumIntegralDef_10 T M = ∑ i, ∑ o ∈ t i, p i o * sumIntegralDef_10 T (X i o) := by
    rw [h_step_hyp_25516, sum_mem_of_measurable_abs_lem Finset.univ T (fun i τ u => ∑ o ∈ t i, p i o * X i o τ u)
      (fun i _ τ => h_log_le_hyp_598 i τ) (fun i _ τ => h_le_hyp_1480 i τ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_mem_of_measurable_abs_lem (t i) T (fun o τ u => p i o * X i o τ u) (fun o _ τ => (hXm i o τ).const_mul _)
      (fun o _ τ => h_exists_hyp_382 i o τ)]
    exact Finset.sum_congr rfl fun o _ => convex_measure_eq_lem_2006 T (p i o) (X i o)
  have h_step_hyp_14722 : mass_2 T M = ∑ i, ∑ o ∈ t i, p i o * mass_2 T (X i o) := by
    rw [h_step_hyp_25516, sum_eq_of_cont_measurable_lem Finset.univ T (fun i τ u => ∑ o ∈ t i, p i o * X i o τ u)
      (fun i _ τ => h_log_le_hyp_598 i τ) (fun i _ τ => h_le_hyp_1480 i τ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_eq_of_cont_measurable_lem (t i) T (fun o τ u => p i o * X i o τ u) (fun o _ τ => (hXm i o τ).const_mul _)
      (fun o _ τ => h_exists_hyp_382 i o τ)]
    exact Finset.sum_congr rfl fun o _ => matrix_linear_eq_lem_2422 T (p i o) (X i o)
  have h_step_hyp_4904 : ∑ c ∈ Fintype.piFinset t, ∏ k, p k (c k) = 1 := sum_mem_lem_1722 t p hp1
  have val_fld_2826 : ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * sumIntegralDef_10 T (F c) = sumIntegralDef_10 T M := by
    simp_rw [h_step_hyp_51080]
    rw [sum_prod_mem_lem_108 t p hp1 (fun i o => sumIntegralDef_10 T (X i o)), h_step_hyp_59732]
  have val_fld_1674 : ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * (sumIntegralDef_10 T (F c) * mass_2 T (F c)) =
      sumIntegralDef_10 T M * mass_2 T M -
        ∑ i, (∑ o ∈ t i, p i o * sumIntegralDef_10 T (X i o)) * (∑ o ∈ t i, p i o * mass_2 T (X i o)) +
        ∑ i, ∑ o ∈ t i, p i o * (sumIntegralDef_10 T (X i o) * mass_2 T (X i o)) := by
    simp_rw [h_step_hyp_51080, h_mem_hyp_444]
    rw [sum_prod_mem_lem_170 t p hp1 (fun i o => sumIntegralDef_10 T (X i o)) (fun i o => mass_2 T (X i o)),
      h_step_hyp_59732, h_step_hyp_14722]
  have val_fld_2138 : ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * ∑ i, Option.elim (c i) 0 (err i) =
      ∑ i, ∑ s ∈ S i, w i s * err i s := by
    rw [sum_prod_mem_lem_108 t p hp1 (fun i o => Option.elim o 0 (err i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ht i, Finset.sum_insertNone]
    simp [hps]
  have hAB : ∀ i, 0 ≤ (∑ o ∈ t i, p i o * sumIntegralDef_10 T (X i o)) * (∑ o ∈ t i, p i o * mass_2 T (X i o)) := by
    intro i
    rcases le_total 0 T with hT | hT
    · exact mul_nonneg
        (Finset.sum_nonneg fun o ho => mul_nonneg (hp0 i o ho)
          ((convex_measure_le_lem_3990 T (X i o) (h_step_hyp_61424 i o)).2.1 hT).1)
        (Finset.sum_nonneg fun o ho => mul_nonneg (hp0 i o ho)
          ((convex_measure_le_lem_3990 T (X i o) (h_step_hyp_61424 i o)).2.1 hT).2)
    · exact mul_nonneg_of_nonpos_of_nonpos
        (Finset.sum_nonpos fun o ho => mul_nonpos_of_nonneg_of_nonpos (hp0 i o ho)
          ((convex_measure_le_lem_3990 T (X i o) (h_step_hyp_61424 i o)).2.2 hT).1)
        (Finset.sum_nonpos fun o ho => mul_nonpos_of_nonneg_of_nonpos (hp0 i o ho)
          ((convex_measure_le_lem_3990 T (X i o) (h_step_hyp_61424 i o)).2.2 hT).2)
  have hW : ∑ i, ∑ o ∈ t i, p i o * (sumIntegralDef_10 T (X i o) * mass_2 T (X i o)) =
      ∑ i, ∑ s ∈ S i, w i s * (sumIntegralDef_10 T (convexMeasureDef_786 η φ (convexMeasureDef_462 i) (num i) s) *
        mass_2 T (convexMeasureDef_786 η φ (convexMeasureDef_462 i) (num i) s)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hn : X i none = fun _ _ => 0 := funext fun τ => funext (h_le_hyp_13642 i τ)
    have hs : ∀ s, X i (some s) = convexMeasureDef_786 η φ (convexMeasureDef_462 i) (num i) s := fun s =>
      funext fun τ => funext (hXs i s τ)
    rw [ht i, Finset.sum_insertNone, hn]
    simp [hs, hps, sumIntegralDef_10]
  have hN : (0 : ℝ) ≤ Fintype.card G := Nat.cast_nonneg _
  have h_sum_lt_hyp_6 : ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * IsLogPrimeSumLtPred2 sh K0 T (F c) ≤
      ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * (sumIntegralDef_10 T (F c) * mass_2 T (F c) /
        Fintype.card G + ∑ i, Option.elim (c i) 0 (err i) + R * (1 + sumIntegralDef_10 T (F c))) :=
    Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left (matrix_linear_eq_lem_12664 c hc) (hP0 c hc)
  have hsplit : ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * (sumIntegralDef_10 T (F c) * mass_2 T (F c) /
        Fintype.card G + ∑ i, Option.elim (c i) 0 (err i) + R * (1 + sumIntegralDef_10 T (F c))) =
      (∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * (sumIntegralDef_10 T (F c) * mass_2 T (F c))) /
          Fintype.card G +
        (∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * ∑ i, Option.elim (c i) 0 (err i)) +
        R * (∑ c ∈ Fintype.piFinset t, ∏ k, p k (c k)) +
        R * (∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * sumIntegralDef_10 T (F c)) := by
    rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  have h_step_hyp_3796 : ∑ i, ∑ s ∈ S i, w i s * (err i s +
        sumIntegralDef_10 T (convexMeasureDef_786 η φ (convexMeasureDef_462 i) (num i) s) *
          mass_2 T (convexMeasureDef_786 η φ (convexMeasureDef_462 i) (num i) s) / Fintype.card G) =
      ∑ i, ∑ s ∈ S i, w i s * err i s +
        (∑ i, ∑ s ∈ S i, w i s * (sumIntegralDef_10 T (convexMeasureDef_786 η φ (convexMeasureDef_462 i) (num i) s) *
          mass_2 T (convexMeasureDef_786 η φ (convexMeasureDef_462 i) (num i) s))) / Fintype.card G := by
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  have h_le_hyp_9382 : 0 ≤ (∑ i, (∑ o ∈ t i, p i o * sumIntegralDef_10 T (X i o)) *
      (∑ o ∈ t i, p i o * mass_2 T (X i o))) / Fintype.card G :=
    div_nonneg (Finset.sum_nonneg fun i _ => hAB i) hN
  rw [h_eq_hyp_8354, h_step_hyp_3796, ← h_step_hyp_56518]
  refine h_sum_lt_hyp_6.trans (le_of_eq_of_le hsplit ?_)
  have e : ∀ x y z n e r m : ℝ, (x - y + z) / n + e + r * 1 + r * m =
      x / n + (e + z / n) + r * (1 + m) - y / n := by
    intros; ring
  rw [h_step_hyp_4904, val_fld_2826, val_fld_1674, val_fld_2138, hW, e]
  linarith

end ArtinDedekindLSeries.ConvexMeasureNs374
