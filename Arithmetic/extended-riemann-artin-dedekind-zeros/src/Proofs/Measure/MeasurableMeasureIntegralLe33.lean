module

public import Proofs.Measure.MeasureIntegralComplex21
public import Proofs.Measure.MeasurableMeasureIntegrable64
public import Proofs.Finset.FinsetSumProdMem2

@[expose] public section

namespace aux_sym_10207.AuxNs1330

open MeasureTheory aux_sym_10207.AuxNs1330.MeasurableMeasureNs40 aux_sym_10207.AuxNs1330.FinsetSumNs14

variable {G : Type*} [Group G] [Fintype G]

theorem card_sum_le_of_finset_lem_9 {κ : Type*} [Fintype κ] (sh : G → ℕ → ℝ) (K0 : ℕ)
    (T η : ℝ) (φ : G → ℕ → ℕ → ℕ → ℝ) (aux_sym_5829 : κ → G) (num : κ → ℕ) (S : κ → Finset ℕ)
    (w : κ → ℕ → ℝ) (a : κ → ℝ) (err : κ → ℕ → ℝ) (R : ℝ)
    (hw0 : ∀ i s, 0 ≤ w i s) (hw1 : ∀ i, ∑ s ∈ S i, w i s ≤ 1)
    (h_step_1004 : ∀ τ b n k, 0 ≤ φ τ b n k)
    (hsupp : ∀ i, ∀ s ∈ S i, ∀ u, aux_sym_7892 η (φ (aux_sym_5829 i) ⌊(s : ℝ) * η⌋₊ (num i)) s u ≠ 0 →
      a i ≤ u ∧ u < a i + 1 / 2)
    (hQ : ∀ (J : Finset κ) (st : κ → ℕ), (∀ i ∈ J, st i ∈ S i) →
      integralPrimeLogDef_2 sh K0 T (aux_decl_779 η φ (fun i : J => aux_sym_5829 i) (fun i : J => num i)
          (fun i : J => st i)) ≤
        integralSumDef_3 T (aux_decl_779 η φ (fun i : J => aux_sym_5829 i) (fun i : J => num i) (fun i : J => st i)) *
            aux_sym_127 T (aux_decl_779 η φ (fun i : J => aux_sym_5829 i) (fun i : J => num i)
              (fun i : J => st i)) / Fintype.card G +
          ∑ i ∈ J, err i (st i) +
          R * (1 + integralSumDef_3 T (aux_decl_779 η φ (fun i : J => aux_sym_5829 i) (fun i : J => num i)
            (fun i : J => st i)))) :
    integralPrimeLogDef_2 sh K0 T (finsetSumDef_50 η φ aux_sym_5829 num S w) ≤
      integralSumDef_3 T (finsetSumDef_50 η φ aux_sym_5829 num S w) * aux_sym_127 T (finsetSumDef_50 η φ aux_sym_5829 num S w) /
          Fintype.card G +
        ∑ i, ∑ s ∈ S i, w i s * (err i s +
          integralSumDef_3 T (auxDef_12545 η φ (aux_sym_5829 i) (num i) s) *
            aux_sym_127 T (auxDef_12545 η φ (aux_sym_5829 i) (num i) s) / Fintype.card G) +
        R * (1 + integralSumDef_3 T (finsetSumDef_50 η φ aux_sym_5829 num S w)) := by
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
  obtain ⟨X, h_step_49382, hXs⟩ : ∃ X : κ → Option ℕ → G → ℝ → ℝ, (∀ i τ u, X i none τ u = 0) ∧
      ∀ i s τ u, X i (some s) τ u = auxDef_12545 η φ (aux_sym_5829 i) (num i) s τ u :=
    ⟨fun i o => Option.elim o 0 (fun s => auxDef_12545 η φ (aux_sym_5829 i) (num i) s),
      fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  have hXm : ∀ i o τ, Measurable (X i o τ) := by
    intro i o τ
    cases o with
    | none =>
      rw [show X i none τ = fun _ => 0 from funext (h_step_49382 i τ)]
      exact measurable_const
    | some s =>
      rw [show X i (some s) τ = auxDef_12545 η φ (aux_sym_5829 i) (num i) s τ from funext (hXs i s τ)]
      exact measurable_lem_142 _ _ _ _ _ _
  have h_step_42629 : ∀ i o τ, ∃ C : ℝ, ∀ u ≤ |T|, |X i o τ u| ≤ C := by
    intro i o τ
    cases o with
    | none => exact ⟨0, fun u _ => by rw [h_step_49382, abs_zero]⟩
    | some s =>
      obtain ⟨C, hC⟩ := aux_le_lem_4124 η φ (aux_sym_5829 i) (num i) s τ |T|
      exact ⟨C, fun u hu => by rw [hXs]; exact hC u hu⟩
  have h_step_54353 : ∀ i o τ u, 0 ≤ X i o τ u := by
    intro i o τ u
    cases o with
    | none => simp [h_step_49382]
    | some s =>
      rw [hXs]
      unfold auxDef_12545
      split_ifs
      · exact aux_le_lem_3623 (fun k => h_step_1004 _ _ _ k) _ _
      · exact le_rfl
  have h_step_49506 : ∀ i o τ, ∃ C : ℝ, ∀ u ≤ |T|, |p i o * X i o τ u| ≤ C := fun i o τ => by
    obtain ⟨D, hD⟩ := h_step_42629 i o τ
    exact ⟨|p i o| * D, fun u hu => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hD u hu) (abs_nonneg _)⟩
  have h_step_5484 : ∀ i τ, ∃ C : ℝ, ∀ u ≤ |T|, |∑ o ∈ t i, p i o * X i o τ u| ≤ C := fun i τ =>
    sum_of_finset_lem (t i) (fun o u => p i o * X i o τ u) |T| fun o _ => h_step_49506 i o τ
  have h_step_31370 : ∀ i τ, Measurable (fun u => ∑ o ∈ t i, p i o * X i o τ u) := fun i τ =>
    Finset.measurable_sum _ fun o _ => (hXm i o τ).const_mul _
  have h_step_54710 : ∀ i s τ v, auxDef_12545 η φ (aux_sym_5829 i) (num i) s τ v ≠ 0 →
      aux_sym_5829 i = τ ∧ aux_sym_7892 η (φ (aux_sym_5829 i) ⌊(s : ℝ) * η⌋₊ (num i)) s v ≠ 0 := by
    intro i s τ v h
    by_cases hτ : aux_sym_5829 i = τ
    · subst hτ
      simpa [auxDef_12545] using h
    · simp [auxDef_12545, hτ] at h
  have h_step_17180 : ∀ i, ∀ o ∈ t i, ∀ o' ∈ t i, ∀ d : ℝ, 1 / 2 < d → ∀ τ σ u,
      X i o τ (u - d) * X i o' σ u = 0 := by
    intro i o ho o' ho' d hd τ σ u
    cases o with
    | none => rw [h_step_49382, zero_mul]
    | some s =>
      cases o' with
      | none => rw [h_step_49382, mul_zero]
      | some s' =>
        rw [ht i] at ho ho'
        have hs : s ∈ S i := Finset.some_mem_insertNone.mp ho
        have hs' : s' ∈ S i := Finset.some_mem_insertNone.mp ho'
        rw [hXs, hXs]
        by_contra aux_sym_8036
        have h1 := (h_step_54710 i s τ (u - d) (left_ne_zero_of_mul aux_sym_8036)).2
        have h2 := (h_step_54710 i s' σ u (right_ne_zero_of_mul aux_sym_8036)).2
        have aux_sym_4153 := (hsupp i s hs (u - d) h1).1
        have hb2 := (hsupp i s' hs' u h2).2
        linarith
  have aux_sym_5417 : ∀ q : ℕ, q.Prime → ∀ j : ℕ, 1 ≤ j → 1 / 2 < (j : ℝ) * Real.log q := by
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
  have h_step_6425 : ∀ c τ, Measurable (F c τ) := fun c τ => by
    rw [show F c τ = fun u => ∑ i, X i (c i) τ u from funext (hF c τ)]
    exact Finset.measurable_sum _ fun i _ => hXm i (c i) τ
  have h_step_9688 : ∀ c τ, ∃ C : ℝ, ∀ u ≤ |T|, |F c τ u| ≤ C := fun c τ => by
    obtain ⟨C, hC⟩ := sum_of_finset_lem Finset.univ (fun i u => X i (c i) τ u) |T| fun i _ => h_step_42629 i (c i) τ
    exact ⟨C, fun u hu => by rw [hF]; exact hC u hu⟩
  have h_step_47938 : finsetSumDef_50 η φ aux_sym_5829 num S w = M := by
    funext τ u
    rw [hM]
    unfold finsetSumDef_50
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ht i, Finset.sum_insertNone]
    simp only [h_step_49382, hXs, hps, mul_zero, zero_add]
    by_cases h : aux_sym_5829 i = τ
    · subst h
      simp [auxDef_12545]
    · simp [auxDef_12545, h]
  have aux_sym_9943 : ∀ c ∈ Fintype.piFinset t, integralPrimeLogDef_2 sh K0 T (F c) ≤
      integralSumDef_3 T (F c) * aux_sym_127 T (F c) / Fintype.card G + ∑ i, Option.elim (c i) 0 (err i) +
        R * (1 + integralSumDef_3 T (F c)) := by
    intro c hc
    have hmem : ∀ i, c i ∈ Finset.insertNone (S i) := fun i => by
      rw [← ht i]; exact Fintype.mem_piFinset.mp hc i
    have aux_sym_5952 : ∀ i ∈ Finset.univ.filter (fun i => (c i).isSome), (c i).getD 0 ∈ S i := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hi
      have h := hmem i
      rw [hs] at h ⊢
      exact Finset.some_mem_insertNone.mp h
    have h := hQ (Finset.univ.filter (fun i => (c i).isSome)) (fun i => (c i).getD 0) aux_sym_5952
    have hcol : aux_decl_779 η φ (fun i : (Finset.univ.filter (fun i => (c i).isSome)) => aux_sym_5829 i)
        (fun i : (Finset.univ.filter (fun i => (c i).isSome)) => num i)
        (fun i : (Finset.univ.filter (fun i => (c i).isSome)) => (c i).getD 0) = F c := by
      funext τ u
      rw [hF]
      unfold aux_decl_779
      rw [Finset.sum_filter, Finset.sum_coe_sort (Finset.univ.filter (fun i => (c i).isSome))
        (fun i => if aux_sym_5829 i = τ then
          aux_sym_7892 η (φ τ ⌊(((c i).getD 0 : ℕ) : ℝ) * η⌋₊ (num i)) ((c i).getD 0) u else 0),
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases hci : c i with _ | s
      · simp [h_step_49382]
      · simp [hXs, auxDef_12545]
    have h_step_1806 : ∑ i ∈ Finset.univ.filter (fun i => (c i).isSome), err i ((c i).getD 0) =
        ∑ i, Option.elim (c i) 0 (err i) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases c i with _ | s <;> simp
    rw [hcol, h_step_1806] at h
    exact h
  have h_step_50015 : ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * integralPrimeLogDef_2 sh K0 T (F c) =
      integralPrimeLogDef_2 sh K0 T M := by
    unfold integralPrimeLogDef_2
    conv_lhs => rw [sum_eq_of_finset_lem_101]
    refine Finset.sum_congr rfl fun q hq => ?_
    conv_lhs => rw [sum_eq_of_finset_lem_101]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hd : 1 / 2 < (j : ℝ) * Real.log q :=
      aux_sym_5417 q (Finset.mem_filter.mp hq).2.1 j (Finset.mem_Icc.mp hj).1
    have aux_sym_6653 : 0 ≤ (j : ℝ) * Real.log q := by linarith
    conv_lhs => rw [sum_eq_of_finset_lem_108]
    congr 1
    conv_lhs => rw [sum_eq_of_finset_lem_101]
    refine Finset.sum_congr rfl fun g _ => ?_
    conv_lhs => rw [sum_eq_of_finset_lem_108]
    congr 1
    conv_lhs => rw [sum_eq_of_finset_lem_101]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.sum_congr rfl fun c _ => (intervalIntegral.integral_const_mul (∏ k, p k (c k)) _).symm,
      ← intervalIntegral.integral_finsetSum fun c _ => by
        obtain ⟨C, hC⟩ := h_step_9688 c τ
        obtain ⟨D, hD⟩ := h_step_9688 c (g ^ j * τ)
        exact (measure_exp_of_measurable_lem (h_step_6425 c τ) (h_step_6425 c _) aux_sym_6653 hC hD).const_mul _]
    refine intervalIntegral.integral_congr fun u _ => ?_
    have aux_sym_10234 : ∑ i, (∑ o ∈ t i, p i o * X i o τ (u - j * Real.log q)) *
        (∑ o ∈ t i, p i o * X i o (g ^ j * τ) u) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Finset.sum_mul_sum]
      refine Finset.sum_eq_zero fun o ho => Finset.sum_eq_zero fun o' ho' => ?_
      have h0 := h_step_17180 i o ho o' ho' _ hd τ (g ^ j * τ) u
      calc p i o * X i o τ (u - j * Real.log q) * (p i o' * X i o' (g ^ j * τ) u)
          = p i o * p i o' * (X i o τ (u - j * Real.log q) * X i o' (g ^ j * τ) u) := by ring
        _ = 0 := by rw [h0, mul_zero]
    have hz2 : ∑ i, ∑ o ∈ t i, p i o * (X i o τ (u - j * Real.log q) * X i o (g ^ j * τ) u) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun o ho => by
        rw [h_step_17180 i o ho o ho _ hd τ (g ^ j * τ) u, mul_zero]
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
          rw [sum_prod_mem_of_finset_lem_40 t p hp1 (fun i o => X i o τ (u - j * Real.log q))
            (fun i o => X i o (g ^ j * τ) u), aux_sym_10234, hz2, hM, hM]
          ring
  have h_step_45233 : ∀ c, integralSumDef_3 T (F c) = ∑ i, integralSumDef_3 T (X i (c i)) := fun c => by
    rw [show F c = fun τ u => ∑ i, X i (c i) τ u from funext fun τ => funext (hF c τ)]
    exact sum_eq_of_finset_lem_129 _ T (fun i => X i (c i)) (fun i _ τ => hXm i (c i) τ) (fun i _ τ => h_step_42629 i (c i) τ)
  have h_step_5088 : ∀ c, aux_sym_127 T (F c) = ∑ i, aux_sym_127 T (X i (c i)) := fun c => by
    rw [show F c = fun τ u => ∑ i, X i (c i) τ u from funext fun τ => funext (hF c τ)]
    exact sum_lem_234 _ T (fun i => X i (c i)) (fun i _ τ => hXm i (c i) τ) (fun i _ τ => h_step_42629 i (c i) τ)
  have h_step_22560 : M = fun τ u => ∑ i, ∑ o ∈ t i, p i o * X i o τ u := funext fun τ => funext (hM τ)
  have h_step_52852 : integralSumDef_3 T M = ∑ i, ∑ o ∈ t i, p i o * integralSumDef_3 T (X i o) := by
    rw [h_step_22560, sum_eq_of_finset_lem_129 Finset.univ T (fun i τ u => ∑ o ∈ t i, p i o * X i o τ u)
      (fun i _ τ => h_step_31370 i τ) (fun i _ τ => h_step_5484 i τ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_eq_of_finset_lem_129 (t i) T (fun o τ u => p i o * X i o τ u) (fun o _ τ => (hXm i o τ).const_mul _)
      (fun o _ τ => h_step_49506 i o τ)]
    exact Finset.sum_congr rfl fun o _ => aux_eq_lem_4385 T (p i o) (X i o)
  have h_step_12974 : aux_sym_127 T M = ∑ i, ∑ o ∈ t i, p i o * aux_sym_127 T (X i o) := by
    rw [h_step_22560, sum_lem_234 Finset.univ T (fun i τ u => ∑ o ∈ t i, p i o * X i o τ u)
      (fun i _ τ => h_step_31370 i τ) (fun i _ τ => h_step_5484 i τ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_lem_234 (t i) T (fun o τ u => p i o * X i o τ u) (fun o _ τ => (hXm i o τ).const_mul _)
      (fun o _ τ => h_step_49506 i o τ)]
    exact Finset.sum_congr rfl fun o _ => aux_eq_lem_3022 T (p i o) (X i o)
  have h_step_4308 : ∑ c ∈ Fintype.piFinset t, ∏ k, p k (c k) = 1 := sum_eq_lem_738 t p hp1
  have aux_sym_4735 : ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * integralSumDef_3 T (F c) = integralSumDef_3 T M := by
    simp_rw [h_step_45233]
    rw [sum_prod_eq_of_finset_lem_18 t p hp1 (fun i o => integralSumDef_3 T (X i o)), h_step_52852]
  have aux_sym_2947 : ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * (integralSumDef_3 T (F c) * aux_sym_127 T (F c)) =
      integralSumDef_3 T M * aux_sym_127 T M -
        ∑ i, (∑ o ∈ t i, p i o * integralSumDef_3 T (X i o)) * (∑ o ∈ t i, p i o * aux_sym_127 T (X i o)) +
        ∑ i, ∑ o ∈ t i, p i o * (integralSumDef_3 T (X i o) * aux_sym_127 T (X i o)) := by
    simp_rw [h_step_45233, h_step_5088]
    rw [sum_prod_mem_of_finset_lem_40 t p hp1 (fun i o => integralSumDef_3 T (X i o)) (fun i o => aux_sym_127 T (X i o)),
      h_step_52852, h_step_12974]
  have aux_sym_3652 : ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * ∑ i, Option.elim (c i) 0 (err i) =
      ∑ i, ∑ s ∈ S i, w i s * err i s := by
    rw [sum_prod_eq_of_finset_lem_18 t p hp1 (fun i o => Option.elim o 0 (err i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ht i, Finset.sum_insertNone]
    simp [hps]
  have hAB : ∀ i, 0 ≤ (∑ o ∈ t i, p i o * integralSumDef_3 T (X i o)) * (∑ o ∈ t i, p i o * aux_sym_127 T (X i o)) := by
    intro i
    rcases le_total 0 T with hT | hT
    · exact mul_nonneg
        (Finset.sum_nonneg fun o ho => mul_nonneg (hp0 i o ho)
          ((aux_le_lem_9792 T (X i o) (h_step_54353 i o)).2.1 hT).1)
        (Finset.sum_nonneg fun o ho => mul_nonneg (hp0 i o ho)
          ((aux_le_lem_9792 T (X i o) (h_step_54353 i o)).2.1 hT).2)
    · exact mul_nonneg_of_nonpos_of_nonpos
        (Finset.sum_nonpos fun o ho => mul_nonpos_of_nonneg_of_nonpos (hp0 i o ho)
          ((aux_le_lem_9792 T (X i o) (h_step_54353 i o)).2.2 hT).1)
        (Finset.sum_nonpos fun o ho => mul_nonpos_of_nonneg_of_nonpos (hp0 i o ho)
          ((aux_le_lem_9792 T (X i o) (h_step_54353 i o)).2.2 hT).2)
  have hW : ∑ i, ∑ o ∈ t i, p i o * (integralSumDef_3 T (X i o) * aux_sym_127 T (X i o)) =
      ∑ i, ∑ s ∈ S i, w i s * (integralSumDef_3 T (auxDef_12545 η φ (aux_sym_5829 i) (num i) s) *
        aux_sym_127 T (auxDef_12545 η φ (aux_sym_5829 i) (num i) s)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hn : X i none = fun _ _ => 0 := funext fun τ => funext (h_step_49382 i τ)
    have hs : ∀ s, X i (some s) = auxDef_12545 η φ (aux_sym_5829 i) (num i) s := fun s =>
      funext fun τ => funext (hXs i s τ)
    rw [ht i, Finset.sum_insertNone, hn]
    simp [hs, hps, integralSumDef_3]
  have hN : (0 : ℝ) ≤ Fintype.card G := Nat.cast_nonneg _
  have h_step_55155 : ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * integralPrimeLogDef_2 sh K0 T (F c) ≤
      ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * (integralSumDef_3 T (F c) * aux_sym_127 T (F c) /
        Fintype.card G + ∑ i, Option.elim (c i) 0 (err i) + R * (1 + integralSumDef_3 T (F c))) :=
    Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left (aux_sym_9943 c hc) (hP0 c hc)
  have hsplit : ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * (integralSumDef_3 T (F c) * aux_sym_127 T (F c) /
        Fintype.card G + ∑ i, Option.elim (c i) 0 (err i) + R * (1 + integralSumDef_3 T (F c))) =
      (∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * (integralSumDef_3 T (F c) * aux_sym_127 T (F c))) /
          Fintype.card G +
        (∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * ∑ i, Option.elim (c i) 0 (err i)) +
        R * (∑ c ∈ Fintype.piFinset t, ∏ k, p k (c k)) +
        R * (∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * integralSumDef_3 T (F c)) := by
    rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  have h_step_3339 : ∑ i, ∑ s ∈ S i, w i s * (err i s +
        integralSumDef_3 T (auxDef_12545 η φ (aux_sym_5829 i) (num i) s) *
          aux_sym_127 T (auxDef_12545 η φ (aux_sym_5829 i) (num i) s) / Fintype.card G) =
      ∑ i, ∑ s ∈ S i, w i s * err i s +
        (∑ i, ∑ s ∈ S i, w i s * (integralSumDef_3 T (auxDef_12545 η φ (aux_sym_5829 i) (num i) s) *
          aux_sym_127 T (auxDef_12545 η φ (aux_sym_5829 i) (num i) s))) / Fintype.card G := by
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  have h_step_33414 : 0 ≤ (∑ i, (∑ o ∈ t i, p i o * integralSumDef_3 T (X i o)) *
      (∑ o ∈ t i, p i o * aux_sym_127 T (X i o))) / Fintype.card G :=
    div_nonneg (Finset.sum_nonneg fun i _ => hAB i) hN
  rw [h_step_47938, h_step_3339, ← h_step_50015]
  refine h_step_55155.trans (le_of_eq_of_le hsplit ?_)
  have e : ∀ x y z n e r m : ℝ, (x - y + z) / n + e + r * 1 + r * m =
      x / n + (e + z / n) + r * (1 + m) - y / n := by
    intros; ring
  rw [h_step_4308, aux_sym_4735, aux_sym_2947, aux_sym_3652, hW, e]
  linarith

end aux_sym_10207.AuxNs1330
