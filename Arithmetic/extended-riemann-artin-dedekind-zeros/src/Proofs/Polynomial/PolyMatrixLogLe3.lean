module

public import Proofs.Polynomial.PolyMatrixFinset11
public import Proofs.Polynomial.PolyMatrixLog2
public import Proofs.Measure.MeasureIntegrableIntegral86
public import Proofs.Polynomial.PolyMatrixLogEq
public import Proofs.Polynomial.PolyMatrixLog4
public import Proofs.Polynomial.PolyMatrixDet39
public import Proofs.Measure.MeasureIntegrableIntegralLe35

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial aux_sym_10020

namespace AuxNs6776

theorem log_finset_le_lem_5 {k ν : ℕ} (hk : 1 ≤ k) :
    ∑ s ∈ Finset.range ν, aux_sym_9945 (12 * k * 2 ^ s) ≤ 60 * k * (2 : ℝ) ^ ν * Real.log (2 * k * (2 : ℝ) ^ ν) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hR : (1 : ℝ) ≤ (2 : ℝ) ^ ν := one_le_pow₀ (by norm_num)
  have hL : Real.log 2 ≤ Real.log (2 * k * (2 : ℝ) ^ ν) :=
    Real.log_le_log (by norm_num) (by nlinarith)
  have h_step_5574 : Real.log 12 ≤ 4 * Real.log 2 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have h_step_12338 : ∀ s ∈ Finset.range ν, aux_sym_9945 (12 * k * 2 ^ s) ≤
      12 * k * (2 : ℝ) ^ s * (5 * Real.log (2 * k * (2 : ℝ) ^ ν)) := by
    intro s hs
    have hs' : s < ν := Finset.mem_range.1 hs
    have h2s : (2 : ℝ) ^ s ≤ (2 : ℝ) ^ ν := pow_le_pow_right₀ (by norm_num) hs'.le
    unfold aux_sym_9945
    push_cast
    have hle : Real.log (2 * (12 * k * 2 ^ s)) ≤ 5 * Real.log (2 * k * (2 : ℝ) ^ ν) := by
      have e : (2 : ℝ) * (12 * k * 2 ^ s) = 12 * (2 * k * 2 ^ s) := by ring
      rw [e, Real.log_mul (by norm_num) (by positivity)]
      have : Real.log (2 * k * 2 ^ s) ≤ Real.log (2 * k * (2 : ℝ) ^ ν) :=
        Real.log_le_log (by positivity) (by nlinarith)
      linarith
    have h0 : (0 : ℝ) ≤ 12 * k * 2 ^ s := by positivity
    exact mul_le_mul_of_nonneg_left hle h0
  calc ∑ s ∈ Finset.range ν, aux_sym_9945 (12 * k * 2 ^ s)
      ≤ ∑ s ∈ Finset.range ν, 12 * k * (2 : ℝ) ^ s * (5 * Real.log (2 * k * (2 : ℝ) ^ ν)) :=
        Finset.sum_le_sum h_step_12338
    _ = 60 * k * (∑ s ∈ Finset.range ν, (2 : ℝ) ^ s) * Real.log (2 * k * (2 : ℝ) ^ ν) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => by ring
    _ ≤ 60 * k * (2 : ℝ) ^ ν * Real.log (2 * k * (2 : ℝ) ^ ν) := by
        have h_step_54523 : ∑ s ∈ Finset.range ν, (2 : ℝ) ^ s ≤ (2 : ℝ) ^ ν := by
          have := geom_sum_eq (x := (2 : ℝ)) (by norm_num) ν
          rw [this]; norm_num
        have h_step_46413 : 0 ≤ Real.log (2 * k * (2 : ℝ) ^ ν) := le_trans (Real.log_nonneg (by norm_num)) hL
        have : (0 : ℝ) ≤ 60 * k := by positivity
        gcongr

theorem log_le_lem_288 {k R : ℕ} (hk : 1 ≤ k) (hR : 1 ≤ R) : aux_sym_9945 (6 * k) ≤ 24 * k * R * Real.log (2 * k * R) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hL : Real.log 2 ≤ Real.log (2 * k * R) := Real.log_le_log (by norm_num) (by nlinarith)
  have h_step_7659 : Real.log 6 ≤ 3 * Real.log 2 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  unfold aux_sym_9945
  push_cast
  have e : (2 : ℝ) * (6 * k) = 6 * (2 * k) := by ring
  rw [e, Real.log_mul (by norm_num) (by positivity)]
  have h1 : Real.log (2 * k) ≤ Real.log (2 * k * R) := Real.log_le_log (by positivity) (by nlinarith)
  have h2 : 0 ≤ Real.log (2 * k * R) := le_trans (Real.log_nonneg (by norm_num)) hL
  have h3 : Real.log 6 + Real.log (2 * k) ≤ 4 * Real.log (2 * k * R) := by linarith
  have h4 : 6 * (k : ℝ) * (Real.log 6 + Real.log (2 * k)) ≤ 6 * k * (4 * Real.log (2 * k * R)) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  have h5 : 24 * (k : ℝ) * Real.log (2 * k * R) ≤ 24 * k * R * Real.log (2 * k * R) := by
    have : (0 : ℝ) ≤ 24 * k * Real.log (2 * k * R) := by positivity
    nlinarith
  linarith

theorem log_sum_le_lem_39 : ∃ C : ℝ, ∀ (A : aux_sym_279) (d : AuxNs273 A) (k : ℕ) (E : AuxNs3693 A k) (node : Fin k → ℤ) (H R ν : ℕ),
    1 ≤ k → Function.Injective node → 1 ≤ H → (∀ v, |node v| ≤ H) → (∀ v, E.aux_sym_9587 v = aux_sym_3825 (node v)) →
    (∀ v, E.R v = R) → R = 2 ^ ν →
      d.D (E.aux_sym_347 (1, 0)) ≤ ∑ v, d.D (E.z v) + C * k * Real.log (2 * H) * ∑ v, aux_sym_2804 (E.z v) ^ 2 +
        C * k * R * Real.log (2 * k * R) := by
  obtain ⟨aux_sym_2246, aux_sym_2752, hD⟩ := log_finset_le_lem_34
  obtain ⟨aux_sym_8862, aux_sym_8179, hB⟩ := log_sum_le_lem_72
  obtain ⟨aux_sym_6164, hF⟩ := log_le_lem_727
  refine ⟨61 * aux_sym_2246 + 25 * aux_sym_8862 + |aux_sym_6164|, fun A d k E node H R ν hk hinj hH hn h_step_5611 h_step_37551 h_step_51283 => ?_⟩
  subst h_step_51283
  have hz : ∀ v, AuxNs2652 (E.z v) (2 ^ ν) := fun v => by
    have h := E.int v
    rwa [h_step_37551 v] at h
  have hfin : ∀ v, A.AuxNs1526 (E.z v) := E.fin
  have h_step_47210 : (0 : ℝ) ≤ Real.log (2 * H) :=
    Real.log_nonneg (by have h1 : (1 : ℝ) ≤ H := (by exact_mod_cast hH); linarith)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have aux_sym_5024 : ∀ t, AuxNs5395 node d (2 ^ t) (aux_sym_2956 E.z (2 ^ t)) ≤ AuxNs5395 node d 1 (aux_sym_2956 E.z 1) +
      ∑ s ∈ Finset.range t, (aux_sym_2246 * k * ((2 ^ s : ℕ) : ℝ) * Real.log (2 * H) *
        ∑ v, ∑ i ∈ Finset.Ioc (2 ^ s : ℕ) (2 * 2 ^ s),
          (aux_sym_3844.aux_sym_6360 ((E.z v).step (i : ℝ)) + 1 - aux_sym_3844.aux_sym_6360 ((E.z v).step (1 - (i : ℝ)))) +
        aux_sym_2246 * aux_sym_9945 (12 * k * 2 ^ s)) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ]
      have h := hD A d k node H (2 ^ t) E.z hinj hH hn Nat.one_le_two_pow hfin
      have e : (2 : ℕ) ^ (t + 1) = 2 * 2 ^ t := pow_succ' 2 t
      rw [e]
      linarith [h, ih]
  have hdy : ∑ s ∈ Finset.range ν, ((2 ^ s : ℕ) : ℝ) * ∑ v, ∑ i ∈ Finset.Ioc (2 ^ s : ℕ) (2 * 2 ^ s),
      (aux_sym_3844.aux_sym_6360 ((E.z v).step (i : ℝ)) + 1 - aux_sym_3844.aux_sym_6360 ((E.z v).step (1 - (i : ℝ)))) ≤
      ∑ v, aux_sym_2804 (E.z v) ^ 2 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun v _ => ?_
    have h := finset_sum_le_lem_140 (hz v) ν
    have e : ∀ t : ℕ, (2 : ℕ) ^ (t + 1) = 2 * 2 ^ t := fun t => pow_succ' 2 t
    simp only [e] at h
    simp_rw [← Finset.mul_sum]
    push_cast
    exact h
  have hsplit : ∑ s ∈ Finset.range ν, (aux_sym_2246 * k * ((2 ^ s : ℕ) : ℝ) * Real.log (2 * H) *
        ∑ v, ∑ i ∈ Finset.Ioc (2 ^ s : ℕ) (2 * 2 ^ s),
          (aux_sym_3844.aux_sym_6360 ((E.z v).step (i : ℝ)) + 1 - aux_sym_3844.aux_sym_6360 ((E.z v).step (1 - (i : ℝ)))) +
        aux_sym_2246 * aux_sym_9945 (12 * k * 2 ^ s)) =
      aux_sym_2246 * k * Real.log (2 * H) * ∑ s ∈ Finset.range ν, ((2 ^ s : ℕ) : ℝ) * ∑ v, ∑ i ∈ Finset.Ioc (2 ^ s : ℕ) (2 * 2 ^ s),
          (aux_sym_3844.aux_sym_6360 ((E.z v).step (i : ℝ)) + 1 - aux_sym_3844.aux_sym_6360 ((E.z v).step (1 - (i : ℝ)))) +
        aux_sym_2246 * ∑ s ∈ Finset.range ν, aux_sym_9945 (12 * k * 2 ^ s) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ => by ring
  have h_step_36023 : (0 : ℝ) ≤ aux_sym_2246 * k * Real.log (2 * H) := by positivity
  have hA := mul_le_mul_of_nonneg_left hdy h_step_36023
  have hM := mul_le_mul_of_nonneg_left (log_finset_le_lem_5 (ν := ν) hk) aux_sym_2752
  have hbase := hB A d k node H (2 ^ ν) E.z hinj hH hn hfin hz
  have h_step_16163 := mul_le_mul_of_nonneg_left (log_le_lem_288 hk (Nat.one_le_two_pow (n := ν))) aux_sym_8179
  have h_step_24349 := hF A d k E node (2 ^ ν) hk hinj h_step_5611 h_step_37551 Nat.one_le_two_pow
  have aux_sym_8921 := sum_eq_lem_40 d E h_step_37551
  have h_step_33449 : AuxNs5395 node d (2 ^ ν) (aux_sym_2956 E.z (2 ^ ν)) =
      d.deg (aux_sym_2956 E.z (2 ^ ν)) - d.deg (pull node (2 ^ ν) (aux_sym_2956 E.z (2 ^ ν))) := rfl
  have hst := aux_sym_5024 ν
  rw [hsplit] at hst
  have hS : (0 : ℝ) ≤ ∑ v, aux_sym_2804 (E.z v) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
  have hE : (0 : ℝ) ≤ k * ((2 ^ ν : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ ν : ℕ) : ℝ)) := by
    have : (1 : ℝ) ≤ ((2 ^ ν : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    have : (0 : ℝ) ≤ Real.log (2 * k * ((2 ^ ν : ℕ) : ℝ)) := Real.log_nonneg (by nlinarith)
    positivity
  have aux_sym_2909 : aux_sym_6164 * k * ((2 ^ ν : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ ν : ℕ) : ℝ)) ≤
      |aux_sym_6164| * (k * ((2 ^ ν : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ ν : ℕ) : ℝ))) := by
    rw [show aux_sym_6164 * k * ((2 ^ ν : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ ν : ℕ) : ℝ)) =
      aux_sym_6164 * (k * ((2 ^ ν : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ ν : ℕ) : ℝ))) by ring]
    exact mul_le_mul_of_nonneg_right (le_abs_self aux_sym_6164) hE
  have hT : (0 : ℝ) ≤ k * Real.log (2 * H) * ∑ v, aux_sym_2804 (E.z v) ^ 2 := by positivity
  push_cast at h_step_24349 hA hM hbase h_step_16163 hst aux_sym_2909 hE ⊢
  nlinarith [h_step_24349, hA, hM, hbase, h_step_16163, hst, aux_sym_2909, hE, hT, aux_sym_8921, h_step_33449, abs_nonneg aux_sym_6164]

theorem log_sum_le_lem_41 : ∃ C : ℝ, ∀ (A : aux_sym_279) (d : AuxNs273 A) (k : ℕ) (E : AuxNs3693 A k) (node : Fin k → ℤ) (H R : ℕ),
    1 ≤ k → Function.Injective node → 1 ≤ H → (∀ v, |node v| ≤ H) → (∀ v, E.aux_sym_9587 v = aux_sym_3825 (node v)) →
    (∀ v, E.R v = R) → 1 ≤ R →
      d.D (E.aux_sym_347 (1, 0)) ≤ ∑ v, d.D (E.z v) + C * k * Real.log (2 * H) * ∑ v, aux_sym_2804 (E.z v) ^ 2 +
        C * k * R * Real.log (2 * k * R) := by
  obtain ⟨C, hC⟩ := log_sum_le_lem_39
  refine ⟨4 * |C|, fun A d k E node H R hk hinj hH hn h_step_5611 h_step_37551 hR => ?_⟩
  have hR1 : R ≤ 2 ^ (Nat.log 2 R + 1) := (Nat.lt_pow_succ_log_self (by norm_num) R).le
  have h_step_2433 : 2 ^ (Nat.log 2 R + 1) ≤ 2 * R := by
    have := Nat.pow_log_le_self 2 (by omega : R ≠ 0)
    rw [pow_succ']
    omega
  have hint : ∀ v, AuxNs2652 (E.z v) (2 ^ (Nat.log 2 R + 1)) := fun v => by
    have h := E.int v
    rw [h_step_37551 v] at h
    exact h.mono hR1
  let E' : AuxNs3693 A k := ⟨aux_sym_10033.AuxNs6545.auxDef_9698 E.toAuxStruct29 (fun _ => 2 ^ (Nat.log 2 R + 1)) hint, E.aux_sym_9587, E.cast,
    E.one, E.fin, E.H, E.bound⟩
  have h := hC A d k E' node H (2 ^ (Nat.log 2 R + 1)) (Nat.log 2 R + 1) hk hinj hH hn h_step_5611 (fun _ => rfl) rfl
  have hoff : E.aux_sym_10349 (1, 0) := by
    refine ⟨by simp, fun v => ?_⟩
    simp [aux_sym_10033.AuxStruct29.aux_sym_378, E.cast v, h_step_5611 v, aux_sym_3825, aux_sym_9362]
  have h_step_23817 : E.aux_sym_347 (1, 0) = E'.aux_sym_347 (1, 0) := by
    rw [← E.toAuxStruct29.aux_eq_lem_13012 hoff, ← aux_sym_10033.AuxNs6545.aux_eq_lem_10511 E.toAuxStruct29 (fun _ => 2 ^ (Nat.log 2 R + 1)) hint (1, 0)]
    exact E'.toAuxStruct29.aux_eq_lem_13012 hoff
  have h' : d.D (E.aux_sym_347 (1, 0)) ≤ ∑ v, d.D (E.z v) + C * k * Real.log (2 * H) * ∑ v, aux_sym_2804 (E.z v) ^ 2 +
      C * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ)) := by
    rw [h_step_23817]
    exact h
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_step_33797 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hp1 : (R : ℝ) ≤ ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ) := by exact_mod_cast hR1
  have hp2 : ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ) ≤ 2 * R := by exact_mod_cast h_step_2433
  have h_step_47210 : (0 : ℝ) ≤ Real.log (2 * H) :=
    Real.log_nonneg (by have h1 : (1 : ℝ) ≤ H := (by exact_mod_cast hH); linarith)
  have hS : (0 : ℝ) ≤ ∑ v, aux_sym_2804 (E.z v) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
  have h_step_14704 : Real.log 2 ≤ Real.log (2 * k * R) := Real.log_le_log (by norm_num) (by nlinarith)
  have aux_sym_5417 : Real.log (2 * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ)) ≤ 2 * Real.log (2 * k * R) := by
    have e1 : Real.log (2 * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ)) ≤ Real.log (2 * (2 * k * R)) :=
      Real.log_le_log (by positivity) (by nlinarith)
    rw [Real.log_mul (x := 2) (y := 2 * (k : ℝ) * R) (by norm_num) (by positivity)] at e1
    linarith
  have h_step_45122 : 0 ≤ Real.log (2 * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ)) :=
    Real.log_nonneg (by nlinarith)
  have a1 : C * k * Real.log (2 * H) * ∑ v, aux_sym_2804 (E.z v) ^ 2 ≤
      4 * |C| * k * Real.log (2 * H) * ∑ v, aux_sym_2804 (E.z v) ^ 2 := by
    have hX : (0 : ℝ) ≤ k * Real.log (2 * H) * ∑ v, aux_sym_2804 (E.z v) ^ 2 := by positivity
    have hc : C ≤ 4 * |C| := by linarith [le_abs_self C, abs_nonneg C]
    have := mul_le_mul_of_nonneg_right hc hX
    linarith
  have a2 : C * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ)) ≤
      4 * |C| * k * R * Real.log (2 * k * R) := by
    have h_step_33655 : (0 : ℝ) ≤ k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ) *
        Real.log (2 * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ)) := by positivity
    have hY : k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ)) ≤
        k * (2 * R) * (2 * Real.log (2 * k * R)) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hp2 (by positivity)) aux_sym_5417 h_step_45122 (by positivity)
    have aux_sym_8407 := mul_le_mul_of_nonneg_right (le_abs_self C) h_step_33655
    have aux_sym_6691 := mul_le_mul_of_nonneg_left hY (abs_nonneg C)
    nlinarith [aux_sym_8407, aux_sym_6691]
  linarith [h', a1, a2]

end AuxNs6776

end aux_sym_10207.aux_sym_4778
