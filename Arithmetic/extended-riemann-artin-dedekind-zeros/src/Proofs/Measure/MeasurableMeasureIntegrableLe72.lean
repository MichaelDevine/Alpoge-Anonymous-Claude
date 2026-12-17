module
public import Proofs.Measure.MeasureIntegralZmodDefs
public import Proofs.Measure.MeasureZmodDistLe70
public import Proofs.Measure.MeasureZmodDist42
public import Proofs.General.LogLe66
public import Proofs.Measure.MeasureZmodExpEq
public import Proofs.Metric.DistNnreal4
public import Proofs.Metric.DistLogNnrealEq5

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem AuxNs38.aux_le_lem_3128 {g : aux_sym_6503} (s : AuxNs38 g) (n : ℕ) :
    (1 - g.η) * integralNnrealFinsetDef_5 n s.aux_sym_3831 ≤ s.expFinsetSumDef_2 := by
  classical
  have hβ := g.fld_2271
  have hη := g.fld_2681
  have h_step_21851 := g.fld_1681
  have hm : ∀ i : ℕ, MeasurableSet (g.aux_sym_2084 i) := fun i => measurableSet_Ioc
  have hle : ∀ i : ℕ, g.β * Real.exp (i * g.η) ≤ g.β * Real.exp ((i + 1) * g.η) := by
    intro i
    have : (i : ℝ) * g.η ≤ (i + 1) * g.η := by nlinarith
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 this) hβ.le
  have hsub : ∀ i : ℕ, g.aux_sym_2084 i ⊆ Set.Ioi 0 := by
    intro i μ hμ
    exact lt_trans (by positivity) hμ.1
  have hI : ∀ i : ℕ, Integrable ((g.aux_sym_2084 i).indicator (fun _ => (1 : ℝ)))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    intro i
    have h : IntegrableOn (fun _ => (1 : ℝ)) (g.aux_sym_2084 i) volume := by
      unfold aux_sym_6503.aux_sym_2084
      exact (continuous_const.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    exact (h.integrable_indicator (hm i)).integrableOn
  have aux_sym_3753 : ∀ i : ℕ, ∫ μ in Set.Ioi (0 : ℝ), (g.aux_sym_2084 i).indicator (fun _ => (1 : ℝ)) μ =
      g.β * Real.exp ((i + 1) * g.η) - g.β * Real.exp (i * g.η) := by
    intro i
    rw [integral_indicator (hm i), Measure.restrict_restrict (hm i), Set.inter_eq_left.mpr (hsub i),
      setIntegral_const]
    simp only [Measure.real, aux_sym_6503.aux_sym_2084, Real.volume_Ioc, smul_eq_mul, mul_one]
    rw [ENNReal.toReal_ofReal (sub_nonneg.2 (hle i))]
  have aux_sym_2202 : ∀ (m : ℕ) (μ : ℝ), (s.aux_sym_3831 m μ : ℝ) = ∑ i ∈ Finset.range g.K,
      (if m < s.f i then (s.φ i : ℝ) else 0) * (g.aux_sym_2084 i).indicator (fun _ => (1 : ℝ)) μ := by
    intro m μ
    simp only [AuxNs38.aux_sym_3831, NNReal.coe_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hμ : μ ∈ g.aux_sym_2084 i <;> split_ifs <;> simp [hμ, Set.indicator_apply]
  have hm1 : ∀ m : ℕ, ∫ μ in Set.Ioi (0 : ℝ), (s.aux_sym_3831 m μ : ℝ) = ∑ i ∈ Finset.range g.K,
      (if m < s.f i then (s.φ i : ℝ) else 0) *
        (g.β * Real.exp ((i + 1) * g.η) - g.β * Real.exp (i * g.η)) := by
    intro m
    simp_rw [aux_sym_2202 m]
    rw [integral_finset_sum _ (fun i _ => (hI i).const_mul _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, aux_sym_3753 i]
  have hD : integralNnrealFinsetDef_5 n s.aux_sym_3831 = ∑ i ∈ Finset.range g.K,
      (∑ m ∈ Finset.range n, if m < s.f i then (s.φ i : ℝ) else 0) *
        (g.β * Real.exp ((i + 1) * g.η) - g.β * Real.exp (i * g.η)) := by
    unfold integralNnrealFinsetDef_5
    simp_rw [hm1]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_mul]
  rw [hD, Finset.mul_sum]
  unfold AuxNs38.expFinsetSumDef_2
  refine Finset.sum_le_sum fun i _ => ?_
  have h_step_45713 : (∑ m ∈ Finset.range n, if m < s.f i then (s.φ i : ℝ) else 0) ≤ (s.f i : ℝ) * s.φ i := by
    have hc : ((Finset.range n).filter (fun m => m < s.f i)).card ≤ s.f i := by
      calc _ ≤ (Finset.range (s.f i)).card := Finset.card_le_card (fun m hm => by
              simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢; exact hm.2)
        _ = s.f i := Finset.card_range _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (NNReal.coe_nonneg _)
  have he := Real.exp_pos ((i : ℝ) * g.η)
  have h1 : Real.exp ((i + 1) * g.η) = Real.exp (i * g.η) * Real.exp g.η := by
    rw [← Real.exp_add]; ring_nf
  have h2 : (1 - g.η) * Real.exp g.η ≤ 1 := by
    have h3 := Real.add_one_le_exp (-g.η)
    have h4 : Real.exp (-g.η) * Real.exp g.η = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos g.η]
  have h_step_2030 : (1 - g.η) * (g.β * Real.exp ((i + 1) * g.η) - g.β * Real.exp (i * g.η)) ≤
      g.η * (g.β * Real.exp (i * g.η)) := by
    rw [h1]
    have h5 := mul_le_mul_of_nonneg_left h2 (le_of_lt (mul_pos hβ he))
    nlinarith [h5]
  have h_step_4851 : 0 ≤ 1 - g.η := by linarith
  have hlen0 := sub_nonneg.2 (hle i)
  have hfφ : 0 ≤ (s.f i : ℝ) * s.φ i := by positivity
  calc (1 - g.η) * ((∑ m ∈ Finset.range n, if m < s.f i then (s.φ i : ℝ) else 0) *
        (g.β * Real.exp ((i + 1) * g.η) - g.β * Real.exp (i * g.η)))
      ≤ (1 - g.η) * (((s.f i : ℝ) * s.φ i) *
        (g.β * Real.exp ((i + 1) * g.η) - g.β * Real.exp (i * g.η))) := by gcongr
    _ = ((s.f i : ℝ) * s.φ i) * ((1 - g.η) *
        (g.β * Real.exp ((i + 1) * g.η) - g.β * Real.exp (i * g.η))) := by ring
    _ ≤ ((s.f i : ℝ) * s.φ i) * (g.η * (g.β * Real.exp (i * g.η))) := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 800000 in
theorem zmod_exp_le_lem_8 (hH : expNnrealDef_4) : ∃ c₂ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (w : AuxNs1686), distDef_18 w.A →
    ∀ (sc : AuxStruct286) (g : aux_sym_6503) (S z : ℝ), aux_sym_7899 c sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (AuxStruct242 : σ → AuxNs38 g) (q Ω : σ → ℕ) [∀ α, NeZero (q α)],
      Frame c' sc g S z N (fun α => (AuxStruct242 α).aux_sym_3831) q Ω → (∀ α i, (AuxStruct242 α).φ i = 1) →
      (∀ α i, (AuxStruct242 α).f i ≤ sc.n) →
    ∀ (J : ∀ α, w.AuxNs3805 sc (q α) (AuxStruct242 α).aux_sym_3831) (A : Finset σ) (Ps : Finset Nat.Primes),
      (∀ P ∈ Ps, 3 * Real.exp (g.K * g.η) ≤ (P : ℝ) ∧ (P : ℝ) ≤ sc.T) →
    ∀ X : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (q k.1), AuxNs2909 (fun ω k => X k ω) →
      -(2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β * S ^ c₂) -
          (∑ P ∈ Ps, Real.log P) * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / S ^ 4 ≤
        ∑ P ∈ Ps, Real.log P * (w.auxDef_10495 P (w.zmodNnrealDef_11 N J X) (w.aux_decl_8 N (expDef_80 sc g) Ω P A X) -
          N * ∑ α ∈ A, (AuxStruct242 α).expFinsetSumDef_2) := by
  classical
  obtain ⟨c₂', aux_sym_6769, hC⟩ := zmod_log_le_lem hH 7
  obtain ⟨cS, h_step_54327⟩ := AuxNs4287.MeasureZmodNs39.zmod_dist_eq_zero_lem_3 hH
  refine ⟨2 * c₂' + 13, aux_sym_6769 + cS + 30, ?_⟩
  intro c' hc' w hI sc g S z hM σ _ _ N AuxStruct242 q Ω _ hF hφ hf J A Ps hPs X hX
  have h_step_4953 : (100 : ℝ) ≤ S := le_trans hM.fld_935 hM.aux_sym_7790
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_45916 : 0 < g.β := g.fld_2271
  have hST : S ^ 30 ≤ sc.T := le_trans (pow_le_pow_right₀ hS1 (by omega)) hM.fld_767
  have h_step_49283 : sc.T ^ (aux_sym_6769 + cS + 30) ≤ g.β := hM.aux_sym_7415.2.2.2.1
  have h_step_9774 : sc.T ^ 30 ≤ g.β := le_trans (pow_le_pow_right₀ aux_sym_9572 (by omega)) h_step_49283
  have h_step_24887 : sc.T ≤ g.β := le_trans (le_self_pow₀ aux_sym_9572 (by norm_num)) h_step_9774
  have h_step_10953 : (1 : ℝ) ≤ g.β := le_trans aux_sym_9572 h_step_24887
  have h_step_17974 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_step_10953 aux_sym_9572
  have h_step_4043 : S ≤ sc.T := le_trans (le_self_pow₀ hS1 (by norm_num)) hST
  have hS2 : S ^ 2 ≤ sc.T := le_trans (pow_le_pow_right₀ hS1 (by norm_num)) hST
  have h_step_10644 : S ^ 20 ≤ (N : ℝ) := hF.aux_sym_3267
  have h_step_35174 : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ hS1) h_step_10644
  have hN1 : 1 ≤ N := by exact_mod_cast h_step_35174
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨α₀⟩⟩
  · have aux_sym_6142 : Fintype.card σ = 0 := Fintype.card_eq_zero
    have hA : A = ∅ := Finset.eq_empty_of_isEmpty A
    have h_step_20499 : w.zmodNnrealDef_11 N J X = 0 := by
      unfold AuxNs1686.zmodNnrealDef_11 AuxNs1686.nnrealFinsetDef
      rw [Finset.univ_eq_empty, finset_eq_zero_lem_4]
    rw [aux_sym_6142, hA, h_step_20499]
    simp [AuxNs1686.auxDef_10495, aux_sym_9833.aux_sym_4556]
  have aux_sym_6640 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨α₀⟩
  have h_step_16911 : (Fintype.card σ : ℝ) ≤ S := hF.card_le
  have h_step_18726 : (0 : ℝ) ≤ z := by linarith [hM.fld_935]
  have h_step_3067 : z ≤ S := hM.aux_sym_7790
  have h_step_36618 : z ≤ sc.T := le_trans h_step_3067 h_step_4043
  have h_step_33949 : (Fintype.card σ : ℝ) ≤ sc.T := le_trans h_step_16911 h_step_4043
  have aux_sym_4735 : 1 ≤ Real.exp (g.K * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.fld_2681.le)
  have aux_sym_2947 : Real.exp (g.K * g.η) ≤ 2 := hM.aux_sym_4968
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.aux_sym_1418
  have hnz : (sc.n : ℝ) ≤ z := hM.aux_sym_9024
  have aux_sym_9449 : 0 ≤ expDef_80 sc g :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h_step_45916.le) (Real.exp_pos _).le
  have h_step_53964 : g.β ≤ expDef_80 sc g := by
    unfold expDef_80
    have : 1 ≤ (sc.n : ℝ) * Real.exp (g.K * g.η) := one_le_mul_of_one_le_of_one_le hn1 aux_sym_4735
    nlinarith
  have aux_sym_4050 : expDef_80 sc g ≤ 2 * z * g.β := by
    unfold expDef_80
    have h1 : (sc.n : ℝ) * Real.exp (g.K * g.η) ≤ z * 2 := mul_le_mul hnz aux_sym_2947 (Real.exp_pos _).le h_step_18726
    nlinarith
  have h_step_13542 : expDef_80 sc g ≤ g.β * sc.T := by
    have h_step_6083 : 2 * z ≤ sc.T := by nlinarith
    nlinarith
  have h_step_40652 : g.β / sc.T ≤ expDef_80 sc g := le_trans (div_le_self h_step_45916.le aux_sym_9572) h_step_53964
  have hRS : AuxNs1240 cS sc g := AuxNs1240.mono (by omega) hM.aux_sym_7415
  have h_step_366 : aux_sym_7899 aux_sym_6769 sc g S z := ⟨AuxNs1240.mono (by omega) hM.aux_sym_7415, hM.fld_935, hM.aux_sym_7790,
      le_trans (pow_le_pow_right₀ hS1 (by omega)) hM.fld_767, hM.aux_sym_9024, hM.log_fld_46, hM.aux_sym_8480, hM.aux_sym_4968, hM.fld_1681,
      le_trans (pow_le_pow_right₀ h_step_17974 (by omega)) hM.fld_2759⟩
  obtain ⟨hU, -⟩ := (aux_iff_lem_1763 (E := fun k ω => X k ω)).mp hX
  have h_step_40752 : (1 : ℝ) ≤ sc.Y := by
    obtain ⟨P₀, h_step_40813, -⟩ := AuxNs26.AuxNs6603.exists sc.ω ((J α₀).names (X (α₀, ⟨0, hN1⟩)) (hU _)) sc.aux_lt_lem_115
    have h7 : (7 : ℝ) ≤ P₀ := by exact_mod_cast sc.ω.aux_sym_9979 P₀ h_step_40813
    linarith [(sc.aux_sym_7862 P₀ h_step_40813).2]
  have h_step_29079 : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ h_step_40752
  have hqm : ∀ c₀ : ℕ, c₀ ≤ c' → ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ q α := fun c₀ hc α =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_step_17974 hc) (by linarith)) (hF.aux_sym_1787 α)
  have h_step_12600 : ∀ α, 1 ≤ Ω α := fun α =>
    Nat.pos_of_dvd_of_pos (hF.fld_1795 α) (Nat.pos_of_ne_zero (NeZero.ne (q α)))
  have h_step_50877 : ∀ α, sc.T ^ cS ≤ Ω α := by
    intro α
    have h1 : sc.Y ^ sc.n * (g.β * sc.T) ^ c' ≤ 2 * sc.T ^ c' * Ω α := le_trans (hF.aux_sym_1787 α) (hF.fld_1643 α)
    have h_step_26039 : 0 < sc.T ^ c' := pow_pos (by linarith) _
    have h_step_28123 : 0 ≤ g.β ^ c' * sc.T ^ c' := mul_nonneg (pow_nonneg h_step_45916.le _) h_step_26039.le
    rw [mul_pow] at h1
    have h2 : g.β ^ c' * sc.T ^ c' ≤ (2 * Ω α) * sc.T ^ c' := by nlinarith
    have h3 : g.β ^ c' ≤ 2 * Ω α := le_of_mul_le_mul_right h2 h_step_26039
    have h4 : g.β ≤ g.β ^ c' := le_self_pow₀ h_step_10953 (by omega)
    have e1 : sc.T ^ (cS + 1) ≤ sc.T ^ (aux_sym_6769 + cS + 30) := pow_le_pow_right₀ aux_sym_9572 (by omega)
    have e2 : 2 * sc.T ^ cS ≤ sc.T ^ (cS + 1) := by
      rw [pow_succ]; nlinarith [pow_pos (by linarith : (0 : ℝ) < sc.T) cS]
    linarith
  have h_step_27604 : ∀ α, (Ω α : ℝ) * sc.T ^ cS ≤ q α := fun α => le_trans (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ aux_sym_9572 (by omega)) (Nat.cast_nonneg _)) (hF.fld_1244 α)
  have he : 100 * sc.e * sc.T ≤ 1 := by
    have h1 : sc.e ≤ (sc.T ^ (aux_sym_6769 + cS + 30))⁻¹ := hM.aux_sym_7415.1.1
    have h_step_13241 : 0 < sc.T ^ (aux_sym_6769 + cS + 30) := pow_pos (by linarith) _
    have h2 : 100 * sc.T ≤ sc.T ^ (aux_sym_6769 + cS + 30) := by
      have : sc.T ^ 2 ≤ sc.T ^ (aux_sym_6769 + cS + 30) := pow_le_pow_right₀ aux_sym_9572 (by omega)
      have h_step_40367 : 100 * sc.T ≤ sc.T ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right h_step_49552 (by linarith)
      linarith
    have h3 : sc.e * sc.T ^ (aux_sym_6769 + cS + 30) ≤ 1 := by
      calc _ ≤ (sc.T ^ (aux_sym_6769 + cS + 30))⁻¹ * sc.T ^ (aux_sym_6769 + cS + 30) := mul_le_mul_of_nonneg_right h1 h_step_13241.le
        _ = 1 := inv_mul_cancel₀ h_step_13241.ne'
    calc 100 * sc.e * sc.T = sc.e * (100 * sc.T) := by ring
      _ ≤ sc.e * sc.T ^ (aux_sym_6769 + cS + 30) := mul_le_mul_of_nonneg_left h2 sc.aux_sym_1729.le
      _ ≤ 1 := h3
  have h_step_27655 : (g.K : ℝ) * g.η ≤ 1 := by linarith [Real.add_one_le_exp ((g.K : ℝ) * g.η)]
  have h_step_45364 : 0 ≤ (g.K : ℝ) * g.η := mul_nonneg (Nat.cast_nonneg _) g.fld_2681.le
  have h_step_53006 : (sc.n : ℝ) * (g.K * g.η) ≤ z := by nlinarith
  have h_step_16745 : (N : ℝ) ^ 10 ≤ sc.T := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg N) hF.aux_sym_9794 10
    rwa [← Real.rpow_natCast (sc.T ^ (1 / 10 : ℝ)) 10, ← Real.rpow_mul (by linarith),
      show (1 / 10 : ℝ) * ((10 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at h
  have hs : ∀ (α : σ) (_ : Nat.Primes), (if α ∈ A then expDef_80 sc g else 0) = 0 ∨
      (g.β / sc.T ≤ (if α ∈ A then expDef_80 sc g else 0) ∧
        (if α ∈ A then expDef_80 sc g else 0) ≤ g.β * sc.T) := by
    intro α _
    by_cases h : α ∈ A
    · right; rw [if_pos h]; exact ⟨h_step_40652, h_step_13542⟩
    · left; rw [if_neg h]
  have h_step_35520 : ∀ (α : σ) (_ : Nat.Primes), (if α ∈ A then expDef_80 sc g else 0) ≤ expDef_80 sc g := by
    intro α _; split_ifs <;> linarith
  have aux_sym_6035 : 0 < ((N : ℝ) ^ 2 * S ^ 10)⁻¹ := inv_pos.2 (mul_pos (pow_pos (by linarith) 2) (pow_pos (by linarith) 10))
  have hδ1 : ((N : ℝ) ^ 2 * S ^ 10)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_step_35174) (one_le_pow₀ hS1))
  let ν : aux_sym_279.AuxNs3 w.A :=
    { supp := Ps
      n := fun ℓ => (w.A.pl ℓ).aux_sym_344 (w.aux_decl_8 N (expDef_80 sc g) Ω ℓ A X)
      aux_sym_10069 := fun ℓ => ((w.A.pl ℓ).dist_nnreal_eq_zero_lem (w.aux_decl_8 N (expDef_80 sc g) Ω ℓ A X) 0).2.1 }
  have h_step_47822 : ∀ P ∈ Ps, ν.n P = (w.A.pl P).aux_sym_344 (aux_sym_4518 Finset.univ fun k : σ × Fin N =>
      (if k.1 ∈ A then expDef_80 sc g else 0).toNNReal • aux_sym_9505 w.A.toAuxStruct53
        (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) := fun P _ => by
    show (w.A.pl P).aux_sym_344 (w.aux_decl_8 N (expDef_80 sc g) Ω P A X) = _
    rw [AuxNs4287.MeasureZmodNs48.zmod_finset_eq_lem_6 w N (expDef_80 sc g) Ω P A X hX]
  obtain ⟨y, hyR, h_step_33282, h_step_27721⟩ := h_step_54327 w hI sc g hRS σ h_step_33949 AuxStruct242 hf (fun _ => g.β * Real.exp (g.K * g.η))
    (fun α => AuxNs4287.MeasureZmodNs48.aux_sym_277 (AuxStruct242 α)) q z (hqm cS (by omega)) hF.log_fld_15 h_step_36618 J (S ^ c₂')
    (g.β * S ^ c₂') (S ^ 7)⁻¹ √((Fintype.card σ : ℝ) * (z + 1)) (one_le_pow₀ hS1)
    (fun X' hX' => hC w sc g S z h_step_366 σ h_step_16911 (fun α => (AuxStruct242 α).aux_sym_3831) hF.tiles q (hqm aux_sym_6769 (by omega)) hF.log_fld_15 J X' hX')
    (fun X' hX' => AuxNs4287.MeasureZmodNs48.card_le_of_nnreal_lem_2 w J hF.tiles h_step_53006 he X' hX')
    Ω h_step_12600 h_step_50877 h_step_27604 Ps (fun P hP => (hPs P hP).2) (fun α _ => if α ∈ A then expDef_80 sc g else 0)
    (fun _ => expDef_80 sc g) hs h_step_35520 (fun _ => aux_sym_9449) (fun _ => h_step_13542) N hN1 ((N : ℝ) ^ 2 * S ^ 10)⁻¹ aux_sym_6035 hδ1 X hX ν rfl h_step_47822
  have h_step_40577 : (w.zmodNnrealDef_11 N J X).aux_sym_181 = 0 :=
    w.eq_zero_of_finset_lem_37 Finset.univ _ fun k _ => (J k.1).mean _ (hU k)
  have h_step_49912 : ∀ P : Nat.Primes, (w.aux_decl_8 N (expDef_80 sc g) Ω P A X).aux_sym_181 = 0 := by
    intro P
    unfold AuxNs1686.aux_decl_8
    exact w.eq_zero_of_finset_lem_37 _ _ fun k _ =>
      (AuxNs4287.MeasureZmodNs48.zmod_eq_zero_of_nnreal_lem w Ω P X hX (fun _ => (expDef_80 sc g).toNNReal) k).1
  have hb : ∀ P ∈ Ps, (w.A.pl P).b y (ν.n P) - (√(N : ℝ) * (S ^ 7)⁻¹ + 4 * (N : ℝ) * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (expDef_80 sc g * √((Fintype.card σ : ℝ) * (N : ℝ) * z)) ≤
      w.auxDef_10495 P (w.zmodNnrealDef_11 N J X) (w.aux_decl_8 N (expDef_80 sc g) Ω P A X) := by
    intro P _
    have hl := dist_le_lem_61 (w.A.pl P) hyR.mean h_step_40577 (ν.aux_sym_10069 P)
    have hd : dist (ν.n P) AuxNs423.o = aux_sym_2804 (w.aux_decl_8 N (expDef_80 sc g) Ω P A X) := by
      show dist ((w.A.pl P).aux_sym_344 (w.aux_decl_8 N (expDef_80 sc g) Ω P A X)) AuxNs423.o = _
      rw [(w.A.pl P).dist_eq_lem_21, aux_eq_lem_12444 (h_step_49912 P)]
    have hn := AuxNs4287.MeasureZmodNs48.card_of_zmod_log_lem w N aux_sym_9449 Ω P A X hX h_step_18726 hF.log_fld_15
    have aux_sym_8200 : dist y (w.zmodNnrealDef_11 N J X) * dist (ν.n P) AuxNs423.o ≤ (√(N : ℝ) * (S ^ 7)⁻¹ + 4 * (N : ℝ) * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (expDef_80 sc g * √((Fintype.card σ : ℝ) * (N : ℝ) * z)) := by
      rw [hd]; exact mul_le_mul h_step_33282 hn (aux_sym_6881 _) (le_trans dist_nonneg h_step_33282)
    have h2 := (abs_le.mp hl).2
    show _ ≤ (w.A.pl P).b (w.zmodNnrealDef_11 N J X) (ν.n P)
    linarith
  have h_step_12033 : 0 ≤ w.d.D y := w.d.aux_sym_3481 hyR.fin
  have h_step_52804 : w.d.aux_sym_7532 ν y = w.d.D y - ∑ P ∈ Ps, Real.log P * (w.A.pl P).b y (ν.n P) := rfl
  have hγ : ∀ P ∈ Ps, ∑ α, ((AuxStruct242 α).aux_sym_5421 (g.β * Real.exp (g.K * g.η)) (if α ∈ A then expDef_80 sc g else 0) P -
      g.β / (2 * sc.T)) = (∑ α ∈ A, (AuxStruct242 α).expFinsetSumDef_2) - (Fintype.card σ : ℝ) * (g.β / (2 * sc.T)) := by
    intro P hP
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    congr 1
    have h1 : ∀ α, (AuxStruct242 α).aux_sym_5421 (g.β * Real.exp (g.K * g.η)) (if α ∈ A then expDef_80 sc g else 0) P =
        if α ∈ A then (AuxStruct242 α).expFinsetSumDef_2 else 0 := by
      intro α
      split_ifs
      · exact AuxNs4287.MeasureZmodNs48.exp_eq_lem_63 sc (AuxStruct242 α) (hf α) (hPs P hP).1
      · exact AuxNs4287.MeasureZmodNs48.aux_eq_zero_lem_785 (AuxStruct242 α) _ _
    rw [Finset.sum_congr rfl fun α _ => h1 α, Finset.sum_ite_mem, Finset.univ_inter]
  have h_step_36059 : ∑ P ∈ Ps, Real.log P * ((N : ℝ) * (∑ α, ((AuxStruct242 α).aux_sym_5421 (g.β * Real.exp (g.K * g.η))
        (if α ∈ A then expDef_80 sc g else 0) P - g.β / (2 * sc.T)) - (S ^ 7)⁻¹ * (10 * expDef_80 sc g * √((Fintype.card σ : ℝ) * z))) -
        (√(N : ℝ) * (√((Fintype.card σ : ℝ) * (z + 1)) + (S ^ 7)⁻¹) + 16 * (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (10 * expDef_80 sc g * √((Fintype.card σ : ℝ) * z))) =
      (∑ P ∈ Ps, Real.log P) * ((N : ℝ) * (((∑ α ∈ A, (AuxStruct242 α).expFinsetSumDef_2) - (Fintype.card σ : ℝ) * (g.β / (2 * sc.T))) - (S ^ 7)⁻¹ * (10 * expDef_80 sc g * √((Fintype.card σ : ℝ) * z))) - (√(N : ℝ) * (√((Fintype.card σ : ℝ) * (z + 1)) + (S ^ 7)⁻¹) + 16 * (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (10 * expDef_80 sc g * √((Fintype.card σ : ℝ) * z))) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun P hP => by rw [hγ P hP]
  rw [h_step_36059] at h_step_27721
  obtain ⟨hE, h_step_53560⟩ := AuxNs4287.LogNs19.aux_sym_9480 c₂' h_step_4953 h_step_18726 h_step_3067 aux_sym_6640 h_step_16911 h_step_10644 h_step_16745 hST h_step_9774 aux_sym_9449 aux_sym_4050
  have h_step_46413 : 0 ≤ (∑ P ∈ Ps, Real.log P) :=
    Finset.sum_nonneg fun P _ => Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have aux_sym_8090 : ∑ P ∈ Ps, Real.log P * (w.A.pl P).b y (ν.n P) - (∑ P ∈ Ps, Real.log P) * ((√(N : ℝ) * (S ^ 7)⁻¹ + 4 * (N : ℝ) * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (expDef_80 sc g * √((Fintype.card σ : ℝ) * (N : ℝ) * z))) ≤
      ∑ P ∈ Ps, Real.log P * w.auxDef_10495 P (w.zmodNnrealDef_11 N J X) (w.aux_decl_8 N (expDef_80 sc g) Ω P A X) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun P hP => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (hb P hP) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
  have hgoal : ∑ P ∈ Ps, Real.log P * (w.auxDef_10495 P (w.zmodNnrealDef_11 N J X) (w.aux_decl_8 N (expDef_80 sc g) Ω P A X) -
      (N : ℝ) * (∑ α ∈ A, (AuxStruct242 α).expFinsetSumDef_2)) = ∑ P ∈ Ps, Real.log P * w.auxDef_10495 P (w.zmodNnrealDef_11 N J X) (w.aux_decl_8 N (expDef_80 sc g) Ω P A X) -
        (∑ P ∈ Ps, Real.log P) * ((N : ℝ) * (∑ α ∈ A, (AuxStruct242 α).expFinsetSumDef_2)) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun P _ => by ring
  have hcast : ((Fintype.card σ * N : ℕ) : ℝ) = (Fintype.card σ : ℝ) * (N : ℝ) := by push_cast; ring
  rw [hgoal, hcast]
  have h_step_7437 := mul_le_mul_of_nonneg_left hE h_step_46413
  have aux_sym_8526 : (∑ P ∈ Ps, Real.log P) * ((N : ℝ) * (((∑ α ∈ A, (AuxStruct242 α).expFinsetSumDef_2) - (Fintype.card σ : ℝ) * (g.β / (2 * sc.T))) - (S ^ 7)⁻¹ * (10 * expDef_80 sc g * √((Fintype.card σ : ℝ) * z))) - (√(N : ℝ) * (√((Fintype.card σ : ℝ) * (z + 1)) + (S ^ 7)⁻¹) + 16 * (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (10 * expDef_80 sc g * √((Fintype.card σ : ℝ) * z))) - (∑ P ∈ Ps, Real.log P) * ((√(N : ℝ) * (S ^ 7)⁻¹ + 4 * (N : ℝ) * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (expDef_80 sc g * √((Fintype.card σ : ℝ) * (N : ℝ) * z))) - (∑ P ∈ Ps, Real.log P) * ((N : ℝ) * (∑ α ∈ A, (AuxStruct242 α).expFinsetSumDef_2)) = -((∑ P ∈ Ps, Real.log P) * ((N : ℝ) * ((Fintype.card σ : ℝ) * (g.β / (2 * sc.T))) + (N : ℝ) * ((S ^ 7)⁻¹ * (10 * expDef_80 sc g * √((Fintype.card σ : ℝ) * z))) + (√(N : ℝ) * (√((Fintype.card σ : ℝ) * (z + 1)) + (S ^ 7)⁻¹) + 16 * (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (10 * expDef_80 sc g * √((Fintype.card σ : ℝ) * z)) + (√(N : ℝ) * (S ^ 7)⁻¹ + 4 * (N : ℝ) * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (expDef_80 sc g * √((Fintype.card σ : ℝ) * (N : ℝ) * z)) )) := by ring
  have aux_sym_4336 : (∑ P ∈ Ps, Real.log P) * ((Fintype.card σ : ℝ) * (N : ℝ)) * g.β / S ^ 4 = (∑ P ∈ Ps, Real.log P) * ((Fintype.card σ : ℝ) * (N : ℝ) * g.β / S ^ 4) := by ring
  linarith

end aux_sym_10207
