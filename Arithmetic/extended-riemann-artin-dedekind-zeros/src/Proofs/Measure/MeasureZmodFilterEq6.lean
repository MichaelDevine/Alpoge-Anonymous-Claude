module

public import Proofs.Measure.MeasureFilterExp5
public import Proofs.Measure.MeasureZmodFilterLe14
public import Proofs.Measure.MeasurableMeasureFilterEq12
public import Proofs.Measure.MeasurableMeasureIntegrable95

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.MeasureZmodNs80

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

variable {w : aux_sym_9833.AuxNs1686}

private theorem filter_eq_lem (g : aux_sym_6503) (i₀ kl aux_sym_2565 : ℕ) :
    AuxNs5754.auxDef_568 g i₀ kl aux_sym_2565 = aux_sym_10207.Filter.auxDef_568 g i₀ kl aux_sym_2565 := by
  have hf : Monotone fun i : ℕ => g.β * Real.exp ((i : ℝ) * g.η) := fun a b hab =>
    mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) g.fld_2681.le)) g.fld_2271.le
  have h := hf.biUnion_Ico_Ioc_map_succ (i₀ - kl) (i₀ + aux_sym_2565)
  unfold AuxNs5754.auxDef_568 aux_sym_10207.Filter.auxDef_568
  rw [← h]
  ext x
  simp only [Set.mem_iUnion, Finset.mem_Ico, Set.mem_Ico, aux_sym_6503.aux_sym_2084, Order.succ_eq_add_one, Nat.cast_add,
    Nat.cast_one, exists_prop]

private theorem card_le_of_nnreal_lem_20 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    {F M : ℝ} (Y : ∀ α, AuxStruct302 w (Γ α)) (c : σ → ℝ≥0) (hc : ∀ α, (c α : ℝ) ≤ M)
    (hY : ∀ α (Z : aux_sym_1797 → Γ α), AuxNs2909 Z → aux_sym_2804 ((Y α).Y Z) ≤ F) (X : aux_sym_1797 → ∀ α, Γ α) (hX : AuxNs2909 X) :
    aux_sym_2804 ((AuxStruct302.aux_decl_151 fun α => AuxStruct302.smul (c α) (Y α)).Y X) ≤ Fintype.card σ * (M * F) := by
  show aux_sym_2804 (aux_sym_4518 Finset.univ fun α => (c α) • (Y α).Y fun o => X o α) ≤ _
  refine (aux_sym_10207.AuxNs5264.sum_le_of_finset_lem_42 _ _).trans ?_
  have h_step_6166 := ((aux_iff_lem_1763 (E := fun α o => X o α)).mp hX).1
  calc ∑ α, aux_sym_2804 (c α • (Y α).Y fun o => X o α) ≤ ∑ _α : σ, M * F := by
        refine Finset.sum_le_sum fun α _ => ?_
        rw [aux_eq_lem_14871]
        exact mul_le_mul (hc α) (hY α _ (h_step_6166 α)) (aux_sym_6881 _) (le_trans (NNReal.coe_nonneg _) (hc α))
    _ = Fintype.card σ * (M * F) := by simp

private theorem aux_le_lem_1310 (m i : ℕ) : (((m : ℝ≥0) - (i : ℝ≥0) : ℝ≥0) : ℝ) ≤ m := by
  have h : (m : ℝ≥0) - (i : ℝ≥0) ≤ m := tsub_le_self
  exact_mod_cast h

private theorem card_le_of_nnreal_lem_4 {sc : AuxStruct286} {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)]
    {a : ℕ → ℝ → ℝ≥0} (J : ∀ i, w.AuxNs3805 sc (Q i) a) {F : ℝ}
    (aux_sym_5952 : ∀ i (Z : aux_sym_1797 → ZMod (Q i)), AuxNs2909 Z → aux_sym_2804 ((J i).Y Z) ≤ F) (v : AuxNs269)
    (X : aux_sym_1797 → aux_sym_2880 (κ := κ) Q) (hX : AuxNs2909 X) :
    aux_sym_2804 ((nnrealDef_22 (κ := κ) J v).Y X) ≤ (Fintype.card (AuxStruct196 κ m) : ℝ) * (m * F) := by
  cases v with
  | some b =>
    exact card_le_of_nnreal_lem_20 (fun α : AuxStruct196 κ m => (J α.2).toAuxStruct96.toAuxStruct302) (fun α => (m : ℝ≥0) - (α.2 : ℕ))
      (fun α => aux_le_lem_1310 m α.2) (fun α Z aux_sym_5944 => aux_sym_5952 α.2 Z aux_sym_5944) (fun o => aux_decl_229 b (X o))
      (AuxNs207.aux_lem_24513 (aux_lem_11283 (aux_bijective_lem_53 b)) X hX)
  | none =>
    exact card_le_of_nnreal_lem_20 (fun α : AuxStruct196 κ m => (J (Fin.rev α.2)).toAuxStruct96.toAuxStruct302)
      (fun α => (m : ℝ≥0) - (α.2 : ℕ)) (fun α => aux_le_lem_1310 m α.2)
      (fun α Z aux_sym_5944 => aux_sym_5952 (Fin.rev α.2) Z aux_sym_5944) (fun o => zmodDef_267 (X o))
      (AuxNs207.aux_lem_24513 (aux_lem_11283 aux_bijective_lem_32) X hX)

private theorem le_of_zmod_nnreal_lem_10 {sc : AuxStruct286} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (hT : aux_sym_7357.auxDef_12108 sc)
    (J : w.AuxNs3805 sc q a) {X : aux_sym_1797 → ZMod q} (hX : AuxNs2909 X) :
    aux_sym_2804 (J.Y X) ^ 2 ≤ integralNnrealFinsetDef sc.n a a + 100 := by
  have h := AuxNs1686.AuxNs3805.le_of_nnreal_lem_24 w J hX
  obtain ⟨aux_sym_9572, -, he⟩ := hT
  have h_step_41466 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) aux_sym_9572
  have h_step_50869 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) aux_sym_9572
  have he1 : sc.e ≤ sc.T⁻¹ := by
    refine he.trans ?_
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le h_step_50869 (by norm_num)
  have h_step_14050 : sc.e * sc.T ≤ 1 := by
    calc sc.e * sc.T ≤ sc.T⁻¹ * sc.T := mul_le_mul_of_nonneg_right he1 h_step_41466.le
      _ = 1 := inv_mul_cancel₀ h_step_41466.ne'
  have h2 := (abs_le.mp h).2
  nlinarith

theorem le_of_nnreal_indicator_lem_2 {w : aux_sym_9833.AuxNs1686} {sc sc' : AuxStruct286} {g : aux_sym_6503} {C c : ℕ} {ε Θ : ℝ} {r κ m N : ℕ} {ϖ : ℝ≥0}
    {i₀ kl aux_sym_2565 : ℕ} (hS : AuxNs6858 C c sc g ε Θ r κ m N ϖ i₀ kl aux_sym_2565) (hT' : aux_sym_7357.auxDef_12108 sc') (hn : sc'.n = m)
    (hϖ : (40 : ℝ) ≤ ϖ) (R' : ℕ) {Q' : Fin (m + 1) → ℕ} [∀ i, NeZero (Q' i)]
    (K : ∀ i, w.AuxNs3805 sc' (Q' i) (Cone.auxDef_5939 sc'.n ((auxDef_568 g i₀ kl aux_sym_2565).indicator fun _ => (1 : ℝ≥0))))
    (B : aux_sym_1797 → aux_sym_2880 (κ := κ) Q') (hB : AuxNs2909 B) :
    aux_sym_2804 ((nnrealDef_97 (κ := κ) ϖ R' K).Y B) ≤ Θ ^ 6 := by
  have hΘ := hS.aux_sym_1209
  have h_step_23845 : (0 : ℝ) ≤ Θ := by linarith
  have h_step_2318 : 0 < ϖ := by exact_mod_cast (show (0 : ℝ) < ϖ by linarith)
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.fld_1062) hS.r_le
  have hκ : (κ : ℝ) ≤ Θ := hS.fld_2473
  have h_step_8739 : integralNnrealFinsetDef sc'.n (Cone.auxDef_5939 sc'.n ((auxDef_568 g i₀ kl aux_sym_2565).indicator fun _ => (1 : ℝ≥0)))
      (Cone.auxDef_5939 sc'.n ((auxDef_568 g i₀ kl aux_sym_2565).indicator fun _ => (1 : ℝ≥0))) ≤ Θ * Θ := by
    have h := aux_sym_10207.AuxNs5264.aux_le_lem_3197 (g := g) (m := sc'.n) (n := sc'.n) (i₀ := i₀) le_rfl hS.aux_sym_6709
      hS.ε_pos hS.aux_sym_4997 hS.log_fld_28 hS.aux_sym_9750
    rw [filter_eq_lem] at h
    refine h.trans ?_
    rw [hn]
    exact mul_le_mul hm hS.fld_1960 (inv_nonneg.mpr hS.ε_pos.le) h_step_23845
  have hK : ∀ i (Z : aux_sym_1797 → ZMod (Q' i)), AuxNs2909 Z → aux_sym_2804 ((K i).Y Z) ≤ 2 * Θ := by
    intro i Z aux_sym_5944
    have h := le_of_zmod_nnreal_lem_10 hT' (K i) aux_sym_5944
    have h0 := aux_sym_6881 ((K i).Y Z)
    nlinarith
  have hcard : (Fintype.card (AuxStruct196 κ m) : ℝ) ≤ 2 * Θ ^ 2 := by
    simp only [AuxStruct196, Fintype.card_prod, Fintype.card_fin]
    push_cast
    nlinarith
  have hH : ∀ v (X : aux_sym_1797 → aux_sym_2880 (κ := κ) Q'), AuxNs2909 X → aux_sym_2804 ((nnrealDef_22 (κ := κ) K v).Y X) ≤ 4 * Θ ^ 4 := by
    intro v X hX
    refine (card_le_of_nnreal_lem_4 K hK v X hX).trans ?_
    have h1 : (m : ℝ) * (2 * Θ) ≤ Θ * (2 * Θ) := mul_le_mul_of_nonneg_right hm (by linarith)
    calc (Fintype.card (AuxStruct196 κ m) : ℝ) * (m * (2 * Θ)) ≤ (2 * Θ ^ 2) * (Θ * (2 * Θ)) :=
          mul_le_mul hcard h1 (by positivity) (by positivity)
      _ = 4 * Θ ^ 4 := by ring
  have hC := aux_sym_10207.AuxNs5264.le_of_nnreal_lem_28 h_step_2318 R' (fun v => nnrealDef_22 (κ := κ) K v) hH B hB
  have h_step_26491 : aux_sym_2804 ((nnrealDef_97 (κ := κ) ϖ R' K).Y B) ≤ aux_sym_2804 ((nnrealDef_221 ϖ R' fun v => nnrealDef_22 (κ := κ) K v).Y B) :=
    aux_sym_10207.AuxNs5264.le_of_nnreal_lem_189 _ hB.1 ((nnrealDef_221 ϖ R' fun v => nnrealDef_22 (κ := κ) K v).fix B hB)
  have h_step_43846 : (2 : ℝ) / ϖ + 22 / ϖ ≤ 1 := by
    rw [show (2 : ℝ) / ϖ + 22 / ϖ = 24 / ϖ by ring, div_le_one (by linarith)]
    linarith
  have h_step_26633 : 1 ≤ Θ ^ 4 := one_le_pow₀ (by linarith)
  have aux_sym_10106 : Θ ^ 6 = Θ ^ 2 * Θ ^ 4 := by ring
  have h_step_8675 : 10000 ≤ Θ ^ 2 := by nlinarith
  have h7 : 10000 * Θ ^ 4 ≤ Θ ^ 2 * Θ ^ 4 := mul_le_mul_of_nonneg_right h_step_8675 (by linarith)
  linarith

end aux_sym_10207.Filter.MeasureZmodNs80
