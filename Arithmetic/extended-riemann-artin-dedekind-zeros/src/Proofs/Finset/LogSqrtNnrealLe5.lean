module

public import Proofs.General.ExpLogNnrealDefs5
public import Proofs.ZMod.ZmodLogSqrt3
public import Proofs.Measure.MeasureIntegralZmodDefs
public import Proofs.Measure.MeasureZmodLog14
public import Proofs.General.SqrtLe4
public import Proofs.Finset.SqrtFinsetCardEq
public import Proofs.Measure.MeasureIntegralExpLe3
public import Proofs.Finset.ExpLogNnreal7
public import Proofs.General.Nnreal43
public import Proofs.Measure.MeasurableMeasureExp12

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs819

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455 aux_sym_10207.AuxNs259

open Classical

set_option maxHeartbeats 800000 in
theorem log_sqrt_le_lem_80 : ∀ (c₀ : ℕ) (CA : ℝ), ∃ (h_step_15061 : ℕ) (C : ℝ), 2 ≤ C ∧ CA ≤ C ∧ ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c →
    ∀ (Θ B x : ℝ) (w : AuxNs1686) (sc : AuxStruct286) (h η : ℝ) (n m r : ℕ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (N' eq eq₂ q₃ : ℕ) (k₀ : ℤ) (a b : σ → aux_sym_2427) (D R o e U δ δ₁ aux_sym_10453 h_step_45206 em : ℝ),
    AuxNs327 ce c Θ B x sc h η n m r σ N' eq eq₂ q₃ k₀ a b D R o e U δ δ₁ aux_sym_10453 h_step_45206 em →
    ∀ q' : σ → ℕ, (∀ i, q' i = 2 ^ (5 * sc.n)) →
    ∀ R₀ D₀ h_step_41578 ε : ℝ,
      R₀ = 10 * Real.sqrt N' * (3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1) * Real.log sc.T →
      D₀ = N' * D + sc.T ^ 5 * Real.log ((h * sc.T) ^ 2) → h_step_41578 = Real.sqrt N' * o + 1 / sc.T → ε = e + 2 / sc.T →
    (1 ≤ 3 * Real.sqrt ((m + 1) * Fintype.card σ) + o ∧ R ≤ sc.T ∧ (N' : ℝ) ≤ sc.T ∧
        N' * D ≤ (h * sc.T) ^ 2 / 10 ^ 9 ∧ R ^ 2 ≤ N') ∧
      (1 ≤ R₀ ∧ R₀ ≤ sc.T ∧ 0 ≤ D₀ ∧ D₀ ≤ h * sc.T ∧ 0 ≤ h_step_41578 ∧ h_step_41578 ≤ ((2 * Θ) ^ 10)⁻¹ ∧ 0 ≤ ε ∧ ε ≤ 1) ∧
      2 * R₀ + (2 * Θ) ^ 11 * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) * Real.log sc.T ≤ sc.T ∧ 1 ≤ h * sc.T ∧
      D₀ - N' * ∑ i : σ, integralNnrealFinsetDef_5 sc.n (nnrealDef_12 h η a (Sum.inr i)) *
          (Real.log (aux_sym_5301 σ (2 ^ eq) (2 ^ eq₂) (Sum.inr i)) - Real.log (q' i) - (2 * c₀ + 1) * Real.log (h * sc.T)) +
        ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) * h * (20 * ε * sc.n * (eq * Real.log 2) ^ 2 + 10 / (eq * Real.log 2)) ≤ (h * sc.T) ^ 2 / 10 ^ 9 ∧
      2 * N' * ∑ i : σ, Real.log (aux_sym_5301 σ (2 ^ eq) (2 ^ eq₂) (Sum.inr i)) ≤ aux_sym_10453 ∧
      Real.sqrt N' * (e * Real.sqrt (Fintype.card σ)) + Real.sqrt (∑ _k : (σ ⊕ σ) × Fin N', (2 / sc.T) ^ 2) ≤
        ε * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) ∧
      D₀ - N' * ∑ i : σ, integralNnrealFinsetDef_5 sc.n (nnrealDef_12 h η a (Sum.inr i)) *
          (Real.log (aux_sym_5301 σ (2 ^ eq) (2 ^ eq₂) (Sum.inr i)) - Real.log (q' i) - (2 * c₀ + 1) * Real.log (h * sc.T)) +
        ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) * h * (20 * ε * sc.n * (eq * Real.log 2) ^ 2 + 10 / (eq * Real.log 2)) +
        sc.T ^ 6 * Real.log ((h * sc.T) ^ 2) ≤
        N' * (D - h * (∑ α, aux_sym_2427.wt (nnrealDef_27 (a α) (1 / 2)) η m 0 (logDef_54 η)) * (eq * Real.log 2)) +
          C * h * Fintype.card σ * N' * (n ^ 2 + e * n * (eq * Real.log 2) ^ 2 + 1) ∧
      2 * R₀ + (2 * Θ) ^ 11 * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) * Real.log sc.T + 1 / sc.T ≤ Θ ^ C * N' ∧
      h_step_41578 + 2 / sc.T + 2 * (1 / sc.T) ≤ Real.sqrt N' * o + sc.T ^ (-(9 / 10 : ℝ)) ∧
      (ε + (2 * Θ) ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) + Real.sqrt (∑ _k : σ × Fin N', (2 / sc.T) ^ 2) ≤
        (C * e + aux_sym_7357.aux_decl_302 sc 9) * Real.sqrt (Fintype.card (σ × Fin N')) ∧
      (ε + (2 * Θ) ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) + Real.sqrt (∑ _k : σ × Fin N', (2 / sc.T) ^ 2) ≤
        Real.sqrt (Fintype.card (σ × Fin N')) ∧
      N' * h_step_45206 + 2 * (2 * Θ) ^ 10 ≤ C * N' * (h_step_45206 + Θ ^ C) ∧ N' * em ≤ C * N' * em := by
  intro c₀ CA
  refine ⟨0, max CA 1000, le_trans (by norm_num) (le_max_right _ _), le_max_left _ _, fun ce _ =>
    ⟨max (2 * c₀ + 1) 10000, ?_⟩⟩
  intro c hc Θ B x w sc h η n m r σ _ _ N' eq eq₂ q₃ k₀ a b D R o e U δ δ₁ aux_sym_10453 h_step_45206 em hH q' hq' R₀ D₀ h_step_41578 ε
    hR₀ h_step_19176 h_step_48948 hε
  subst hR₀ h_step_19176 h_step_48948 hε
  have hn := hH.n_eq
  subst hn
  haveI : Nonempty σ := hH.nonempty
  have hS := hH.step
  have h_step_36867 : (1000 : ℝ) ≤ max CA 1000 := le_max_right _ _
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_16016 : (100 : ℝ) ≤ Θ := hS.ge
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_23845 : (0 : ℝ) ≤ Θ := by linarith
  have h_step_25428 : 10000 ≤ c := le_trans (le_max_right _ _) hc
  have aux_sym_514 : 2 * c₀ + 1 ≤ c := le_trans (le_max_left _ _) hc
  have h_step_43633 : Θ ^ 10000 ≤ sc.T := (pow_le_pow_right₀ h_step_36657 h_step_25428).trans hS.pow_le
  have aux_sym_7601 : Θ ≤ sc.T := le_trans (le_self_pow₀ h_step_36657 (by norm_num)) h_step_43633
  have h_step_7507 : Θ * Θ ^ 2 ≤ sc.T := le_trans (by rw [← pow_succ']; exact pow_le_pow_right₀ h_step_36657 (by norm_num)) h_step_43633
  have hN1 : (1 : ℝ) ≤ N' := le_trans (one_le_pow₀ h_step_36657) hH.aux_sym_3267
  have hP :=
    SqrtNs5.aux_le_lem_1885 h_step_49552 h_step_16016 h_step_43633 hN1 hH.aux_sym_9794 hH.fld_2075 hH.aux_sym_3641
  clear h_step_43633 h_step_25428
  have h_step_13241 : sc.T ^ 8 ≤ h := (pow_le_pow_right₀ aux_sym_9572 (by omega : 8 ≤ c)).trans hH.aux_sym_4392.fld_2143
  have h_step_23650 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ aux_sym_9572) h_step_13241
  have aux_sym_8602 : (0 : ℝ) < h := by linarith
  have h_step_17128 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_23650 aux_sym_9572
  have h_step_17450 : Real.log (h * sc.T) ≤ Θ := hS.hT
  have h_step_26006 : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg h_step_17128
  have h_step_10141 : Real.log sc.T ≤ Θ := (Real.log_le_log aux_sym_4786 (le_mul_of_one_le_left aux_sym_4786.le h_step_23650)).trans h_step_17450
  have h_step_37385 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have h_step_42826 : 1 ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le aux_sym_4786]
    linarith [Real.exp_one_lt_d9]
  have hL2 : Real.log ((h * sc.T) ^ 2) = 2 * Real.log (h * sc.T) := by
    rw [Real.log_pow]
    push_cast
    ring
  have h_step_4250 : (sc.n : ℝ) ≤ Θ := by
    have := mul_le_mul_of_nonneg_left sc.aux_le_lem_7825.2.1 (Nat.cast_nonneg sc.n)
    linarith [hS.aux_sym_4386]
  have aux_sym_1930 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have aux_sym_6640 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have aux_sym_6142 : (0 : ℝ) ≤ Fintype.card σ := by linarith
  have h_step_21676 : (Fintype.card σ : ℝ) ≤ Θ := hS.names
  have aux_sym_6804 : (0 : ℝ) ≤ N' := by linarith
  have hmn : (m : ℝ) ≤ sc.n := hH.aux_sym_2600
  have h_step_42165 : (eq : ℝ) * Real.log 2 ≤ Θ := hH.log_fld_15
  have he0 := hH.aux_sym_3324
  have he1 := hH.aux_sym_2272
  have h_step_6475 := hH.fld_2075
  have h_step_45125 : 0 ≤ Real.sqrt (N' : ℝ) := Real.sqrt_nonneg _
  have h_step_29068 : 1 ≤ Real.sqrt (N' : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hN1
  have h_step_4097 : Real.sqrt (N' : ℝ) ≤ N' := by
    have h1 := Real.sq_sqrt aux_sym_6804
    have h2 := mul_le_mul_of_nonneg_left h_step_29068 h_step_45125
    linarith
  have h_step_18324 : Θ ≤ Θ ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_left h_step_23845 h_step_36657
  have h_step_49918 : Real.sqrt 2 ≤ 3 / 2 :=
    (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ (3 / 2) ^ 2)).trans_eq (Real.sqrt_sq (by norm_num))
  have h_step_26229 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have h_step_28799 : 0 ≤ 1 / sc.T := by positivity
  have h_step_28210 : ((2 * Θ) ^ 10)⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have h_step_25438 : o ≤ Real.sqrt N' * o := le_mul_of_one_le_left h_step_6475 h_step_29068
  have h_step_6791 : o ≤ 1 := by linarith [hP.2.2.1]
  have h_step_34916 : Real.sqrt ((m + 1) * Fintype.card σ) ≤ 2 * Θ := by
    have h1 := mul_le_mul (by linarith : (m : ℝ) + 1 ≤ Θ + 1) h_step_21676 aux_sym_6142 (by linarith)
    have h2 : ((m : ℝ) + 1) * Fintype.card σ ≤ (2 * Θ) ^ 2 := by linarith
    exact (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq (by linarith))
  have h_step_47559 : 1 ≤ Real.sqrt ((m + 1) * Fintype.card σ) := by
    have := Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le
      (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)] : (1 : ℝ) ≤ m + 1) aux_sym_6640)
    rwa [Real.sqrt_one] at this
  have h_step_12408 : 10 * Real.sqrt N' * (3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1) * Real.log sc.T ≤
      80 * Θ ^ 2 * Real.sqrt N' := by
    have hX : 3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1 ≤ 8 * Θ := by linarith
    calc 10 * Real.sqrt N' * (3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1) * Real.log sc.T
        ≤ 10 * Real.sqrt N' * (8 * Θ) * Θ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hX (by positivity)) h_step_10141 h_step_37385
            (mul_nonneg (by positivity) (by linarith))
      _ = 80 * Θ ^ 2 * Real.sqrt N' := by ring
  have h_step_34892 : (2 * Θ) ^ 11 * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) * Real.log sc.T ≤
      3072 * Θ ^ 13 * Real.sqrt N' := by
    have h1 := SqrtFinsetNs.sqrt_card_le_lem_13 (σ := σ) (N := N') h_step_21676 h_step_36657
    have h2 : (0 : ℝ) ≤ (2 * Θ) ^ 11 := pow_nonneg (by linarith) _
    calc (2 * Θ) ^ 11 * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) * Real.log sc.T
        ≤ (2 * Θ) ^ 11 * (3 / 2 * (Θ * Real.sqrt N')) * Θ :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 h2) h_step_10141 h_step_37385
            (mul_nonneg h2 (mul_nonneg (by norm_num) (mul_nonneg h_step_23845 h_step_45125)))
      _ = 3072 * Θ ^ 13 * Real.sqrt N' := by ring
  have h_step_51999 : Θ ^ 2 * Real.sqrt N' ≤ Θ ^ 13 * Real.sqrt N' :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h_step_36657 (by norm_num)) h_step_45125
  have h_step_15647 : 2 * (10 * Real.sqrt N' * (3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1) * Real.log sc.T) +
      (2 * Θ) ^ 11 * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) * Real.log sc.T ≤
      5000 * Θ ^ 13 * Real.sqrt N' := by linarith [mul_nonneg (pow_nonneg h_step_23845 13) h_step_45125]
  have h_step_17208 : (0 : ℝ) ≤ eq * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg one_le_two)
  have h_step_35314 : (10 : ℝ) ≤ eq := by
    have h1 : sc.T ^ 10 ≤ (2 : ℝ) ^ eq₂ * sc.T ^ 10 :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    have h2 : (2 : ℝ) ^ 10 ≤ 2 ^ eq :=
      ((pow_le_pow_left₀ (by norm_num) (by linarith : (2 : ℝ) ≤ sc.T) 10).trans h1).trans hH.fld_803
    have h3 : 10 ≤ eq := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h2
    exact_mod_cast h3
  have h_step_33621 : (6 : ℝ) ≤ eq * Real.log 2 := by
    have := mul_le_mul h_step_35314 (le_of_lt Real.log_two_gt_d9) (by norm_num) (Nat.cast_nonneg eq)
    linarith
  have h_step_32657 : 10 / ((eq : ℝ) * Real.log 2) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h_step_16473 : (sc.n : ℝ) * (eq * Real.log 2) ^ 2 ≤ Θ * Θ ^ 2 :=
    mul_le_mul h_step_4250 (pow_le_pow_left₀ h_step_17208 h_step_42165 2) (sq_nonneg _) h_step_23845
  have h_step_6116 : 2 / sc.T * ((sc.n : ℝ) * (eq * Real.log 2) ^ 2) ≤ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ aux_sym_4786]
    linarith
  have hA : 5 * (sc.n : ℝ) * Real.log 2 + (2 * c₀ + 1) * Real.log (h * sc.T) ≤ 6 * sc.n := by
    have h1 : (2 * (c₀ : ℝ) + 1) * Real.log (h * sc.T) ≤ sc.n :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast aux_sym_514) h_step_26006).trans hH.log_fld_9
    have h2 := mul_le_mul_of_nonneg_left (le_of_lt Real.log_two_lt_d9) aux_sym_1930
    linarith
  have h_step_37854 : 0 ≤ 5 * (sc.n : ℝ) * Real.log 2 + (2 * c₀ + 1) * Real.log (h * sc.T) := by
    have := Real.log_nonneg (one_le_two : (1 : ℝ) ≤ 2)
    positivity
  have h_step_45079 : η ≤ 1 / 10 ^ 4 := by
    have := hS.aux_sym_6187
    norm_num at this ⊢
    exact this
  have hW : ∀ i, 0 ≤ aux_sym_2427.wt (nnrealDef_27 (a i) (1 / 2)) η m 0 (logDef_54 η) ∧
      aux_sym_2427.wt (nnrealDef_27 (a i) (1 / 2)) η m 0 (logDef_54 η) ≤ m := fun i =>
    aux_sym_10207.AuxNs200.AuxNs1625.aux_le_lem_6234 hS.aux_sym_10092 h_step_45079 fun j k => (min_le_left _ _).trans ((hH.aux_sym_2448 i).2.1 j k)
  have h_step_31843 : m ≤ sc.n := by exact_mod_cast hmn
  have h_step_30031 : ∀ i, integralNnrealFinsetDef_5 sc.n (nnrealDef_12 h η a (Sum.inr i)) =
      h * aux_sym_2427.wt (nnrealDef_27 (a i) (1 / 2)) η m 0 (logDef_54 η) := fun i =>
    aux_sym_10207.AuxNs200.AuxNs1625.aux_eq_lem_3592 aux_sym_8602 hS.aux_sym_10092 h_step_31843 (aux_sym_6797.AuxNs1891.of_nnreal_lem_390 (hH.aux_sym_2448 i) (1 / 2))
  have hlq : ∀ i, Real.log (aux_sym_5301 σ (2 ^ eq) (2 ^ eq₂) (Sum.inr i) : ℝ) = eq * Real.log 2 := fun i => by
    show Real.log ((2 ^ eq : ℕ) : ℝ) = _
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have h_step_12648 : ∀ i, Real.log (q' i : ℝ) = 5 * sc.n * Real.log 2 := fun i => by
    rw [hq' i, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    push_cast
    ring
  have hper : ∀ i, h * aux_sym_2427.wt (nnrealDef_27 (a i) (1 / 2)) η m 0 (logDef_54 η) * (eq * Real.log 2) - h * (6 * sc.n ^ 2) ≤
      h * aux_sym_2427.wt (nnrealDef_27 (a i) (1 / 2)) η m 0 (logDef_54 η) *
        (eq * Real.log 2 - 5 * sc.n * Real.log 2 - (2 * c₀ + 1) * Real.log (h * sc.T)) := fun i => by
    have a2 := mul_le_mul ((hW i).2.trans hmn) hA h_step_37854 aux_sym_1930
    have a3 := mul_le_mul_of_nonneg_left a2 aux_sym_8602.le
    linarith
  have h_step_5812 : h * (∑ α, aux_sym_2427.wt (nnrealDef_27 (a α) (1 / 2)) η m 0 (logDef_54 η)) * (eq * Real.log 2) -
      Fintype.card σ * (h * (6 * sc.n ^ 2)) ≤
      ∑ i, h * aux_sym_2427.wt (nnrealDef_27 (a i) (1 / 2)) η m 0 (logDef_54 η) *
        (eq * Real.log 2 - 5 * sc.n * Real.log 2 - (2 * c₀ + 1) * Real.log (h * sc.T)) := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hper i
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at this
    exact this
  have h_step_17633 := mul_le_mul_of_nonneg_left h_step_5812 aux_sym_6804
  have h_step_30850 : 0 ≤ N' * (h * (∑ α, aux_sym_2427.wt (nnrealDef_27 (a α) (1 / 2)) η m 0 (logDef_54 η)) * (eq * Real.log 2)) :=
    mul_nonneg aux_sym_6804 (mul_nonneg (mul_nonneg aux_sym_8602.le (Finset.sum_nonneg fun i _ => (hW i).1)) h_step_17208)
  obtain ⟨h_step_5649, h_step_48317, h_step_2355, h_step_4383⟩ := SqrtFinsetNs.aux_le_lem_8618 h_step_49552 aux_sym_7601 h_step_13241
  have h_step_51642 : sc.T ^ 5 * Real.log ((h * sc.T) ^ 2) ≤ 2 * (Θ * sc.T ^ 5) := by
    rw [hL2]
    have := mul_le_mul_of_nonneg_left h_step_17450 (pow_nonneg aux_sym_4786.le 5)
    linarith
  have h_step_3255 : sc.T ^ 6 * Real.log ((h * sc.T) ^ 2) ≤ 2 * (Θ * sc.T ^ 6) := by
    rw [hL2]
    have := mul_le_mul_of_nonneg_left h_step_17450 (pow_nonneg aux_sym_4786.le 6)
    linarith
  have h_step_41947 : 0 ≤ Real.log ((h * sc.T) ^ 2) := Real.log_nonneg (one_le_pow₀ h_step_17128)
  have h_step_38589 : (10 ^ 18 : ℝ) ≤ h * sc.T := by
    have := pow_le_pow_left₀ (by norm_num) h_step_49552 9
    norm_num at this
    linarith
  have h_step_25715 : 10 ^ 18 * (h * sc.T) ≤ (h * sc.T) * (h * sc.T) :=
    mul_le_mul_of_nonneg_right h_step_38589 (by positivity)
  have h_step_22190 := hH.aux_sym_10373
  have hD0 := hH.aux_sym_3481
  have h_step_47642 : (Fintype.card σ : ℝ) * N' ≤ Θ * N' := mul_le_mul_of_nonneg_right h_step_21676 aux_sym_6804
  have h_step_11347 : (1 : ℝ) ≤ Fintype.card σ * N' := one_le_mul_of_one_le_of_one_le aux_sym_6640 hN1
  have h_step_45711 := mul_le_mul_of_nonneg_right hP.2.1 aux_sym_8602.le
  have h_step_30947 : (Fintype.card σ : ℝ) * sc.n ^ 2 ≤ Θ ^ 4 := by
    have h1 := mul_le_mul h_step_21676 (pow_le_pow_left₀ aux_sym_1930 h_step_4250 2) (sq_nonneg _) h_step_23845
    have h2 : Θ * Θ ^ 2 ≤ Θ ^ 4 := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ h_step_36657 (by norm_num)
    linarith
  have h_step_21000 : (N' : ℝ) * (Fintype.card σ * (h * (6 * sc.n ^ 2))) ≤ 6 * (Θ ^ 4 * N' * h) := by
    have := mul_le_mul_of_nonneg_left h_step_30947 (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) aux_sym_6804) aux_sym_8602.le)
    linarith
  have h_step_37538 : 0 ≤ 2 * ((Fintype.card σ : ℝ) * N') * h := mul_nonneg (by positivity) aux_sym_8602.le
  have h_step_14212 : 20 * (e + 2 / sc.T) * sc.n * (eq * Real.log 2) ^ 2 + 10 / (eq * Real.log 2) ≤ 21 * (Θ * Θ ^ 2) := by
    have h1 := mul_le_mul he1 h_step_16473 (mul_nonneg aux_sym_1930 (sq_nonneg _)) (by norm_num)
    have aux_sym_10106 : (10 ^ 6 : ℝ) ≤ Θ * Θ ^ 2 := by
      have := mul_le_mul h_step_16016 (pow_le_pow_left₀ (by norm_num) h_step_16016 2) (by norm_num) h_step_23845
      norm_num at this
      linarith
    linarith
  have h_step_8745 : 2 * ((Fintype.card σ : ℝ) * N') * h *
      (20 * (e + 2 / sc.T) * sc.n * (eq * Real.log 2) ^ 2 + 10 / (eq * Real.log 2)) ≤ 42 * (Θ ^ 4 * N' * h) := by
    have a1 := mul_le_mul_of_nonneg_left h_step_14212 h_step_37538
    have a2 : 2 * ((Fintype.card σ : ℝ) * N') * h * (21 * (Θ * Θ ^ 2)) ≤ 2 * (Θ * N') * h * (21 * (Θ * Θ ^ 2)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_step_47642 (by norm_num)) aux_sym_8602.le)
        (by positivity)
    linarith
  have h_step_27346 : 20 * (e + 2 / sc.T) * sc.n * (eq * Real.log 2) ^ 2 + 10 / (eq * Real.log 2) ≤
      20 * e * (sc.n * (eq * Real.log 2) ^ 2) + 42 := by linarith
  have h_step_10128 := mul_le_mul_of_nonneg_left h_step_27346 h_step_37538
  have h_step_9974 : sc.T ^ 7 ≤ h := (pow_le_pow_right₀ aux_sym_9572 (by norm_num)).trans h_step_13241
  have h_step_28326 : sc.T ^ 6 ≤ sc.T ^ 7 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
  have aux_sym_7014 : 0 ≤ h * Fintype.card σ * N' * sc.n ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg aux_sym_8602.le aux_sym_6142) aux_sym_6804) (sq_nonneg _)
  have aux_sym_619 : 0 ≤ h * Fintype.card σ * N' * (e * sc.n * (eq * Real.log 2) ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg aux_sym_8602.le aux_sym_6142) aux_sym_6804) (mul_nonneg (mul_nonneg he0 aux_sym_1930) (sq_nonneg _))
  have aux_sym_2634 : h ≤ h * (Fintype.card σ * N') := le_mul_of_one_le_right aux_sym_8602.le h_step_11347
  have h_step_48370 : 1000 * (h * Fintype.card σ * N' * (sc.n ^ 2 + e * sc.n * (eq * Real.log 2) ^ 2 + 1)) ≤
      max CA 1000 * (h * Fintype.card σ * N' * (sc.n ^ 2 + e * sc.n * (eq * Real.log 2) ^ 2 + 1)) :=
    mul_le_mul_of_nonneg_right h_step_36867 (mul_nonneg (mul_nonneg (mul_nonneg aux_sym_8602.le aux_sym_6142) aux_sym_6804)
      (add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg he0 aux_sym_1930) (sq_nonneg _))) zero_le_one))
  have h_step_31385 : Θ ^ 16 ≤ Θ ^ (max CA 1000) := by
    have := Real.rpow_le_rpow_of_exponent_le h_step_36657 (le_trans (by norm_num) h_step_36867 : ((16 : ℕ) : ℝ) ≤ max CA 1000)
    rwa [Real.rpow_natCast] at this
  have h_step_55592 : 0 ≤ Θ ^ (max CA 1000) := Real.rpow_nonneg h_step_23845 _
  have h_step_8675 : (10 ^ 4 : ℝ) ≤ Θ ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num) h_step_16016 2
    norm_num at this
    linarith
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith [hH.aux_sym_11018]
  · have h4 : (1 : ℝ) ≤ Θ ^ 4 := one_le_pow₀ h_step_36657
    have : (N' : ℝ) ≤ 50 * Θ ^ 4 * N' := le_mul_of_one_le_left aux_sym_6804 (by linarith)
    linarith
  · linarith
  · have h1 := pow_le_pow_left₀ (by linarith [hH.fld_1170]) hH.aux_sym_11018 2
    have h2 : Θ ^ 2 ≤ Θ ^ 25 := pow_le_pow_right₀ h_step_36657 (by norm_num)
    linarith [hH.aux_sym_3267]
  · have h1 : 1 ≤ 3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1 := by linarith
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_left h_step_29068 (by norm_num : (0 : ℝ) ≤ 10)) h1 zero_le_one
      (by positivity)
    have h3 := mul_le_mul h2 h_step_42826 zero_le_one (mul_nonneg (by positivity) (by linarith))
    linarith
  · linarith [hP.1, h_step_12408, h_step_51999, mul_nonneg (pow_nonneg h_step_23845 13) h_step_45125]
  · have := mul_nonneg aux_sym_6804 hD0
    have := mul_nonneg (pow_nonneg aux_sym_4786.le 5) h_step_41947
    linarith
  · linarith
  · exact add_nonneg (mul_nonneg h_step_45125 h_step_6475) h_step_28799
  · exact hP.2.2.1
  · have : 0 ≤ 2 / sc.T := by positivity
    linarith
  · have : 2 / sc.T ≤ 1 / 50 := by
      rw [div_le_iff₀ aux_sym_4786]
      linarith
    linarith
  · linarith [hP.1, h_step_15647]
  · exact h_step_17128
  · simp only [h_step_30031, hlq, h_step_12648]
    rw [SqrtFinsetNs.card_eq_lem_67]
    linarith
  · simp only [hlq]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hH.fld_402]
    have h1 := mul_le_mul h_step_21676 h_step_42165 h_step_17208 h_step_23845
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * N')
    linarith [hP.2.2.2.2.2.2]
  · exact SqrtFinsetNs.sqrt_card_le_lem_6 aux_sym_4786 he0
  · simp only [h_step_30031, hlq, h_step_12648]
    rw [SqrtFinsetNs.card_eq_lem_67]
    linarith
  · have aux_sym_7635 : Θ ^ 13 * Real.sqrt N' ≤ Θ ^ 13 * N' := mul_le_mul_of_nonneg_left h_step_4097 (pow_nonneg h_step_23845 13)
    have aux_sym_4725 : 10 ^ 4 * (Θ ^ 13 * N') ≤ Θ ^ 2 * (Θ ^ 13 * N') :=
      mul_le_mul_of_nonneg_right h_step_8675 (mul_nonneg (pow_nonneg h_step_23845 13) aux_sym_6804)
    have aux_sym_5959 : Θ ^ 15 * N' ≤ Θ ^ 16 * N' := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h_step_36657 (by norm_num)) aux_sym_6804
    have aux_sym_6145 : Θ ^ 16 * N' ≤ Θ ^ (max CA 1000) * N' := mul_le_mul_of_nonneg_right h_step_31385 aux_sym_6804
    have aux_sym_8537 : 100 ≤ Θ ^ 15 * N' :=
      le_trans (le_trans h_step_16016 (le_self_pow₀ h_step_36657 (by norm_num))) (le_mul_of_one_le_right (pow_nonneg h_step_23845 _) hN1)
    have aux_sym_9517 : 1 / sc.T ≤ 1 := by
      rw [div_le_one aux_sym_4786]
      exact aux_sym_9572
    linarith
  · have : 1 / sc.T + 2 / sc.T + 2 * (1 / sc.T) = 5 / sc.T := by ring
    linarith [hP.2.2.2.1]
  · have h_step_1806 : aux_sym_7357.aux_decl_302 sc 9 = sc.T ^ (-((1 / 3 : ℝ) ^ 9)) := rfl
    rw [h_step_1806]
    have key : (e + 2 / sc.T + (2 * Θ) ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt 2 + 2 / sc.T ≤
        max CA 1000 * e + sc.T ^ (-((1 / 3 : ℝ) ^ 9)) := by
      have h1 := mul_le_mul_of_nonneg_left (h_step_49918.trans (by linarith : (3 / 2 : ℝ) ≤ max CA 1000)) he0
      have h2 := mul_le_mul_of_nonneg_left h_step_49918 (by positivity : (0 : ℝ) ≤ 2 / sc.T)
      have h3 : 5 / sc.T = 5 / 2 * (2 / sc.T) := by ring
      linarith [hP.2.2.2.2.1]
    exact SqrtFinsetNs.sqrt_card_le_lem_2 aux_sym_4786 key
  · have key : (e + 2 / sc.T + (2 * Θ) ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt 2 + 2 / sc.T ≤ 1 := by
      have h1 := mul_le_mul he1 h_step_49918 h_step_26229 (by norm_num)
      have h2 := mul_le_mul_of_nonneg_left h_step_49918 (by positivity : (0 : ℝ) ≤ 2 / sc.T)
      have h3 : 5 / sc.T = 5 / 2 * (2 / sc.T) := by ring
      linarith [hP.2.2.2.2.2.1]
    have := SqrtFinsetNs.sqrt_card_le_lem_2 (σ := σ) (N := N') aux_sym_4786 key
    rwa [one_mul] at this
  · have h1 : 2048 * Θ ^ 10 ≤ Θ ^ 16 := by
      have aux_sym_10106 : (2048 : ℝ) ≤ Θ ^ 6 := by
        have := pow_le_pow_left₀ (by norm_num) h_step_16016 6
        norm_num at this
        linarith
      have := mul_le_mul_of_nonneg_right aux_sym_10106 (pow_nonneg h_step_23845 10)
      linarith [show Θ ^ 16 = Θ ^ 6 * Θ ^ 10 by ring]
    have h2 : (1 : ℝ) ≤ max CA 1000 * N' := one_le_mul_of_one_le_of_one_le (by linarith) hN1
    have h3 := le_mul_of_one_le_left h_step_55592 h2
    have h4 := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ max CA 1000) (mul_nonneg aux_sym_6804 hH.fld_863)
    linarith
  · have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ max CA 1000) (mul_nonneg aux_sym_6804 hH.fld_2485)
    linarith

end aux_sym_10207.AuxNs259.AuxNs819
