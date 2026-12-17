module

public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.General.LogNnrealDefs3
public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasureExpLog2
public import Proofs.General.ExpLogNnrealDefs4
public import Proofs.General.ExpLogNnrealLe6
public import Proofs.General.NnrealEq12
public import Proofs.Finset.ExpLogNnrealLe7
public import Proofs.General.ExpLogNnrealNeZero
public import Proofs.Measure.MeasureZmodDist23
public import Proofs.Measure.MeasureDistLogEq6
public import Proofs.Measure.MeasureZmodDist39

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs3492

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455

open Classical

theorem of_nnreal_lem_452 {P : aux_sym_2427} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.AuxNs149 m k₀ k₁) {c θ : ℝ≥0} (h_step_39646 : c * θ ≤ 1) :
    (nnrealDef_111 c (nnrealDef_27 P θ)).AuxNs149 m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨fun k j j' hjj' => ?_, fun j k => ?_, fun j k hj => ?_, fun j k aux_sym_8036 => ?_⟩
  · simp only [nnrealDef_111, nnrealDef_27]
    exact mul_le_mul_of_nonneg_left (min_le_min (h1 k hjj') le_rfl) (by positivity)
  · simp only [nnrealDef_111, nnrealDef_27]
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans h_step_39646
  · simp [nnrealDef_111, nnrealDef_27, h3 j k hj]
  · refine h4 j k fun h0 => aux_sym_8036 ?_
    simp [nnrealDef_111, nnrealDef_27, h0]

theorem eq_of_nnreal_lem_189 {w : AuxNs1686} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    (c : ℝ≥0) (F : ∀ α, AuxStruct302 w (Γ α)) (X : aux_sym_1797 → ∀ α, Γ α) :
    (AuxStruct302.smul c (AuxStruct302.aux_decl_151 F)).Y X = (AuxStruct302.aux_decl_151 fun α => AuxStruct302.smul c (F α)).Y X := by
  show c • aux_sym_4518 Finset.univ (fun α => (F α).Y fun o => X o α) =
    aux_sym_4518 Finset.univ fun α => c • (F α).Y fun o => X o α
  exact aux_sym_9833.aux_sym_670 _ _ _

theorem aux_lem_20405 {w : AuxNs1686} {Γ : Type} [Fintype Γ] {y y' y'' : AuxStruct302 w Γ} {e e' : ℝ} (h : aux_sym_7087 y y' e)
    (h' : aux_sym_7087 y' y'' e') : aux_sym_7087 y y'' (e + e') := fun X hX =>
  (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem aux_le_lem_10374 {sc : AuxStruct286} (hT : (10 : ℝ) ^ 5000 ≤ sc.T) :
    10 * aux_sym_7357.aux_decl_302 sc 3 + 11 * aux_sym_7357.aux_decl_302 sc 2 ≤ aux_sym_7357.aux_decl_302 sc 9 := by
  have aux_sym_4786 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) hT
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have h23 : aux_sym_7357.aux_decl_302 sc 2 ≤ aux_sym_7357.aux_decl_302 sc 3 := by
    unfold aux_sym_7357.aux_decl_302
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h21 : (21 : ℝ) ≤ sc.T ^ (1 / 30 : ℝ) := by
    rw [show (1 / 30 : ℝ) = (30 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos (by norm_num) aux_sym_4786.le (by norm_num),
      show (30 : ℝ) = ((30 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact le_trans (le_trans (by norm_num : (21 : ℝ) ^ 30 ≤ 10 ^ 40) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT
  have hsplit : aux_sym_7357.aux_decl_302 sc 3 = sc.T ^ (-((1 / 3 : ℝ) ^ 9)) * sc.T ^ (-((1 / 3 : ℝ) ^ 3 - (1 / 3) ^ 9)) := by
    unfold aux_sym_7357.aux_decl_302
    rw [← Real.rpow_add aux_sym_4786]
    congr 1
    ring
  have h_step_41736 : sc.T ^ (-((1 / 3 : ℝ) ^ 3 - (1 / 3) ^ 9)) ≤ (21 : ℝ)⁻¹ := by
    rw [Real.rpow_neg aux_sym_4786.le]
    exact inv_anti₀ (by norm_num) (h21.trans (Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)))
  have hpos : 0 ≤ aux_sym_7357.aux_decl_302 sc 9 := by
    unfold aux_sym_7357.aux_decl_302
    positivity
  have h1 : 21 * sc.T ^ (-((1 / 3 : ℝ) ^ 3 - (1 / 3) ^ 9)) ≤ 1 :=
    calc 21 * sc.T ^ (-((1 / 3 : ℝ) ^ 3 - (1 / 3) ^ 9)) ≤ 21 * (21 : ℝ)⁻¹ := by gcongr
      _ = 1 := by norm_num
  calc 10 * aux_sym_7357.aux_decl_302 sc 3 + 11 * aux_sym_7357.aux_decl_302 sc 2 ≤ 21 * aux_sym_7357.aux_decl_302 sc 3 := by linarith
    _ = aux_sym_7357.aux_decl_302 sc 9 * (21 * sc.T ^ (-((1 / 3 : ℝ) ^ 3 - (1 / 3) ^ 9)))                 := by
        rw [hsplit]
        unfold aux_sym_7357.aux_decl_302
        ring
    _ ≤ aux_sym_7357.aux_decl_302 sc 9 * 1 := mul_le_mul_of_nonneg_left h1 hpos
    _ = aux_sym_7357.aux_decl_302 sc 9 := mul_one _

theorem log_sqrt_le_lem_14 (hH : expNnrealDef_4) : ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : AuxNs1686) (sc : AuxStruct286) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) [NeZero q] [NeZero q₁] (k₀ : ℤ) (D R o ν e U δ δ₁ aux_sym_10453 h_step_45206 em : ℝ),
    AuxNs327 ce c Θ B x sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ aux_sym_10453 h_step_45206 em →
    ∀ Y : SqrtNnrealCardStruct w sc h η (σ₀ × Fin (r + 1)) q q₁ (fun α => nnrealDef_143 (nnrealDef_104 r (g α.1) α.2) (1 / 2))
      (fun α => logNnrealDef_4 r η k₀ α.2) 0 (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ aux_sym_10453 h_step_45206 em,
    ∃ ζ : ∀ α : σ₀ × Fin (r + 1), ZmodDistLogStruct2 w sc q ((aux_sym_5972 r (g α.1) α.2).aux_sym_3831 h η),
      (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α)) ∧
        aux_sym_7087 (auxDef_4646 q₁ Y.y) (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302)
          ((10 * e + aux_sym_7357.aux_decl_302 sc 9) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by
  obtain ⟨h_step_15782, hG⟩ := aux_sym_6797.ExpLogNs2.log_le_lem_740 hH
  refine ⟨max h_step_15782 20, fun ce hce => ?_⟩
  obtain ⟨cG, aux_sym_4071⟩ := hG ce (le_trans (le_max_left _ _) hce)
  refine ⟨max cG 3000, fun c hc => ?_⟩
  intro Θ B x w sc h η β m r σ₀ _ _ g q q₁ _ _ k₀ D R o ν e U δ δ₁ aux_sym_10453 h_step_45206 em H Y
  have h_step_12304 : 20 ≤ ce := le_trans (le_max_right _ _) hce
  have h_step_38224 : 3000 ≤ c := le_trans (le_max_right _ _) hc
  have h_step_32086 := aux_sym_4071 c (le_trans (le_max_left _ _) hc)
  have h_step_16016 : (100 : ℝ) ≤ Θ := H.step.ge
  have h_step_36657 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) h_step_16016
  have aux_sym_5406 : Θ ^ 3000 ≤ sc.T := le_trans (pow_le_pow_right₀ h_step_36657 h_step_38224) H.step.pow_le
  have aux_sym_4786 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by norm_num) sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
  have aux_sym_4295 : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ ^ 2 := by positivity
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 aux_sym_4786.le (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact le_trans (pow_le_pow_right₀ h_step_36657 (by norm_num)) aux_sym_5406
  have h_step_18324 : 100 * Θ ≤ Θ ^ 2 := by nlinarith
  have key : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by nlinarith
  have h_step_962 : (10 : ℝ) ^ 5000 ≤ sc.T :=
    calc (10 : ℝ) ^ 5000 = ((10 : ℝ) ^ 2) ^ 2500 := by rw [← pow_mul]
      _ ≤ Θ ^ 2500 := pow_le_pow_left₀ (by norm_num) (by norm_num; linarith) 2500
      _ ≤ Θ ^ 3000 := pow_le_pow_right₀ h_step_36657 (by norm_num)
      _ ≤ sc.T := aux_sym_5406
  have h_step_50137 : aux_sym_7357.auxDef_12108 sc := by
    unfold aux_sym_7357.auxDef_12108
    refine ⟨h_step_962, le_trans H.step.aux_sym_4386 key, ?_⟩
    rw [H.aux_sym_4392.aux_sym_3761, show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg aux_sym_4786.le, Real.rpow_natCast]
    exact inv_anti₀ (pow_pos aux_sym_4786 _) (pow_le_pow_right₀ aux_sym_9572 h_step_12304)
  have h_step_52940 : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := H.step.names.trans key
  have h_step_51316 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_step_53901 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ aux_sym_9572
  have aux_sym_2439 : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have h_step_43705 : (0 : ℝ) < q₁ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₁))
  have h_step_10218 : (q₁ : ℝ) ≤ q := le_trans (le_mul_of_one_le_right h_step_43705.le h_step_53901) H.fld_1934
  have h_step_18856 : (q₁ : ℝ) * sc.T ^ 4 ≤ q :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_9572 (by norm_num)) h_step_43705.le) H.fld_1934
  have hlq : Real.log q ≤ Θ := H.log_fld_15
  have h_step_38090 : Real.log q₁ ≤ Θ := (Real.log_le_log h_step_43705 h_step_10218).trans H.log_fld_15
  have h_step_8625 : Real.log sc.T ≤ Θ := by
    have h1 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ aux_sym_9572) H.aux_sym_4392.fld_2143
    calc Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log aux_sym_4786 (le_mul_of_one_le_left aux_sym_4786.le h1)
      _ ≤ Θ := H.step.hT
  have h_step_11388 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  obtain ⟨N, hN1, h_step_7190, h_step_33088⟩ : ∃ N : ℕ, sc.T ≤ N ∧ (0 : ℝ) < N ∧ Real.log N ≤ 1 + Θ := by
    refine ⟨⌈sc.T⌉₊, Nat.le_ceil _, lt_of_lt_of_le aux_sym_4786 (Nat.le_ceil _), ?_⟩
    have hN2 : (⌈sc.T⌉₊ : ℝ) ≤ 2 * sc.T := Nat.ceil_le_two_mul (le_trans (by norm_num) aux_sym_9572)
    calc Real.log ⌈sc.T⌉₊ ≤ Real.log (2 * sc.T) := Real.log_le_log (lt_of_lt_of_le aux_sym_4786 (Nat.le_ceil _)) hN2
      _ = Real.log 2 + Real.log sc.T := Real.log_mul (by norm_num) aux_sym_4786.ne'
      _ ≤ 1 + Θ := by linarith
  have h_step_45970 : 0 < N := Nat.cast_pos.mp h_step_7190
  obtain ⟨Q, h_step_17208, hQ, h_step_51971⟩ : ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * sc.T ^ 10 ≤ Q ∧ Real.log Q ≤ 11 * Θ + 10 := by
    refine ⟨q * N ^ 10, Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne q)) (pow_pos h_step_45970 _), ?_, ?_⟩
    · push_cast
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ aux_sym_4786.le hN1 10) aux_sym_2439.le
    · push_cast
      rw [Real.log_mul aux_sym_2439.ne' (pow_ne_zero _ h_step_7190.ne'), Real.log_pow]
      push_cast
      linarith
  haveI : NeZero Q := ⟨h_step_17208.ne'⟩
  have h_step_18664 : (0 : ℝ) < Q := Nat.cast_pos.mpr h_step_17208
  obtain ⟨Q₂, h_step_11263, hQ₂, h_step_31761⟩ : ∃ Q₂ : ℕ, 0 < Q₂ ∧ (Q : ℝ) * sc.T ^ 10 ≤ Q₂ ∧
      Real.log Q₂ ≤ 21 * Θ + 20 := by
    refine ⟨Q * N ^ 10, Nat.mul_pos h_step_17208 (pow_pos h_step_45970 _), ?_, ?_⟩
    · push_cast
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ aux_sym_4786.le hN1 10) h_step_18664.le
    · push_cast
      rw [Real.log_mul h_step_18664.ne' (pow_ne_zero _ h_step_7190.ne'), Real.log_pow]
      push_cast
      linarith
  haveI : NeZero Q₂ := ⟨h_step_11263.ne'⟩
  have h_step_28002 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_step_44418 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_step_38382 : (q₁ : ℝ) ≤ Q := h_step_10218.trans (le_trans (le_mul_of_one_le_right aux_sym_2439.le h_step_53901) hQ)
  have h_step_19189 : (q₁ : ℝ) ≤ Q₂ := h_step_38382.trans (le_trans (le_mul_of_one_le_right h_step_18664.le h_step_53901) hQ₂)
  have aux_sym_935 : ∀ P : aux_sym_2427, P.AuxNs149 m 0 (logDef_54 η) → ∀ f : ℕ → ℝ → ℝ≥0, P.aux_sym_3831 h η = f →
      ∀ (Q' : ℕ) [NeZero Q'], (q₁ : ℝ) ≤ Q' → Real.log Q' ≤ Θ → ∃ ζ : ZmodDistLogStruct2 w sc Q' f, aux_sym_7357.ZmodNnrealStruct ζ := by
    intro P hP f hf Q' _ h1 h2
    subst hf
    exact (h_step_32086 Θ B x w sc h η (Fintype.card (σ₀ × Fin (r + 1))) m q₁ H.aux_sym_4392 H.step H.aux_sym_2600 H.fld_1625 P hP).1
      Q' h1 h2
  have h_step_13910 : ∀ P : aux_sym_2427, P.AuxNs149 m 0 (logDef_54 η) → ∀ f : ℕ → ℝ → ℝ≥0, P.aux_sym_3831 h η = f →
      ∀ (Q' : ℕ) [NeZero Q'], (q₁ : ℝ) ≤ Q' → Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) →
        Nonempty (w.AuxNs3805 sc Q' f) := by
    intro P hP f hf Q' _ h1 h2
    subst hf
    exact (h_step_32086 Θ B x w sc h η (Fintype.card (σ₀ × Fin (r + 1))) m q₁ H.aux_sym_4392 H.step H.aux_sym_2600 H.fld_1625 P hP).2
      Q' h1 (h2.trans h_step_51316)
  have ha : ∀ α : σ₀ × Fin (r + 1), (nnrealDef_143 (nnrealDef_104 r (g α.1) α.2) (1 / 2)).AuxNs149 m 0 (logDef_54 η) := fun α =>
    aux_sym_6797.aux_sym_3153.of_nnreal_lem_394 (AuxNs1498.aux_lem_24343 H.fld_2639 (fun k => H.depth.1 α.1 k)
      (fun k hk => AuxNs1498.aux_ne_zero_lem_378 H.fld_2681 H.depth α.1 k hk) α.2) (1 / 2)
  have h_step_39646 : (10 : ℝ≥0) * (1 / 10) ≤ 1 := by norm_num
  obtain ⟨ζ, hζ, h_step_42453⟩ := Y.aux_sym_3679
  suffices h_step_2030 : ∀ ac : σ₀ × Fin (r + 1) → ℕ → ℝ → ℝ≥0,
      ac = (fun α => (10 : ℝ≥0) • fun j μ =>
        min ((nnrealDef_143 (nnrealDef_104 r (g α.1) α.2) (1 / 2)).aux_sym_3831 h η j μ) (1 / 10)) →
      ∃ h_step_38300 : ∀ α, ZmodDistLogStruct2 w sc q (ac α), (∀ α, aux_sym_7357.ZmodNnrealStruct (h_step_38300 α)) ∧
        aux_sym_7087 (auxDef_4646 q₁ Y.y) (AuxStruct302.aux_decl_151 fun α => (h_step_38300 α).toAuxStruct302)
          ((10 * e + aux_sym_7357.aux_decl_302 sc 9) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) by
    exact h_step_2030 (fun α => (aux_sym_5972 r (g α.1) α.2).aux_sym_3831 h η) (funext fun α => by
      rw [aux_eq_lem_5806 r H.fld_2639 (g α.1) α.2 (Nat.lt_succ_iff.mp α.2.isLt),
        aux_sym_6797.aux_sym_3153.eq_of_nnreal_lem_497, aux_sym_6797.aux_sym_3153.aux_sym_7372])
  intro ac hac
  subst hac
  choose h_step_49150 h_step_6966 using fun α => aux_sym_935 _ (aux_sym_6797.aux_sym_3153.aux_sym_2432 (ha α) (1 / 10)) _
    (aux_sym_6797.aux_sym_3153.aux_sym_7372 _ (1 / 10) h η) q h_step_10218 hlq
  choose h_step_44586 h_step_25168 using fun α => aux_sym_935 _ (aux_sym_6797.aux_sym_3153.of_nnreal_lem_394 (ha α) (1 / 10)) _
    (aux_sym_6797.aux_sym_3153.eq_of_nnreal_lem_312 _ (1 / 10) h η) q₁ le_rfl h_step_38090
  choose h_step_33576 h_step_38405 using fun α => aux_sym_935 _ (aux_sym_6797.aux_sym_3153.of_nnreal_lem_394 (ha α) (1 / 10)) _
    (aux_sym_6797.aux_sym_3153.eq_of_nnreal_lem_312 _ (1 / 10) h η) q h_step_10218 hlq
  choose h_step_39718 h_step_22581 using fun α => aux_sym_935 _
    (aux_sym_6797.aux_sym_3153.aux_sym_9189 (ha α) (show (1 / 2 : ℝ≥0) ≤ 1 by norm_num)) _
    (aux_sym_6797.aux_sym_3153.eq_of_nnreal_lem_497 (1 / 2) _ h η) q h_step_10218 hlq
  choose h_step_14729 h_step_43173 using fun α => aux_sym_935 _
    (aux_sym_6797.aux_sym_3153.aux_sym_5584 (ha α) (aux_sym_6797.aux_sym_3153.aux_sym_2432 (ha α) (1 / 10))) _
    (aux_sym_6797.aux_sym_3153.nnreal_lem_45 _ (1 / 10) h η) q h_step_10218 hlq
  choose h_step_43552 h_step_45621 using fun α => aux_sym_935 _
    (aux_sym_6797.aux_sym_3153.aux_sym_5584 (ha α) (aux_sym_6797.aux_sym_3153.of_nnreal_lem_394 (ha α) (1 / 10))) _
    (aux_sym_6797.aux_sym_3153.nnreal_lem_21 _ (1 / 10) h η) q h_step_10218 hlq
  have h_step_15280 := fun α => And.intro (h_step_13910 _ (ha α) _ rfl Q h_step_38382 h_step_28002)
    (And.intro (h_step_13910 _ (aux_sym_6797.aux_sym_3153.aux_sym_2432 (ha α) (1 / 10)) _
        (aux_sym_6797.aux_sym_3153.aux_sym_7372 _ (1 / 10) h η) Q h_step_38382 h_step_28002)
      (h_step_13910 _ (aux_sym_6797.aux_sym_3153.of_nnreal_lem_394 (ha α) (1 / 10)) _
        (aux_sym_6797.aux_sym_3153.eq_of_nnreal_lem_312 _ (1 / 10) h η) Q h_step_38382 h_step_28002))
  have h_step_11898 := fun α => And.intro
    (h_step_13910 _ (aux_sym_6797.aux_sym_3153.aux_sym_9189 (ha α) (show (1 / 2 : ℝ≥0) ≤ 1 by norm_num)) _
      (aux_sym_6797.aux_sym_3153.eq_of_nnreal_lem_497 (1 / 2) _ h η) Q h_step_38382 h_step_28002)
    (And.intro (h_step_13910 _ (aux_sym_6797.aux_sym_3153.aux_sym_5584 (ha α) (aux_sym_6797.aux_sym_3153.aux_sym_2432 (ha α) (1 / 10))) _
        (aux_sym_6797.aux_sym_3153.nnreal_lem_45 _ (1 / 10) h η) Q h_step_38382 h_step_28002)
      (h_step_13910 _ (aux_sym_6797.aux_sym_3153.aux_sym_5584 (ha α) (aux_sym_6797.aux_sym_3153.of_nnreal_lem_394 (ha α) (1 / 10))) _
        (aux_sym_6797.aux_sym_3153.nnreal_lem_21 _ (1 / 10) h η) Q h_step_38382 h_step_28002))
  have h_step_22697 := fun α => h_step_13910 _ (aux_sym_6797.aux_sym_3153.aux_sym_2432 (ha α) (1 / 10)) _
    (aux_sym_6797.aux_sym_3153.aux_sym_7372 _ (1 / 10) h η) Q₂ h_step_19189 h_step_44418
  have h_step_25351 : (sc.T)⁻¹ ≤ ((1 / 10 : ℝ≥0) : ℝ) := by
    have h1 : (sc.T)⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) sc.aux_sym_5686
    norm_num at h1 ⊢
    linarith
  have h_step_31735 := aux_sym_7357.log_nnreal_le_lem_21 (w := w) (sc := sc) (q := fun _ : σ₀ × Fin (r + 1) => q)
    (q' := fun _ : σ₀ × Fin (r + 1) => q₁) (Q := fun _ : σ₀ × Fin (r + 1) => Q)
    (a := fun α => (nnrealDef_143 (nnrealDef_104 r (g α.1) α.2) (1 / 2)).aux_sym_3831 h η) (θ := 1 / 10) h_step_25351 (by rw [← NNReal.coe_le_coe]; norm_num)
    h_step_50137 h_step_52940 ζ h_step_49150 h_step_44586 h_step_33576 hζ h_step_6966 h_step_25168 h_step_38405 h_step_39718 h_step_14729 h_step_43552 h_step_22581 h_step_43173 h_step_45621 (fun _ => h_step_18856) (fun _ => hQ)
    (fun _ => h_step_28002) h_step_15280 h_step_11898 (fun _ => Q₂) (fun _ => hQ₂) (fun _ => h_step_44418) h_step_22697
  have h_step_35130 := aux_sym_10207.AuxNs207.aux_sym_7087.zmod_nnreal_aux_2 (1 / 10) (fun _ : σ₀ × Fin (r + 1) => q₁) h_step_42453
  have h_step_27236 : ∀ P : aux_sym_2427, (nnrealDef_111 10 (nnrealDef_27 P (1 / 10))).aux_sym_3831 h η =
      (10 : ℝ≥0) • fun j μ => min (P.aux_sym_3831 h η j μ) (1 / 10) := fun P => by
    rw [aux_sym_6797.aux_sym_3153.eq_of_nnreal_lem_497, aux_sym_6797.aux_sym_3153.aux_sym_7372]
  have h_step_11062 : ∀ P : aux_sym_2427, (nnrealDef_111 (1 / 2) (nnrealDef_27 P (1 / 10) + nnrealDef_111 10 (nnrealDef_27 P (1 / 10)))).aux_sym_3831 h η =
      (1 / 2 : ℝ≥0) • ((fun j μ => min (P.aux_sym_3831 h η j μ) (1 / 10)) +
        (10 : ℝ≥0) • fun j μ => min (P.aux_sym_3831 h η j μ) (1 / 10)) := fun P => by
    rw [aux_sym_6797.aux_sym_3153.nnreal_lem_54, h_step_27236, aux_sym_6797.aux_sym_3153.aux_sym_7372]
  have aux_sym_7252 := fun α => of_nnreal_lem_452 (ha α) h_step_39646
  have h_step_26410 := fun α => aux_sym_6797.aux_sym_3153.aux_sym_5584 (aux_sym_6797.aux_sym_3153.aux_sym_2432 (ha α) (1 / 10)) (aux_sym_7252 α)
  choose h_step_38300 h_step_42071 using fun α => aux_sym_935 _ (aux_sym_7252 α) _ (h_step_27236 _) q h_step_10218 hlq
  choose h_step_152 h_step_2941 using fun α => aux_sym_935 _ (h_step_26410 α) _ (h_step_11062 _) q h_step_10218 hlq
  have aux_sym_4595 := fun α => aux_sym_7357.of_log_nnreal_lem_8 10 hQ h_step_28002 h_step_50137
    (h_step_13910 _ (aux_sym_6797.aux_sym_3153.aux_sym_2432 (ha α) (1 / 10)) _
      (aux_sym_6797.aux_sym_3153.aux_sym_7372 _ (1 / 10) h η) Q h_step_38382 h_step_28002).some
    (h_step_13910 _ (aux_sym_7252 α) _ (h_step_27236 _) Q h_step_38382 h_step_28002).some (h_step_13910 _ (h_step_26410 α) _ (h_step_11062 _) Q h_step_38382 h_step_28002).some
    (h_step_2941 α) (h_step_6966 α) (h_step_42071 α)
  have h_step_27032 : ∀ α, aux_sym_7087 (AuxStruct302.smul 10 (h_step_49150 α).toAuxStruct302) (h_step_38300 α).toAuxStruct302 (11 * aux_sym_7357.aux_decl_302 sc 2) := fun α X hX =>
    ((aux_sym_4595 α) X hX).trans (le_of_eq (by norm_num))
  have hpi := aux_sym_10207.AuxNs207.aux_sym_7087.aux_decl_151 h_step_27032
  have aux_sym_5187 : 0 ≤ 11 * aux_sym_7357.aux_decl_302 sc 2 := by unfold aux_sym_7357.aux_decl_302; positivity
  have hsum : Real.sqrt (∑ _α : σ₀ × Fin (r + 1), (11 * aux_sym_7357.aux_decl_302 sc 2) ^ 2) =
      Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) * (11 * aux_sym_7357.aux_decl_302 sc 2) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq aux_sym_5187]
  have hb := aux_le_lem_10374 h_step_962
  have hs : 0 ≤ Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) := Real.sqrt_nonneg _
  refine ⟨h_step_38300, h_step_42071, fun X hX => ?_⟩
  have h1 := (aux_sym_10207.AuxNs207.aux_sym_7087.smul 10 (aux_lem_20405 h_step_35130 h_step_31735)) X hX
  have h2 : dist ((AuxStruct302.smul 10 (AuxStruct302.aux_decl_151 fun α => (h_step_49150 α).toAuxStruct302)).Y X) ((AuxStruct302.aux_decl_151 fun α => (h_step_38300 α).toAuxStruct302).Y X) ≤
      Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) * (11 * aux_sym_7357.aux_decl_302 sc 2) := by
    rw [eq_of_nnreal_lem_189]
    exact (hpi X hX).trans (le_of_eq hsum)
  refine (dist_triangle _ ((AuxStruct302.smul 10 (AuxStruct302.aux_decl_151 fun α => (h_step_49150 α).toAuxStruct302)).Y X) _).trans ?_
  refine (add_le_add h1 h2).trans ?_
  have hbs := mul_le_mul_of_nonneg_right hb hs
  have h_step_42554 : ((10 : ℝ≥0) : ℝ) = 10 := by norm_num
  rw [h_step_42554]
  nlinarith [hbs, hs]

end aux_sym_10207.AuxNs259.AuxNs3492
