module

public import Proofs.Metric.DistLogSqrtLe4
public import Proofs.ZMod.ZmodLogSqrt3
public import Proofs.General.LogNnrealLe3
public import Proofs.Measure.MeasureIntegralDistLe4
public import Proofs.Measure.MeasureZmodDist39
public import Proofs.Measure.MeasureZmodDistLe
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Measure.MeasureDistNnreal
public import Proofs.ZMod.ZmodNnrealFinset7

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1625.ZmodDistNs

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838

variable {w : aux_sym_9833.AuxNs1686}

def zmodDef_237 (N : ℕ) {τ : Type} (q : τ → ℕ) :
    (∀ k : τ × Fin N, ZMod (q k.1)) ≃ (∀ p : Fin N × τ, ZMod (q p.2)) where
  toFun X p := X (p.2, p.1)
  invFun Y k := Y (k.2, k.1)
  left_inv _ := rfl
  right_inv _ := rfl

def zmodDef_175 (N : ℕ) {τ : Type} [Fintype τ] [DecidableEq τ] {q : τ → ℕ} [∀ α, NeZero (q α)] (y : AuxStruct302 w (Box q)) :
    AuxStruct302 w (∀ k : τ × Fin N, ZMod (q k.1)) :=
  AuxNs207.aux_sym_254 (zmodDef_237 N q) (AuxNs207.aux_lem_18682 (zmodDef_237 N q)) (auxDef_7160 N y)

theorem sqrt_sum_eq_lem_2 (N M : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    Real.sqrt (∑ _i : Fin N, (a * Real.sqrt M) ^ 2) = a * Real.sqrt ((M * N : ℕ) : ℝ) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [show (N : ℝ) * (a ^ 2 * M) = a ^ 2 * ((M * N : ℕ) : ℝ) by push_cast; ring]
  rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

theorem aux_le_lem_5798 {Θ : ℝ} (hΘ : 100 ≤ Θ) : (10 : ℝ) ^ 9 * Θ ≤ Θ ^ 7 := by
  have aux_sym_10106 : (100 : ℝ) ^ 6 ≤ Θ ^ 6 := pow_le_pow_left₀ (by norm_num) hΘ 6
  have h := mul_le_mul_of_nonneg_right aux_sym_10106 (by linarith : (0 : ℝ) ≤ Θ)
  calc (10 : ℝ) ^ 9 * Θ ≤ 100 ^ 6 * Θ := mul_le_mul_of_nonneg_right (by norm_num) (by linarith)
    _ ≤ Θ ^ 6 * Θ := h
    _ = Θ ^ 7 := by ring

theorem aux_le_lem_46 {n M Θ ε o L : ℝ} (aux_sym_1930 : 0 ≤ n) (aux_sym_7333 : 0 ≤ M) (hΘ : 100 ≤ Θ) (hn : n ≤ Θ) (hM : M ≤ Θ)
    (hε0 : 0 ≤ ε) (aux_sym_3785 : ε ≤ 1) (h_step_6475 : 0 ≤ o) (h_step_6791 : o ≤ 1) (h_step_14704 : 0 ≤ L) (hL : L ≤ Θ) :
    10 * ((Real.sqrt n + ε + 1) * Real.sqrt M + o + 1) * L ≤ Θ ^ 3 := by
  have hsn : Real.sqrt n ≤ Real.sqrt Θ := Real.sqrt_le_sqrt hn
  have h_step_35520 : Real.sqrt M ≤ Real.sqrt Θ := Real.sqrt_le_sqrt hM
  have h_step_47355 : 0 ≤ Real.sqrt M := Real.sqrt_nonneg _
  have aux_sym_2090 : Real.sqrt Θ * Real.sqrt Θ = Θ := Real.mul_self_sqrt (by linarith)
  have h_step_40696 : 10 ≤ Real.sqrt Θ := by
    rw [show (10 : ℝ) = Real.sqrt (10 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hν : (Real.sqrt n + ε + 1) * Real.sqrt M ≤ (Real.sqrt Θ + 2) * Real.sqrt Θ :=
    mul_le_mul (by linarith) h_step_35520 h_step_47355 (by linarith)
  have h_step_30231 : 2 * Real.sqrt Θ + 2 ≤ Θ := by
    have := mul_le_mul_of_nonneg_right h_step_40696 (by linarith : (0 : ℝ) ≤ Real.sqrt Θ)
    linarith
  have hsum : (Real.sqrt n + ε + 1) * Real.sqrt M + o + 1 ≤ 2 * Θ := by
    have : (Real.sqrt Θ + 2) * Real.sqrt Θ = Θ + 2 * Real.sqrt Θ := by rw [add_mul, aux_sym_2090, mul_comm 2]
    linarith
  have h0 : 0 ≤ (Real.sqrt n + ε + 1) * Real.sqrt M + o + 1 := by positivity
  calc 10 * ((Real.sqrt n + ε + 1) * Real.sqrt M + o + 1) * L ≤ 10 * (2 * Θ) * Θ :=
        mul_le_mul (by linarith) hL h_step_14704 (by linarith)
    _ = 20 * Θ * Θ := by ring
    _ ≤ Θ * Θ * Θ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
        (by linarith)
    _ = Θ ^ 3 := by ring

theorem aux_le_lem_5343 {N D h T Θ : ℝ} (hD0 : 0 ≤ D) (aux_sym_8602 : 0 ≤ h) (aux_sym_4786 : 0 ≤ T) (h_step_38920 : N ≤ T) (h_step_39816 : D ≤ h * Θ)
    (h_step_256 : (10 : ℝ) ^ 9 * Θ ≤ T) : N * D ≤ h * T ^ 2 / 10 ^ 9 := by
  rw [le_div_iff₀ (by norm_num)]
  calc N * D * 10 ^ 9 ≤ T * (h * Θ) * 10 ^ 9 :=
        mul_le_mul_of_nonneg_right (mul_le_mul h_step_38920 h_step_39816 hD0 aux_sym_4786) (by norm_num)
    _ = (T * h) * (10 ^ 9 * Θ) := by ring
    _ ≤ (T * h) * T := mul_le_mul_of_nonneg_left h_step_256 (mul_nonneg aux_sym_4786 aux_sym_8602)
    _ = h * T ^ 2 := by ring

theorem aux_sym_33 {h T Θ : ℝ} (aux_sym_9572 : 1 ≤ T) (hh : T ^ 10 ≤ h) (h_step_36435 : Real.log (h * T) ≤ Θ)
    (h_step_23698 : Real.log T ≤ Θ) (h2 : 2 * Θ ≤ T) : T ^ 5 * Real.log (h * T ^ 2) ≤ h := by
  have aux_sym_4786 : 0 < T := by linarith
  have aux_sym_8602 : 0 < h := lt_of_lt_of_le (pow_pos aux_sym_4786 _) hh
  have h_step_39578 : Real.log (h * T ^ 2) ≤ T := by
    rw [show h * T ^ 2 = (h * T) * T by ring, Real.log_mul (by positivity) aux_sym_4786.ne']
    linarith
  have aux_sym_10106 : T ^ 6 ≤ T ^ 10 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
  calc T ^ 5 * Real.log (h * T ^ 2) ≤ T ^ 5 * T := mul_le_mul_of_nonneg_left h_step_39578 (by positivity)
    _ = T ^ 6 := by ring
    _ ≤ h := aux_sym_10106.trans hh

theorem sqrt_of_zmod_lem {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {τ : Type} [Fintype τ] [DecidableEq τ] {P : τ → aux_sym_2427}
    {q : τ → ℕ} [∀ α, NeZero (q α)] {D R o ε : ℝ} (N : ℕ) (s : AuxStruct23 w sc h η P q D R o ε) (hε0 : 0 ≤ ε)
    (h_step_25833 : 0 ≤ η) (J : ∀ α, w.AuxNs3805 sc (q α) (aux_sym_9581 h η P α))
    (h_step_20624 : aux_sym_7087 (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302) (AuxStruct302.aux_decl_151 fun α => (s.ζ α).toAuxStruct302)
      (η * Real.sqrt (Fintype.card τ)))
    (X : aux_sym_1797 → ∀ k : τ × Fin N, ZMod (q k.1)) (hX : AuxNs2909 X) :
    dist ((zmodDef_175 N s.y).Y X) (w.zmodNnrealDef_11 N J fun k ω => X ω k) ≤
      (ε + η) * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) := by
  let V : aux_sym_1797 → Fin N → ∀ α, ZMod (q α) := fun o i α => X o (α, i)
  have hV : AuxNs2909 V :=
    aux_lem_24513 (aux_lem_1225 N (q := q)) _
      (aux_lem_24513 (AuxNs207.aux_lem_18682 (zmodDef_237 N q)) X hX)
  have h1 : dist ((AuxStruct302.aux_decl_151 fun _ : Fin N => s.y).Y V)
      ((AuxStruct302.aux_decl_151 fun _ : Fin N => AuxStruct302.aux_decl_151 fun α => (s.ζ α).toAuxStruct302).Y V) ≤
        Real.sqrt (∑ _i : Fin N, (ε * Real.sqrt (Fintype.card τ)) ^ 2) :=
    aux_sym_7087.aux_decl_151 (fun _ : Fin N => s.aux_sym_3679) V hV
  have h2 : dist ((AuxStruct302.aux_decl_151 fun _ : Fin N => AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302).Y V)
      ((AuxStruct302.aux_decl_151 fun _ : Fin N => AuxStruct302.aux_decl_151 fun α => (s.ζ α).toAuxStruct302).Y V) ≤
        Real.sqrt (∑ _i : Fin N, (η * Real.sqrt (Fintype.card τ)) ^ 2) :=
    aux_sym_7087.aux_decl_151 (fun _ : Fin N => h_step_20624) V hV
  have h3 := ZmodNnrealNs3.of_zmod_nnreal_lem_3 N J X hX
  rw [sqrt_sum_eq_lem_2 N _ hε0] at h1
  rw [sqrt_sum_eq_lem_2 N _ h_step_25833] at h2
  change dist ((AuxStruct302.aux_decl_151 fun _ : Fin N => s.y).Y V) _ ≤ _
  rw [← h3]
  have ht := dist_triangle ((AuxStruct302.aux_decl_151 fun _ : Fin N => s.y).Y V)
    ((AuxStruct302.aux_decl_151 fun _ : Fin N => AuxStruct302.aux_decl_151 fun α => (s.ζ α).toAuxStruct302).Y V)
    ((AuxStruct302.aux_decl_151 fun _ : Fin N => AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302).Y V)
  rw [dist_comm ((AuxStruct302.aux_decl_151 fun _ : Fin N => AuxStruct302.aux_decl_151 fun α => (s.ζ α).toAuxStruct302).Y V)] at ht
  have e : (ε + η) * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) =
      ε * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) + η * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) := by ring
  rw [e]
  exact ht.trans (add_le_add h1 h2)

set_option maxHeartbeats 800000 in
theorem zmod_dist_le_lem_23 (hH : expNnrealDef_4) : ∃ h_step_15061 C₀ : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ c : ℕ, ∀ {B x h_step_41925 Θ : ℝ} {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286}
    {h η : ℝ} {τ : Type} [Fintype τ] [DecidableEq τ] [Nonempty τ] {P : τ → aux_sym_2427} {m : ℕ} {q : τ → ℕ}
    [∀ α, NeZero (q α)] {D R o ε : ℝ} (N : ℕ),
    1 ≤ x → AuxNs3481 ce c C₀ B x h_step_41925 Θ sc h η (Fintype.card τ) → m ≤ sc.n → (∀ α, (P α).AuxNs149 m 0 (AuxNs5455.logDef_54 η)) →
    (∀ α, Real.log (q α) ≤ Θ) → 0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) →
    0 ≤ ε → ε ≤ 1 → Θ ^ 2 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) →
    ∀ s : AuxStruct23 w sc h η P q D R o ε,
      AuxNs243 (zmodDef_175 N s.y) (Θ ^ 3 * Real.sqrt N) (N * D + h) (Real.sqrt N * o + 1 / sc.T) ∧
      (∀ (J : ∀ α, w.AuxNs3805 sc (q α) (aux_sym_9581 h η P α)) (X : aux_sym_1797 → ∀ k : τ × Fin N, ZMod (q k.1)), AuxNs2909 X →
        dist ((zmodDef_175 N s.y).Y X) (w.zmodNnrealDef_11 N J fun k ω => X ω k) ≤
          (ε + η) * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ)) ∧
      ∀ S Λ em : ℝ, AuxNs462 s.y S Λ em → AuxNs462 (zmodDef_175 N s.y) S (N * Λ) (N * em) := by
  obtain ⟨h_step_47002, C₁, aux_sym_10149, -, Hn⟩ := log_sqrt_le_lem_86 hH
  obtain ⟨h_step_53793, C₂, aux_sym_2554, -, h_step_12551⟩ := log_sqrt_le_lem_64 hH
  obtain ⟨h_step_40920, aux_sym_9083⟩ := aux_le_lem_7664 10
  refine ⟨max h_step_47002 (max h_step_53793 h_step_40920), max (max C₁ C₂) 10, fun ce hce => ?_⟩
  obtain ⟨c₁, h_step_28628⟩ := Hn ce (le_trans (le_max_left _ _) hce)
  obtain ⟨c₂, h_step_47715⟩ := h_step_12551 ce (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce)
  obtain ⟨c₃, h_step_35067⟩ := aux_sym_9083 ce (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce)
  refine ⟨max (max c₁ c₂) (max c₃ 7), ?_⟩
  intro B x h_step_41925 Θ w sc h η τ _ _ _ P m q _ D R o ε N hx hS hmn hP h_step_42165 h_step_12408 h_step_11209 hD0 h_step_39816 h_step_6475 h_step_52891 hε0 aux_sym_3785 h_step_48188 h_step_38920 s
  have hc1 : c₁ ≤ max (max c₁ c₂) (max c₃ 7) := (le_max_left c₁ c₂).trans (le_max_left _ _)
  have aux_sym_514 : c₂ ≤ max (max c₁ c₂) (max c₃ 7) := (le_max_right c₁ c₂).trans (le_max_left _ _)
  have hc3 : c₃ ≤ max (max c₁ c₂) (max c₃ 7) := (le_max_left c₃ _).trans (le_max_right _ _)
  have h_step_8279 : 7 ≤ max (max c₁ c₂) (max c₃ 7) := (le_max_right c₃ _).trans (le_max_right _ _)
  have aux_sym_9197 : C₁ ≤ max (max C₁ C₂) 10 := (le_max_left _ _).trans (le_max_left _ _)
  have aux_sym_2752 : C₂ ≤ max (max C₁ C₂) 10 := (le_max_right _ _).trans (le_max_left _ _)
  have aux_sym_2909 : 10 ≤ max (max C₁ C₂) 10 := le_max_right _ _
  have hSn := AuxNs3481.mono hx hc1 aux_sym_9197 le_rfl hS
  have h_step_16336 := AuxNs3481.mono hx aux_sym_514 aux_sym_2752 le_rfl hS
  have h_step_24276 := AuxNs3481.mono hx hc3 aux_sym_2909 le_rfl hS
  obtain ⟨-, -, -, h_step_51151, h_step_40926, env, hr, -, -, h_step_6216⟩ := h_step_35067 hx h_step_24276
  have h_step_16016 : (100 : ℝ) ≤ Θ := hS.step.ge
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_5602 : h_step_41925 ≤ Θ := hS.fld_583
  have h_step_45788 : (Fintype.card τ : ℝ) ≤ Θ := hS.step.names
  have h_step_33223 : Θ ^ 7 ≤ sc.T := (pow_le_pow_right₀ h_step_36657 h_step_8279).trans hS.step.pow_le
  have h_step_44267 : Θ ≤ Θ ^ 7 := le_self_pow₀ h_step_36657 (by norm_num)
  have h_step_256 : (10 : ℝ) ^ 9 * Θ ≤ sc.T := (aux_le_lem_5798 h_step_16016).trans h_step_33223
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_2986 : 1 ≤ Real.log sc.T := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have h_step_35979 : Real.log sc.T ≤ Θ := env.aux_sym_10458.trans h_step_5602
  have hTY : sc.T ≤ sc.Y := by
    have h_step_32167 : sc.T ≤ h * sc.T := by
      have h1 : (1 : ℝ) ≤ h := (one_le_pow₀ aux_sym_9572).trans h_step_6216
      nlinarith
    linarith
  have h_step_8188 : 1 ≤ Real.log sc.Y := h_step_2986.trans (Real.log_le_log aux_sym_4786 hTY)
  have h_step_4250 : (sc.n : ℝ) ≤ Θ := by
    have h1 := mul_le_mul_of_nonneg_left h_step_8188 (Nat.cast_nonneg sc.n : (0 : ℝ) ≤ sc.n)
    linarith [env.log_fld_55]
  have aux_sym_8602 : 0 < h := lt_of_lt_of_le (pow_pos aux_sym_4786 _) h_step_6216
  have h_step_41457 : o ≤ 1 := h_step_52891.trans (Real.rpow_le_one_of_one_le_of_nonpos aux_sym_9572 (by norm_num))
  have h_step_8394 : sc.T ^ (1 / 2000 : ℝ) ≤ sc.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (show (1 / 2000 : ℝ) ≤ 1 by norm_num)
  have aux_sym_3331 : (N : ℝ) ≤ sc.T := h_step_38920.trans h_step_8394
  have hσ1 : (1 : ℝ) ≤ Fintype.card τ := by exact_mod_cast Fintype.card_pos
  have hb1 : 1 ≤ Real.sqrt (Fintype.card τ) := Real.one_le_sqrt.mpr hσ1
  refine ⟨?_, fun J X hX => sqrt_of_zmod_lem N s hε0 hS.fld_2681.le J (h_step_47715 hx h_step_16336 hmn hP h_step_42165 J s.ζ) X hX, ?_⟩
  ·
    have h_step_14260 := h_step_28628 (q := q) hx hSn hmn hP h_step_42165 h_step_6475 h_step_52891 hε0 s
    have h_step_31800 : 1 ≤ (Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card τ) + o := by
      have := one_le_mul_of_one_le_of_one_le (by linarith [Real.sqrt_nonneg (sc.n : ℝ)] :
        (1 : ℝ) ≤ Real.sqrt sc.n + ε + 1) hb1
      linarith
    have h_step_22190 : N * D ≤ h * sc.T ^ 2 / 10 ^ 9 := aux_le_lem_5343 hD0 aux_sym_8602.le aux_sym_4786.le aux_sym_3331 h_step_39816 h_step_256
    have h_step_14946 : R ^ 2 ≤ N := (pow_le_pow_left₀ h_step_12408 h_step_11209 2).trans h_step_48188
    have hRT : R ≤ sc.T := by linarith
    have h_step_50180 := log_sqrt_lem_5 hr hRT aux_sym_3331 h_step_22190 s.rat h_step_14260 h_step_14946 h_step_31800
    have h_step_19484 := aux_lem_9576 (AuxNs207.aux_lem_18682 (zmodDef_237 N q))
      (aux_lem_9576 (aux_lem_1225 N (q := q)) h_step_50180)
    refine aux_lem_32701 h_step_19484 ?_ ?_ le_rfl
    · have h_step_2030 := aux_le_lem_46 (Nat.cast_nonneg sc.n) (Nat.cast_nonneg (Fintype.card τ)) h_step_16016 h_step_4250 h_step_45788 hε0 aux_sym_3785
        h_step_6475 h_step_41457 (by linarith) h_step_35979
      have aux_sym_6804 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
      have := mul_le_mul_of_nonneg_left h_step_2030 aux_sym_6804
      calc 10 * Real.sqrt N * ((Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card τ) + o + 1) *
            Real.log sc.T = Real.sqrt N *
            (10 * ((Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card τ) + o + 1) * Real.log sc.T) := by ring
        _ ≤ Real.sqrt N * Θ ^ 3 := this
        _ = Θ ^ 3 * Real.sqrt N := by ring
    · have := aux_sym_33 aux_sym_9572 h_step_6216 (hS.hT.trans h_step_5602) h_step_35979 (by linarith)
      linarith
  ·
    intro S Λ em hm
    exact aux_lem_29905 _ (aux_lem_29905 _ (aux_sym_10207.AuxNs200.AuxNs1923.aux_lem_9926 (N := N) (F := fun _ => s.y) fun _ => hm))

end aux_sym_10207.AuxNs200.AuxNs1625.ZmodDistNs

end
