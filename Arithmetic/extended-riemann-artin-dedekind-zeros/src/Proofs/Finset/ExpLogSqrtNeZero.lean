module
public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.General.LogNnrealDefs3
public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasureExpLog2
public import Proofs.General.ExpLogSqrtLe13
public import Proofs.Metric.ZmodDistLog8
public import Proofs.Finset.ExpLogNnrealEq5
public import Proofs.General.NnrealEq11

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs1498

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455

open Classical

private theorem aux_ne_zero_lem_672 {σ₀ : Type} {η : ℝ} {m : ℕ} {g : σ₀ → ℤ → ℕ} (hη : 0 < η) (hD : expDef_21 η m g)
    (a : σ₀) : ∀ k, g a k ≠ 0 → 0 ≤ k ∧ k < logDef_54 η := by
  intro k hk
  obtain ⟨h1, h2⟩ := hD.2 a k hk
  constructor
  · by_contra hneg
    have aux_sym_6640 : k ≤ -1 := by omega
    have aux_sym_969 : (k : ℝ) ≤ -1 := by exact_mod_cast aux_sym_6640
    have aux_sym_9068 : (k : ℝ) * η < 0 := by nlinarith
    have h_step_54209 := Real.exp_lt_exp.mpr aux_sym_9068
    rw [Real.exp_zero] at h_step_54209
    norm_num at h1
    linarith
  · have hl := Real.log_le_log (Real.exp_pos _) h2
    rw [Real.log_exp] at hl
    have h_step_36220 : Real.log 1.47 < Real.log 1.8 := Real.log_lt_log (by norm_num) (by norm_num)
    have h3 : (k : ℝ) + 1 < Real.log 1.8 / η := by
      rw [lt_div_iff₀ hη]
      linarith
    have h4 : Real.log 1.8 / η ≤ (logDef_54 η : ℝ) := by
      unfold logDef_54
      exact Int.le_ceil _
    have h5 : ((k + 1 : ℤ) : ℝ) < ((logDef_54 η : ℤ) : ℝ) := by
      push_cast
      linarith
    have aux_sym_10106 : k + 1 < logDef_54 η := by exact_mod_cast h5
    omega

private theorem sum_eq_lem_373 {σ₀ : Type} [Fintype σ₀] {r : ℕ} (f : σ₀ × Fin (r + 1) → ℝ) (N : ℕ) :
    ∑ α : (σ₀ × Fin N) × Fin (r + 1), f (α.1.1, α.2) = (N : ℝ) * ∑ α : σ₀ × Fin (r + 1), f α := by
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.mul_sum]

private theorem aux_lem_27648 {ce c c' : ℕ} {B x : ℝ} {sc : AuxStruct286} {h : ℝ} (hx : 1 ≤ x) (hc : c ≤ c')
    (hs : AuxNs4777.LogStruct9 ce c' B x sc h) : AuxNs4777.LogStruct9 ce c B x sc h := by
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
  have hG : (1 : ℝ) ≤ sc.G := hT.trans sc.aux_sym_10381
  have hh : (1 : ℝ) ≤ h := (one_le_pow₀ hT).trans hs.fld_2143
  have h_step_36435 : (1 : ℝ) ≤ h * sc.T := by nlinarith
  refine ⟨(pow_le_pow_right₀ hx hc).trans hs.aux_sym_5686, hs.aux_sym_9024, hs.fld_2017, (pow_le_pow_right₀ hT hc).trans hs.fld_2143,
    (pow_le_pow_right₀ h_step_36435 hc).trans hs.aux_sym_4805, (pow_le_pow_right₀ h_step_36435 hc).trans hs.fld_1990, hs.fld_1650, ?_, hs.aux_sym_3345,
    hs.log_fld_51, (pow_le_pow_right₀ h_step_36435 hc).trans hs.fld_2759, (pow_le_pow_right₀ hG hc).trans hs.fld_1383, hs.aux_sym_3761, hs.fld_2550⟩
  have hz : (sc.T ^ c')⁻¹ ≤ (sc.T ^ c)⁻¹ :=
    inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ hT hc)
  intro P hP
  obtain ⟨h1, h2⟩ := hs.thin P hP
  refine ⟨h1, h2.trans ?_⟩
  have : (0 : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := Nat.cast_nonneg _
  nlinarith

private theorem aux_le_lem_9479 {P K Wo L h X D aux_sym_3296 aux_sym_5232 C C₇ : ℝ} (hP : 1 ≤ P) (hK : 1 ≤ K) (hh : 0 ≤ h)
    (hX : 0 ≤ X) (h_step_49988 : 1 ≤ C₇) (hC : 10 * C₇ + 200 ≤ C) (hD : D ≤ h * Wo * L + h * K * X) (h_step_13241 : aux_sym_3296 ≤ h)
    (h_step_16490 : aux_sym_5232 ≤ 2 * h) :
    P * (10 * (D + aux_sym_3296)) + aux_sym_5232 ≤ h * (P * (10 * Wo)) * L + C * h * (P * K) * (X + 1) := by
  have hP0 : 0 ≤ P := by linarith
  have a1 : P * D ≤ P * (h * Wo * L + h * K * X) := mul_le_mul_of_nonneg_left hD hP0
  have a2 : P * aux_sym_3296 ≤ P * h := mul_le_mul_of_nonneg_left h_step_13241 hP0
  have aux_sym_6438 : 1 ≤ P * K := one_le_mul_of_one_le_of_one_le hP hK
  have hPK : 0 ≤ h * (P * K) := mul_nonneg hh (by linarith)
  have aux_sym_6135 : h ≤ h * (P * K) := le_mul_of_one_le_right hh aux_sym_6438
  have aux_sym_1912 : P * h ≤ h * (P * K) := by
    have := mul_le_mul_of_nonneg_left hK (mul_nonneg hP0 hh)
    nlinarith [this]
  have a7 : 0 ≤ (C - 12) * (h * (P * K) * (X + 1)) :=
    mul_nonneg (by linarith) (mul_nonneg hPK (by linarith))
  have aux_sym_10581 : 0 ≤ 2 * (h * (P * K) * X) := mul_nonneg (by norm_num) (mul_nonneg hPK hX)
  nlinarith [a1, a2, aux_sym_6135, aux_sym_1912, a7, aux_sym_10581]

set_option maxHeartbeats 800000 in
theorem exp_log_le_lem_49 (hH : expNnrealDef_4) : ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : AuxNs1686) (sc : AuxStruct286) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (N'' eq₂ e₃ : ℕ) (k₀ : ℤ) (D R o ν e U δ δ₁ h_step_45206 em X : ℝ),
    AuxNs4777.LogStruct9 ce c B x sc h → 1 ≤ x → LogStruct c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) →
    c * Real.log (h * sc.T) ≤ sc.n / 100 →
    0 < β → β ≤ 1 / 500 → 1 ≤ r → r ≤ m → (m : ℝ) ≤ sc.n → expDef_21 η m g →
    (∀ α k, expDef_28 η β k → r ≤ g α k) → Nonempty σ₀ → k₀ ≤ 0 → Real.exp (-(k₀ * η)) ≤ Θ →
    (2 : ℝ) ^ e₃ * sc.T ^ 10 ≤ 2 ^ eq₂ → sc.Y ^ sc.n * (h * sc.T) ^ c ≤ 2 ^ e₃ → eq₂ * Real.log 2 ≤ Θ →
    1 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * sc.T → 0 ≤ X →
    D ≤ h * (∑ α : σ₀ × Fin (r + 1), aux_sym_2427.wt (nnrealDef_143 (nnrealDef_104 r (g α.1) α.2) (1 / 2)) η m 0 (logDef_54 η)) *
        (eq₂ * Real.log 2) + h * Fintype.card (σ₀ × Fin (r + 1)) * X →
    (10 * R + Θ ^ C) ^ 2 ≤ N'' → (N'' : ℝ) ≤ sc.T → N'' * (10 * (D + sc.T ^ c)) ≤ h * sc.T ^ 2 / 10 ^ 9 →
    0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ e → e ≤ 1 → 0 ≤ δ →
    sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    0 ≤ δ₁ → 0 ≤ em → 0 ≤ h_step_45206 → h_step_45206 ≤ sc.T ^ (1 / 100 : ℝ) →
    SqrtNnrealCardStruct w sc h η (σ₀ × Fin (r + 1)) (2 ^ eq₂) (2 ^ e₃) (fun α => nnrealDef_143 (nnrealDef_104 r (g α.1) α.2) (1 / 2))
      (fun α => logNnrealDef_4 r η k₀ α.2) 0 (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁
      (sc.T ^ (1 / 1000 : ℝ)) h_step_45206 em →
    ∃ S : AuxNs5245 w sc h η β r (σ₀ × Fin N'') (2 ^ eq₂) (2 ^ e₃) (fun α => aux_sym_5972 r (g α.1.1) α.2) k₀
        (h * (∑ α : (σ₀ × Fin N'') × Fin (r + 1), aux_sym_2427.wt (aux_sym_5972 r (g α.1.1) α.2) η r 0
            ⌈Real.log 1.9 / η⌉) * (eq₂ * Real.log 2) +
          C * h * Fintype.card ((σ₀ × Fin N'') × Fin (r + 1)) * (X + 1))
        (C * Real.sqrt ((r + 1) * Fintype.card ((σ₀ × Fin N'') × Fin (r + 1))) * Real.log sc.T)
        (10 * Real.sqrt N'' * (o + sc.T ^ (-(9 / 10 : ℝ))))
        (C * Real.sqrt ((r + 1) * Fintype.card ((σ₀ × Fin N'') × Fin (r + 1))))
        (3 * sc.n * Real.log sc.Y) (U - C * r - c * Real.log sc.T) (10 * δ + aux_sym_7357.aux_decl_302 sc 9)
        (C * δ₁ + C * em + aux_sym_7357.aux_decl_302 sc 9) (sc.T ^ (1 / 1000 : ℝ)) (N'' * (10 * h_step_45206 + 300)) (10 * N'' * em),
      ∃ ζ : ∀ α : (σ₀ × Fin N'') × Fin (r + 1), ZmodDistLogStruct2 w sc (2 ^ eq₂) ((aux_sym_5972 r (g α.1.1) α.2).aux_sym_3831 h η),
        (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α)) ∧
        aux_sym_7087 S.y (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302)
          ((10 * e + aux_sym_7357.aux_decl_302 sc 9) * Real.sqrt (Fintype.card ((σ₀ × Fin N'') × Fin (r + 1)))) := by
  obtain ⟨h_step_15061, C₇, h_step_49988, h_step_38289⟩ := exp_log_le_lem_95 hH
  refine ⟨h_step_15061, fun ce hce => ?_⟩
  obtain ⟨h_step_6337, h_step_2107⟩ := h_step_38289 ce hce
  refine ⟨10 * C₇ + 200, by linarith, fun C h_step_27643 => ?_⟩
  refine ⟨max (max (h_step_6337 + 1) 300) (⌈C₇⌉₊ + 2), fun cc hcc => ?_⟩
  have h_step_12360 : h_step_6337 + 1 ≤ cc := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hcc
  have h_step_14349 : 300 ≤ cc := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hcc
  have h_step_18842 : ⌈C₇⌉₊ + 2 ≤ cc := le_trans (le_max_right _ _) hcc
  intro Θ B x w sc h η β m r σ₀ _ _ g N'' eq₂ e₃ k₀ D R o ν e U δ δ₁ h_step_45206 em X
    hS hx hSt aux_sym_7077 h_step_45916 h_step_10953 hr1 hrm hmn h_step_29959 h_step_3053 aux_sym_8036 hk₀ h_step_49738 hq hq₁ heq aux_sym_6736 h_step_45917 aux_sym_1531 h_step_1528 aux_sym_2679 h_step_21322 h_step_48616 h_step_21087 h_step_22190
    aux_sym_543 h_step_46119 e0 e1 δ0 aux_sym_4540 aux_sym_9513 h_step_44166 aux_sym_10961 h_step_43768 h_step_6403 hUp
  have h_step_26622 : h_step_6337 ≤ cc := by omega
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_41466 : (0 : ℝ) < sc.T := by linarith
  have hΘ : (100 : ℝ) ≤ Θ := hSt.ge
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_2671 : ∀ k, k ≤ cc → Θ ^ k ≤ sc.T := fun k hk => (pow_le_pow_right₀ h_step_36657 hk).trans hSt.pow_le
  have aux_sym_7601 : Θ ≤ sc.T := by simpa using h_step_2671 1 (by omega)
  have h_step_17555 : ∀ k, k ≤ cc → sc.T ^ k ≤ h := fun k hk => (pow_le_pow_right₀ aux_sym_9572 hk).trans hS.fld_2143
  have h_step_23650 : (1 : ℝ) ≤ h := by simpa using h_step_17555 0 (by omega)
  have h_step_7459 : (0 : ℝ) < h := by linarith
  have h_step_17128 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_23650 aux_sym_9572
  have h_step_25833 := hSt.aux_sym_10092
  have h_step_8625 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have h_step_1806 : 0 ≤ aux_sym_7357.aux_decl_302 sc 9 := by
    unfold aux_sym_7357.aux_decl_302
    exact Real.rpow_nonneg h_step_41466.le _
  set K : ℝ := (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) with hK
  have hK1 : (1 : ℝ) ≤ K := by
    have : 0 < Fintype.card (σ₀ × Fin (r + 1)) := Fintype.card_pos
    rw [hK]
    exact_mod_cast this
  have hcard : ((Fintype.card ((σ₀ × Fin N'') × Fin (r + 1)) : ℕ) : ℝ) = N'' * K := by
    rw [hK]
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  set a : ℝ := ((r : ℝ) + 1) * K with ha
  have aux_sym_4153 : (1 : ℝ) ≤ a := by
    have : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    exact one_le_mul_of_one_le_of_one_le this hK1
  have hsa : 1 ≤ Real.sqrt a := Real.one_le_sqrt.mpr aux_sym_4153
  have h_step_6398 := aux_lem_27648 hx h_step_26622 hS
  have h_step_23739 : LogStruct h_step_6337 Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) :=
    { hSt with pow_le := (pow_le_pow_right₀ h_step_36657 h_step_26622).trans hSt.pow_le }
  have hq' : ((2 ^ e₃ : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ eq₂ : ℕ) : ℝ) := by
    push_cast
    exact hq
  have h_step_24518 : sc.Y ^ sc.n * (h * sc.T) ^ h_step_6337 ≤ ((2 ^ e₃ : ℕ) : ℝ) := by
    push_cast
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
    · exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_step_17128 h_step_26622) hY).trans hq₁
    · have h1 : sc.Y ^ sc.n * (h * sc.T) ^ h_step_6337 < 0 := mul_neg_of_neg_of_pos hY (pow_pos (by linarith) _)
      have h2 : (0 : ℝ) ≤ 2 ^ e₃ := by positivity
      linarith
  have h_step_7959 : Real.log ((2 ^ eq₂ : ℕ) : ℝ) ≤ Θ := by
    push_cast
    rw [Real.log_pow]
    exact heq
  have hrn : (r : ℝ) ≤ sc.n := le_trans (by exact_mod_cast hrm) hmn
  obtain ⟨h_step_33986, ζ, hζ, h_step_42453⟩ := h_step_2107 Θ B x w sc h η β m r σ₀ g (2 ^ eq₂) (2 ^ e₃) k₀ D R o ν e U δ δ₁
    (sc.T ^ (1 / 1000 : ℝ)) h_step_45206 em h_step_6398 h_step_23739 h_step_45916 h_step_10953 h_step_25833 hSt.aux_sym_6187 hr1 h_step_29959 h_step_3053 hk₀ hmn h_step_49738 hq' h_step_24518 h_step_7959
    aux_sym_6736 h_step_45917 aux_sym_8036 hrn rfl aux_sym_1531 h_step_1528 aux_sym_543 h_step_46119 δ0 aux_sym_4540 aux_sym_9513 h_step_44166 aux_sym_10961 h_step_43768 e0 e1 h_step_6403 hUp
  have h_step_35174 : (1 : ℝ) ≤ N'' := by
    have h1 : (0 : ℝ) ≤ Θ ^ C := Real.rpow_nonneg (by linarith) _
    exact (one_le_pow₀ (by linarith)).trans h_step_48616
  have hN1 : 1 ≤ N'' := by exact_mod_cast h_step_35174
  have hsN : 1 ≤ Real.sqrt N'' := Real.one_le_sqrt.mpr h_step_35174
  have h_step_54948 : Real.sqrt ((r + 1) * ((Fintype.card ((σ₀ × Fin N'') × Fin (r + 1)) : ℕ) : ℝ)) =
      Real.sqrt N'' * Real.sqrt a := by
    rw [hcard, ← Real.sqrt_mul (Nat.cast_nonneg _)]
    congr 1
    rw [ha]
    ring
  have h_step_10213 : AuxStruct74 (h * sc.T ^ 2) sc.T (1 / sc.T) := by
    have aux_sym_2979 : sc.T ^ 6 ≤ h := h_step_17555 6 (by omega)
    have aux_sym_8951 : (100 : ℝ) ^ 5 ≤ sc.T :=
      (pow_le_pow_left₀ (by norm_num) hΘ 5).trans (h_step_2671 5 (by omega))
    have h_step_3905 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ aux_sym_9572 (by norm_num)
    have h_step_29533 : sc.T ^ 2 ≤ h * sc.T ^ 2 := le_mul_of_one_le_left (pow_nonneg h_step_41466.le 2) h_step_23650
    refine ⟨by linarith, by norm_num at aux_sym_8951 ⊢; linarith, by linarith, ?_, le_refl _, ?_, ⟨sc.ω, ?_⟩⟩
    · have aux_sym_8291 : sc.T ^ 8 = sc.T ^ 6 * sc.T ^ 2 := by ring
      rw [aux_sym_8291]
      exact mul_le_mul_of_nonneg_right aux_sym_2979 (by positivity)
    · rw [div_le_one h_step_41466]
      exact aux_sym_9572
    · have e1 : h * sc.T ^ 2 ≤ (h * sc.T) ^ 2 := by
        calc h * sc.T ^ 2 ≤ h * (h * sc.T ^ 2) :=
              le_mul_of_one_le_left (mul_nonneg h_step_7459.le (pow_nonneg h_step_41466.le 2)) h_step_23650
          _ = (h * sc.T) ^ 2 := by ring
      calc (h * sc.T ^ 2) ^ 140 ≤ ((h * sc.T) ^ 2) ^ 140 :=
            pow_le_pow_left₀ (mul_nonneg h_step_7459.le (pow_nonneg h_step_41466.le 2)) e1 _
        _ = (h * sc.T) ^ 280 := by rw [← pow_mul]
        _ ≤ (h * sc.T) ^ cc := pow_le_pow_right₀ h_step_17128 (by omega)
        _ ≤ sc.ω.Λ := hS.fld_1990
  have h_step_6103 : 10 * R + Θ ^ C₇ ≤ sc.T := by
    set k := ⌈C₇⌉₊ with hk
    have aux_sym_6640 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by
      rw [hk]
      exact (Nat.ceil_pos.mpr (by linarith)).ne')
    have p1 : Θ ^ C₇ ≤ Θ ^ (k + 1) := by
      calc Θ ^ C₇ ≤ Θ ^ ((k + 1 : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h_step_36657 (by push_cast; linarith [Nat.le_ceil C₇])
        _ = Θ ^ (k + 1) := Real.rpow_natCast _ _
    have p2 : Θ ^ 2 ≤ Θ ^ (k + 1) := pow_le_pow_right₀ h_step_36657 (by omega)
    have aux_sym_838 : Θ ^ (k + 2) = Θ * Θ ^ (k + 1) := by ring
    have aux_sym_2364 : Θ ^ (k + 2) ≤ sc.T := h_step_2671 _ (by omega)
    have aux_sym_7726 : 0 ≤ Θ ^ (k + 1) := by positivity
    have aux_sym_8279 : 100 * Θ ≤ Θ ^ 2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right hΘ (by linarith)
    have aux_sym_9678 : 2 * Θ ^ (k + 1) ≤ Θ * Θ ^ (k + 1) := mul_le_mul_of_nonneg_right (by linarith) aux_sym_7726
    linarith
  have h_step_14946 : (10 * R + Θ ^ C₇) ^ 2 ≤ N'' := by
    have h1 : Θ ^ C₇ ≤ Θ ^ C := Real.rpow_le_rpow_of_exponent_le h_step_36657 (by linarith)
    have h2 : 0 ≤ 10 * R + Θ ^ C₇ := by
      have := Real.rpow_nonneg (show (0 : ℝ) ≤ Θ by linarith) C₇
      linarith
    exact (pow_le_pow_left₀ h2 (by linarith) 2).trans h_step_48616
  have h_step_55083 : (N'' : ℝ) * (10 * (D + sc.T ^ h_step_6337)) ≤ h * sc.T ^ 2 / 10 ^ 9 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) h_step_22190
    have := pow_le_pow_right₀ aux_sym_9572 h_step_26622
    linarith
  have h_step_5649 : 0 ≤ sc.T ^ (-(9 / 10 : ℝ)) := Real.rpow_nonneg h_step_41466.le _
  have h_step_42308 : sc.T ^ (-(9 / 10 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos aux_sym_9572 (by norm_num)
  have h_step_6791 : o ≤ 1 := h_step_46119.trans (Real.rpow_le_one_of_one_le_of_nonpos aux_sym_9572 (by norm_num))
  have h_step_23830 : 1 ≤ C₇ * Real.sqrt ((r + 1) * (Fintype.card (σ₀ × Fin (r + 1)) : ℝ)) +
      (10 * o + sc.T ^ (-(9 / 10 : ℝ))) := by
    have : C₇ * Real.sqrt a ≥ 1 := one_le_mul_of_one_le_of_one_le h_step_49988 hsa
    rw [ha, hK] at this
    linarith
  have h_step_33850 : 0 ≤ 10 * δ + aux_sym_7357.aux_decl_302 sc 9 := by linarith
  have h_step_48774 : 0 ≤ C₇ * δ₁ + C₇ * em + aux_sym_7357.aux_decl_302 sc 9 := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ C₇) h_step_44166
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ C₇) aux_sym_10961
    linarith
  obtain ⟨I', hI'⟩ := AuxNs5245.aux_sym_5050 h_step_10213 N'' hN1 h_step_6103 h_step_21087 h_step_55083 h_step_14946 h_step_23830 h_step_33850 h_step_48774 h_step_33986
  have hW : 10 * (∑ α : σ₀ × Fin (r + 1), aux_sym_2427.wt (nnrealDef_143 (nnrealDef_104 r (g α.1) α.2) (1 / 2)) η m 0 (logDef_54 η)) =
      ∑ α : σ₀ × Fin (r + 1), aux_sym_2427.wt (aux_sym_5972 r (g α.1) α.2) η r 0 ⌈Real.log 1.9 / η⌉ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    exact log_lem_47 h_step_25833 hr1 hrm (fun k => h_step_29959.1 α.1 k) (aux_ne_zero_lem_672 h_step_25833 h_step_29959 α.1)
      (Nat.lt_succ_iff.mp α.2.isLt)
  have hsum : (∑ α : (σ₀ × Fin N'') × Fin (r + 1), aux_sym_2427.wt (aux_sym_5972 r (g α.1.1) α.2) η r 0 ⌈Real.log 1.9 / η⌉) =
      N'' * ∑ α : σ₀ × Fin (r + 1), aux_sym_2427.wt (aux_sym_5972 r (g α.1) α.2) η r 0 ⌈Real.log 1.9 / η⌉ :=
    sum_eq_lem_373 (fun α => aux_sym_2427.wt (aux_sym_5972 r (g α.1) α.2) η r 0 ⌈Real.log 1.9 / η⌉) N''
  set Wo := ∑ α : σ₀ × Fin (r + 1), aux_sym_2427.wt (nnrealDef_143 (nnrealDef_104 r (g α.1) α.2) (1 / 2)) η m 0 (logDef_54 η) with h_step_51250
  have h_step_17757 : sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤ 2 * h := by
    have e1 : h * sc.T ^ 2 = (h * sc.T) * sc.T := by ring
    have e2 : Real.log (h * sc.T ^ 2) = Real.log (h * sc.T) + Real.log sc.T := by
      rw [e1, Real.log_mul (by positivity) (by positivity)]
    have aux_sym_7858 : Real.log sc.T ≤ sc.T := by
      have := Real.log_le_sub_one_of_pos h_step_41466
      linarith
    have aux_sym_755 : Real.log (h * sc.T ^ 2) ≤ 2 * sc.T := by
      rw [e2]
      linarith [hSt.hT]
    have aux_sym_6595 : sc.T ^ 6 ≤ h := h_step_17555 6 (by omega)
    calc sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤ sc.T ^ 5 * (2 * sc.T) :=
          mul_le_mul_of_nonneg_left aux_sym_755 (by positivity)
      _ = 2 * sc.T ^ 6 := by ring
      _ ≤ 2 * h := by linarith
  have hD' : (N'' : ℝ) * (10 * (D + sc.T ^ h_step_6337)) + sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤
      h * (∑ α : (σ₀ × Fin N'') × Fin (r + 1), aux_sym_2427.wt (aux_sym_5972 r (g α.1.1) α.2) η r 0
          ⌈Real.log 1.9 / η⌉) * (eq₂ * Real.log 2) +
        C * h * Fintype.card ((σ₀ × Fin N'') × Fin (r + 1)) * (X + 1) := by
    rw [hsum, hcard, ← hW]
    exact aux_le_lem_9479 h_step_35174 hK1 h_step_7459.le aux_sym_2679 h_step_49988 h_step_27643 h_step_21322 (h_step_17555 h_step_6337 (by omega)) h_step_17757
  have h_step_17170 : 10 * Real.sqrt N'' * (C₇ * Real.sqrt ((r + 1) * (Fintype.card (σ₀ × Fin (r + 1)) : ℝ)) +
      (10 * o + sc.T ^ (-(9 / 10 : ℝ))) + 1) * Real.log sc.T ≤
      C * Real.sqrt ((r + 1) * Fintype.card ((σ₀ × Fin N'') × Fin (r + 1))) * Real.log sc.T := by
    rw [h_step_54948]
    have e0 : Real.sqrt ((r + 1) * (Fintype.card (σ₀ × Fin (r + 1)) : ℝ)) = Real.sqrt a := by rw [ha, hK]
    rw [e0]
    have inner : C₇ * Real.sqrt a + (10 * o + sc.T ^ (-(9 / 10 : ℝ))) + 1 ≤ C₇ * Real.sqrt a + 20 * Real.sqrt a := by
      linarith
    have h_step_45125 : 0 ≤ Real.sqrt N'' := Real.sqrt_nonneg _
    calc 10 * Real.sqrt N'' * (C₇ * Real.sqrt a + (10 * o + sc.T ^ (-(9 / 10 : ℝ))) + 1) * Real.log sc.T
        ≤ 10 * Real.sqrt N'' * (C₇ * Real.sqrt a + 20 * Real.sqrt a) * Real.log sc.T := by
          apply mul_le_mul_of_nonneg_right _ h_step_8625
          exact mul_le_mul_of_nonneg_left inner (by linarith)
      _ = (10 * C₇ + 200) * (Real.sqrt N'' * Real.sqrt a) * Real.log sc.T := by ring
      _ ≤ C * (Real.sqrt N'' * Real.sqrt a) * Real.log sc.T :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_step_27643 (by positivity)) h_step_8625
  have h_step_44133 : Real.sqrt N'' * (10 * o + sc.T ^ (-(9 / 10 : ℝ))) + 1 / sc.T ≤
      10 * Real.sqrt N'' * (o + sc.T ^ (-(9 / 10 : ℝ))) := by
    have aux_sym_5336 : sc.T ^ (-1 : ℝ) ≤ sc.T ^ (-(9 / 10 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
    have aux_sym_5555 : 1 / sc.T = sc.T ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
    have aux_sym_3657 : sc.T ^ (-(9 / 10 : ℝ)) ≤ Real.sqrt N'' * sc.T ^ (-(9 / 10 : ℝ)) := le_mul_of_one_le_left h_step_5649 hsN
    have e1 : Real.sqrt N'' * (10 * o + sc.T ^ (-(9 / 10 : ℝ))) =
        10 * (Real.sqrt N'' * o) + Real.sqrt N'' * sc.T ^ (-(9 / 10 : ℝ)) := by ring
    have e2 : 10 * Real.sqrt N'' * (o + sc.T ^ (-(9 / 10 : ℝ))) =
        10 * (Real.sqrt N'' * o) + 10 * (Real.sqrt N'' * sc.T ^ (-(9 / 10 : ℝ))) := by ring
    rw [e1, e2, aux_sym_5555]
    linarith
  have h_step_3842 : Real.sqrt N'' * (C₇ * Real.sqrt ((r + 1) * (Fintype.card (σ₀ × Fin (r + 1)) : ℝ))) ≤
      C * Real.sqrt ((r + 1) * Fintype.card ((σ₀ × Fin N'') × Fin (r + 1))) := by
    rw [h_step_54948]
    have e0 : Real.sqrt ((r + 1) * (Fintype.card (σ₀ × Fin (r + 1)) : ℝ)) = Real.sqrt a := by rw [ha, hK]
    rw [e0]
    have h0 : 0 ≤ Real.sqrt N'' * Real.sqrt a := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h1 := mul_le_mul_of_nonneg_right (show C₇ ≤ C by linarith) h0
    linarith
  have hUt : U - C * r - cc * Real.log sc.T ≤ U - C₇ * r - h_step_6337 * Real.log sc.T := by
    have h1 : C₇ * r ≤ C * r :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    have h2 : (h_step_6337 : ℝ) * Real.log sc.T ≤ cc * Real.log sc.T :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_26622) h_step_8625
    linarith
  have h_step_2500 : C₇ * δ₁ + C₇ * em + aux_sym_7357.aux_decl_302 sc 9 ≤ C * δ₁ + C * em + aux_sym_7357.aux_decl_302 sc 9 := by
    have h1 : C₇ * δ₁ ≤ C * δ₁ := mul_le_mul_of_nonneg_right (by linarith) h_step_44166
    have h2 : C₇ * em ≤ C * em := mul_le_mul_of_nonneg_right (by linarith) aux_sym_10961
    linarith
  have h_step_1625 : (N'' : ℝ) * (10 * em) ≤ 10 * N'' * em := le_of_eq (by ring)
  obtain ⟨I'', h_step_53395⟩ := aux_eq_lem_13873 I' hD' h_step_17170 h_step_44133 h_step_3842 hUt (le_refl _) h_step_2500 (le_refl _) h_step_1625
  refine ⟨I'', fun α => ζ (α.1.1, α.2), fun α => hζ _, ?_⟩
  rw [h_step_53395]
  have h_step_10306 : 0 ≤ (10 * e + aux_sym_7357.aux_decl_302 sc 9) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) :=
    mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hfin := hI' ζ _ h_step_10306 h_step_42453
  convert hfin using 1
  rw [hcard, Real.sqrt_mul (Nat.cast_nonneg _), hK]
  ring

end aux_sym_10207.AuxNs259.AuxNs1498
