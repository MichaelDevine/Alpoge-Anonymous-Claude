module
public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.General.LogNnrealDefs3
public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasureExpLog2
public import Proofs.Measure.MeasureZmodFilter41
public import Proofs.ZMod.ZmodNnrealFinset3
public import Proofs.Measure.MeasureZmodDist39
public import Proofs.Finset.LogFinsetLe2


@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs6768

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455 aux_sym_10207.Filter aux_sym_10207.AuxNs829

open Classical

private theorem aux_lem_31694 {w : AuxNs1686} {Γ : Type} [Fintype Γ] {y y' : AuxStruct302 w Γ} {R R' o o' e : ℝ}
    (h : AuxNs5581 y R o) (hn : aux_sym_7087 y' y e) (he : e ≤ 0) (hR : R ≤ R') (ho : o ≤ o') : AuxNs5581 y' R' o' := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  refine ⟨u, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hu
    refine ⟨top_unique ?_, fun a ha => h2 a (lt_of_le_of_lt hR ha)⟩
    rw [← h1]
    exact u.anti (by linarith)
  · have h3 := hn X hX
    linarith [dist_triangle u (y.Y X) (y'.Y X), dist_comm (y.Y X) (y'.Y X)]

private theorem aux_le_lem_7263 {y T : ℝ} {k : ℕ} (hk : k ≠ 0) (hy : 0 ≤ y) (hT : y ^ k ≤ T) :
    y ≤ T ^ ((1 : ℝ) / k) := by
  calc y = (y ^ k) ^ ((k : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hy hk).symm
    _ ≤ T ^ ((k : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg hy k) hT (by positivity)
    _ = T ^ ((1 : ℝ) / k) := by rw [one_div]

theorem log_sqrt_le_lem_73 (hH : expNnrealDef_4) (hT : aux_sym_10207.AuxNs77.zmodExpLogDef_2) : ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ C₀ : ℝ,
    ∀ C : ℝ, C₀ ≤ C → ∀ A : ℝ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : AuxNs1686) (sc : AuxStruct286) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (aux_sym_491 : ℕ) (D R o ε U δ : ℝ),
    AuxNs4777.LogStruct9 ce c B x sc h → LogStruct c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → expDef_21 η m g → 0 < η → η ≤ 1 / 10000 → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q' →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ aux_sym_491 →
    (aux_sym_491 : ℝ) ≤ 2 / 5 * h * Θ ^ C →
    0 ≤ ε → ε ≤ 1 → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    aux_sym_7357.auxDef_12108 sc →
    ∀ S : AuxStruct309 w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
    ∀ (Q₀ Q₁ : ℕ) [NeZero Q₀] [NeZero Q₁], (q' : ℝ) * sc.T ^ 10 ≤ Q₀ → (q : ℝ) * sc.T ^ 10 ≤ Q₁ →
      (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q₁ → 3 * sc.n * Real.log sc.Y ≤ Real.log Q₁ → Real.log Q₁ ≤ U →
      Real.log Q₁ + Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ J : ∀ a : σ₀, w.AuxNs3805 sc Q₁ ((aux_sym_2427.aux_decl_583 (g a)).aux_sym_3831 h η),
    ∀ R' : ℕ, 2 / 5 * h * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ v : AuxNs269, (v = some (-1) ∨ v = some (-2) ∨ v = none) →
      AuxNs5581 (AuxStruct302.smul (aux_sym_4323 v) (aux_sym_86.aux_sym_201 (fun _ : σ₀ × Fin (r + 1) => Q₀) v 0 (nnrealDef_57 r (AuxStruct302.aux_decl_151 fun a => (J a).toAuxStruct96.toAuxStruct302))))
        (((Fintype.card σ₀ * R' : ℕ) : ℝ) / ((Real.toNNReal (2 / 5 * h)) : ℝ)) (Θ ^ (-A) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) / 200) := by
  refine ⟨0, fun ce _ => ⟨0, fun C _ A => ⟨2000 + 243 * (⌈|A|⌉₊ + 2), fun c hc => ?_⟩⟩⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ aux_sym_491 D R o ε U δ hs hst hr1 hrm hmn h_step_32633 h_step_25833 h_step_21851 h_step_55426 h_step_7959 hq'
    h_step_32113 h_step_23884 hε0 aux_sym_3785 hD0 hD1 hR1 aux_sym_8036 h_step_6475 h_step_6791 hδ aux_sym_8118 aux_sym_3777 aux_sym_9897 S Q₀ Q₁ _ _ h_step_17208 h_step_8187 h_step_44558 h_step_8188 h_step_54979 aux_sym_5417 J R'
    h_step_17547 h_step_3500 v aux_sym_6589
  haveI := aux_sym_8036
  have hc1 : 2000 ≤ c := le_trans (Nat.le_add_right 2000 _) hc
  have aux_sym_514 : (⌈|A|⌉₊ + 2) * 243 ≤ c := by
    rw [mul_comm]
    exact le_trans (Nat.le_add_left _ _) hc
  have hc0 : c ≠ 0 := Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le (by norm_num) hc1)
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_16016 : (100 : ℝ) ≤ Θ := hst.ge
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_23845 : (0 : ℝ) ≤ Θ := by linarith
  have h_step_7883 : ∀ k : ℕ, k ≤ c → Θ ^ k ≤ sc.T := fun k hk => (pow_le_pow_right₀ h_step_36657 hk).trans hst.pow_le
  have h_step_8675 : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (Θ ^ 2) ^ 1000 ≤ sc.T := by
      rw [← pow_mul, show 2 * 1000 = 2000 by norm_num]
      exact h_step_7883 2000 hc1
    have h2 := aux_le_lem_7263 (k := 1000) (by norm_num) (pow_nonneg h_step_23845 2) h1
    rwa [show ((1000 : ℕ) : ℝ) = 1000 by norm_num] at h2
  have h_step_18324 : Θ + 4 ≤ Θ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right h_step_16016 h_step_23845
    rw [sq]
    linarith
  have hσ1 : 1 ≤ Fintype.card σ₀ := Fintype.card_pos
  have hMr : (r : ℝ) + 1 ≤ Fintype.card (σ₀ × Fin (r + 1)) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    have h1 : (1 : ℝ) ≤ Fintype.card σ₀ := by exact_mod_cast hσ1
    have h2 : (0 : ℝ) ≤ (r : ℝ) + 1 := by positivity
    exact le_mul_of_one_le_left h2 h1
  have h_step_45788 : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ Θ := hst.names
  have hnm : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_step_19795 : ((aux_sym_4323 v : ℝ≥0) : ℝ) ≤ 4 := by
    cases v <;> norm_num [aux_sym_4323]
  have hρ : ((aux_sym_4323 v : ℝ≥0) : ℝ) + r + ((0 : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    push_cast
    linarith
  have hv' : ∀ u : ℤ, v = some u → |u| ≤ 2 := by
    rintro u rfl
    rcases aux_sym_6589 with h | h | h
    · cases h
      norm_num
    · cases h
      norm_num
    · cases h
  have hY : (1 : ℝ) ≤ sc.Y := by
    have := (aux_sym_9833.AuxNs617.aux_le_lem_2013 sc).2
    linarith
  have h_step_33655 : (0 : ℝ) ≤ sc.Y := by linarith
  have h_step_23650 : (1 : ℝ) ≤ h := by
    have h1 : sc.T ^ c ≤ h := hs.fld_2143
    have h2 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ aux_sym_9572
    linarith
  have aux_sym_8602 : (0 : ℝ) < h := by linarith
  have h_step_36435 : h ≤ (h * sc.T) ^ c := by
    have h1 : h ≤ h * sc.T := le_mul_of_one_le_right aux_sym_8602.le aux_sym_9572
    have h2 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_23650 aux_sym_9572
    exact h1.trans (le_self_pow₀ h2 hc0)
  have h_step_4788 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q₀ := by
    have hτ : sc.T * h⁻¹ ≤ sc.τ := hs.fld_2550
    have h_step_53901 : (10 : ℝ) ≤ sc.T ^ 10 := by
      have := le_self_pow₀ aux_sym_9572 (by norm_num : (10 : ℕ) ≠ 0)
      linarith
    have h_step_29079 : sc.Y ^ sc.n ≤ sc.Y ^ (3 * sc.n) := pow_le_pow_right₀ hY (Nat.le_mul_of_pos_left _ (by norm_num))
    have h_step_35208 : (0 : ℝ) ≤ sc.Y ^ (3 * sc.n) := pow_nonneg h_step_33655 _
    have h_step_47470 : sc.Y ^ (3 * sc.n) * h ≤ q' := le_trans (mul_le_mul_of_nonneg_left h_step_36435 h_step_35208) hq'
    have h_step_14648 : sc.Y ^ (3 * sc.n) * h * sc.T ^ 10 ≤ Q₀ :=
      le_trans (mul_le_mul_of_nonneg_right h_step_47470 (pow_nonneg aux_sym_4786.le 10)) h_step_17208
    have h1 : 10 * sc.Y ^ sc.n ≤ sc.T ^ 10 * sc.Y ^ (3 * sc.n) :=
      mul_le_mul h_step_53901 h_step_29079 (pow_nonneg h_step_33655 _) (pow_nonneg aux_sym_4786.le 10)
    have h_step_31128 : 0 ≤ sc.T * h⁻¹ := mul_nonneg aux_sym_4786.le (inv_nonneg.mpr aux_sym_8602.le)
    calc 10 * sc.Y ^ sc.n * sc.T ≤ (sc.T ^ 10 * sc.Y ^ (3 * sc.n)) * sc.T := mul_le_mul_of_nonneg_right h1 aux_sym_4786.le
      _ = sc.T * (sc.Y ^ (3 * sc.n) * sc.T ^ 10) := by ring
      _ = (sc.T * h⁻¹) * (sc.Y ^ (3 * sc.n) * h * sc.T ^ 10) := by
        field_simp
      _ ≤ sc.τ * Q₀ := mul_le_mul hτ h_step_14648 (by positivity) (by linarith [sc.aux_sym_3445])
  have hE := aux_sym_86.of_log_nnreal_lem_12 (Q := fun _ : σ₀ × Fin (r + 1) => Q₁)
    (Q' := fun _ : σ₀ × Fin (r + 1) => Q₀) aux_sym_9897 v hv' 0 (aux_sym_4323 v) hρ (fun α => J α.1) (fun _ => h_step_4788)
    (fun _ => aux_sym_5417) hnm
  have hN := (aux_sym_86.of_zmod_nnreal_lem_5 (q' := fun _ : σ₀ × Fin (r + 1) => Q₀) v 0
    (AuxNs3571.of_nnreal_lem_233 w r J)).smul (aux_sym_4323 v)
  refine aux_lem_31694 hE hN (by simp) ?_ ?_
  ·
    have h_step_50154 : 0 < 2 / 5 * h := by linarith
    rw [Real.coe_toNNReal _ h_step_50154.le, le_div_iff₀ h_step_50154]
    push_cast
    have hσ : (1 : ℝ) ≤ Fintype.card σ₀ := by exact_mod_cast hσ1
    have h_step_28969 : (0 : ℝ) ≤ R' := Nat.cast_nonneg _
    have h1 := le_mul_of_one_le_left h_step_28969 hσ
    have h2 : sc.G ^ 2 * (2 / 5 * h) = 2 / 5 * h * sc.G ^ 2 := mul_comm _ _
    linarith
  ·
    have h_step_17072 : (Θ ^ (⌈|A|⌉₊ + 2)) ^ 243 ≤ sc.T := by
      rw [← pow_mul]
      exact h_step_7883 _ aux_sym_514
    have h_step_6458 := aux_le_lem_7263 (k := 243) (by norm_num) (pow_nonneg h_step_23845 _) h_step_17072
    have h_step_1806 : aux_sym_7357.aux_decl_302 sc 5 = (sc.T ^ ((1 : ℝ) / ((243 : ℕ) : ℝ)))⁻¹ := by
      unfold aux_sym_7357.aux_decl_302
      rw [Real.rpow_neg aux_sym_4786.le]
      norm_num
    have h_step_28641 : 0 < Θ ^ A := Real.rpow_pos_of_pos (by linarith) A
    have hA : Θ ^ A * 200 ≤ Θ ^ (⌈|A|⌉₊ + 2) := by
      have h1 : Θ ^ A ≤ Θ ^ (⌈|A|⌉₊ : ℕ) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le h_step_36657 ((le_abs_self A).trans (Nat.le_ceil _))
      have h2 : (200 : ℝ) ≤ Θ ^ 2 := by
        have h3 := mul_le_mul_of_nonneg_right h_step_16016 h_step_23845
        rw [sq]
        linarith
      rw [pow_add]
      exact mul_le_mul h1 h2 (by norm_num) (pow_nonneg h_step_23845 _)
    have hM1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
    have aux_sym_6142 : 0 < Θ ^ (⌈|A|⌉₊ + 2) := pow_pos (by linarith) _
    rw [h_step_1806, Real.rpow_neg h_step_23845]
    have hfin : (Θ ^ A * 200)⁻¹ ≤ (Θ ^ A)⁻¹ * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) / 200 := by
      rw [mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (inv_nonneg.mpr h_step_28641.le) hM1) (by norm_num)
    exact ((inv_anti₀ aux_sym_6142 h_step_6458).trans (inv_anti₀ (mul_pos h_step_28641 (by norm_num)) hA)).trans hfin

end aux_sym_10207.AuxNs259.AuxNs6768
