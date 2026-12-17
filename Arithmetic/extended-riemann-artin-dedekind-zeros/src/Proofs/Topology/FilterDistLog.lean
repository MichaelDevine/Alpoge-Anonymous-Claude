module

public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.General.LogNnrealDefs3
public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasureExpLog2
public import Proofs.Measure.MeasureZmodFilter41
public import Proofs.Measure.MeasureFilterDist23
public import Proofs.Measure.MeasureDistNnreal16
public import Proofs.Measure.MeasureZmodDist39
public import Proofs.Measure.MeasureZmodFilter46
public import Proofs.ZMod.ZmodNnrealFinset3
public import Proofs.Metric.ZmodDistNnreal11
public import Proofs.General.ExpLogNnrealLe12

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs2130

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455 aux_sym_10207.Filter

open Classical

open aux_sym_10207.AuxNs829 (AuxNs269)

theorem aux_lem_31878 {Γ : Type} [Fintype Γ] {w : AuxNs1686} {y y' y'' : AuxStruct302 w Γ} {e e' : ℝ} (h : aux_sym_7087 y y' e)
    (h' : aux_sym_7087 y' y'' e') : aux_sym_7087 y y'' (e + e') := fun X hX =>
  (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem aux_lem_27641 {Γ : Type} [Fintype Γ] {w : AuxNs1686} {y y' : AuxStruct302 w Γ} {e e' : ℝ} (h : aux_sym_7087 y y' e)
    (he : e ≤ e') : aux_sym_7087 y y' e' := fun X hX => (h X hX).trans he

theorem aux_lem_23471 : auxDef_4804 (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by decide, fun v => by simp⟩

theorem of_nnreal_lem_30 {Γ : Type} [Fintype Γ] {w : AuxNs1686} {ϖ : ℝ≥0} (hϖ : 0 < ϖ) (R : ℕ)
    {z z' : AuxNs269 → AuxStruct302 w Γ} (h : ∀ v, aux_sym_7087 (z v) (z' v) 0) :
    aux_sym_7087 (nnrealDef_221 ϖ R z) (nnrealDef_221 ϖ R z') (6 * (ϖ : ℝ)⁻¹) := by
  have h1 := aux_sym_7087.aux_sym_5632 aux_sym_11033 aux_lem_23471 (by norm_num) hϖ R
    (z := fun i => AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 i)) (z (aux_sym_1160 i)))
    (z' := fun i => AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 i)) (z' (aux_sym_1160 i))) (e := 0)
    (fun i => by
      have := aux_sym_7087.smul (aux_sym_4323 (aux_sym_1160 i)) (h (aux_sym_1160 i))
      rw [mul_zero] at this
      exact this)
  intro X hX
  have h2 := aux_sym_7087.smul 3 h1 X hX
  unfold nnrealDef_221
  refine h2.trans (le_of_eq ?_)
  push_cast
  ring

theorem of_nnreal_lem_213 {Γ : Type} [Fintype Γ] {w : AuxNs1686} {c : ℝ≥0} (hc : c ≠ 0) {Z P : AuxStruct302 w Γ}
    (h : aux_sym_7087 (AuxStruct302.smul c⁻¹ Z) P 0) : aux_sym_7087 Z (AuxStruct302.smul c P) 0 := by
  intro X hX
  have e0 : c⁻¹ • Z.Y X = P.Y X := dist_le_zero.1 (h X hX)
  show dist (Z.Y X) (c • P.Y X) ≤ 0
  rw [← e0, smul_smul, mul_inv_cancel₀ hc, one_smul, dist_self]

theorem aux_le_lem_4955 {Y T τ h Q : ℝ} {n c : ℕ} (h_step_40752 : 1 ≤ Y) (h_step_49552 : 100 ≤ T) (h_step_23650 : 100 * T ≤ h) (hc : 2 ≤ c)
    (hτ : T * h⁻¹ ≤ τ) (hQ : Y ^ (3 * n) * (h * T) ^ c ≤ Q) : 10 * Y ^ n * T ≤ τ * Q := by
  have aux_sym_4786 : 0 < T := by linarith
  have aux_sym_8602 : 0 < h := by linarith
  have h_step_31128 : 0 ≤ τ := le_trans (by positivity) hτ
  have e1 : Y ^ n ≤ Y ^ (3 * n) := pow_le_pow_right₀ h_step_40752 (by omega)
  have h_step_17128 : (1 : ℝ) ≤ h * T := by nlinarith
  have e2 : (h * T) ^ 2 ≤ (h * T) ^ c := pow_le_pow_right₀ h_step_17128 hc
  have aux_sym_7858 : 10 * h ≤ (h * T) ^ 2 := by nlinarith
  have h_step_23350 : 0 < Y ^ n := by positivity
  have key : 10 * h * Y ^ n ≤ Y ^ (3 * n) * (h * T) ^ c := by
    calc 10 * h * Y ^ n ≤ (h * T) ^ c * Y ^ (3 * n) := mul_le_mul (aux_sym_7858.trans e2) e1 h_step_23350.le (by positivity)
      _ = _ := by ring
  calc 10 * Y ^ n * T = (T * h⁻¹) * (10 * h * Y ^ n) := by
        rw [show (T * h⁻¹) * (10 * h * Y ^ n) = 10 * Y ^ n * T * (h * h⁻¹) by ring, mul_inv_cancel₀ aux_sym_8602.ne',
          mul_one]
    _ ≤ τ * (Y ^ (3 * n) * (h * T) ^ c) := mul_le_mul hτ key (by positivity) h_step_31128
    _ ≤ τ * Q := mul_le_mul_of_nonneg_left hQ h_step_31128

set_option maxHeartbeats 800000 in
theorem log_sqrt_le_lem_12 (hH : expNnrealDef_4) (hT : aux_sym_10207.AuxNs77.zmodExpLogDef_2) : ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∀ A : ℝ,
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : AuxNs1686) (sc : AuxStruct286) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ),
    AuxNs4777.LogStruct9 ce c B x sc h → LogStruct c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → expDef_21 η m g → aux_sym_7357.auxDef_12108 sc → Nonempty σ₀ →
    ∀ (Q₁ Q₀ : ℕ) [NeZero Q₁] [NeZero Q₀], (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q₁ →
      Real.log Q₁ + Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) → sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ Q₀ →
    ∀ (J : ∀ a : σ₀, w.AuxNs3805 sc Q₁ ((aux_sym_2427.aux_decl_583 (g a)).aux_sym_3831 h η))
      (J₀ : ∀ α : σ₀ × Fin (r + 1), w.AuxNs3805 sc Q₀ ((nnrealDef_104 r (g α.1) α.2).aux_sym_3831 h η)),
    ∀ R' : ℕ, 2 / 5 * h * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
      aux_sym_7087 (nnrealDef_221 (Real.toNNReal (2 / 5 * h)) (Fintype.card σ₀ * R') fun v =>
      aux_sym_86.aux_sym_201 (fun _ : σ₀ × Fin (r + 1) => Q₀) v 0 (nnrealDef_57 r (AuxStruct302.aux_decl_151 fun a => (J a).toAuxStruct96.toAuxStruct302)))
        (AuxStruct302.smul (10 * r : ℝ≥0) (AuxStruct302.aux_decl_151 fun α => (J₀ α).toAuxStruct96.toAuxStruct302))
        (Θ ^ (-A) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by
  obtain ⟨h_step_10781, hN⟩ := ExpLogNs34.log_nnreal_le_lem_27 hH hT
  refine ⟨h_step_10781, fun ce hce A => ?_⟩
  obtain ⟨c1, hN⟩ := hN ce hce (A + 1)
  refine ⟨max c1 (⌈729 * (|A| + 3)⌉₊ + 2000), fun c hc => ?_⟩
  have hc1 : c1 ≤ c := le_trans (le_max_left _ _) hc
  have aux_sym_514 : ⌈729 * (|A| + 3)⌉₊ + 2000 ≤ c := le_trans (le_max_right _ _) hc
  intro Θ B x w sc h η m r σ₀ _ _ g h_step_55044 h_step_49494 h1r hrm hmn h_step_29959 h_step_50137 aux_sym_8036 Q₁ Q₀ _ _ hQ aux_sym_5417 h_step_38679 J J₀ R' h_step_17547 h_step_3500
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_16016 : (100 : ℝ) ≤ Θ := h_step_49494.ge
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_23845 : (0 : ℝ) < Θ := by linarith
  have h_step_9582 : 2000 ≤ c := by omega
  have aux_sym_7601 : Θ ^ c ≤ sc.T := h_step_49494.pow_le
  have h_step_50349 : Θ ≤ sc.T := le_trans (le_self_pow₀ h_step_36657 (by omega)) aux_sym_7601
  have h_step_29533 : sc.T ^ 2 ≤ h := le_trans (pow_le_pow_right₀ aux_sym_9572 (by omega)) h_step_55044.fld_2143
  have h_step_23650 : 100 * sc.T ≤ h := by nlinarith
  have aux_sym_8602 : 0 < h := by linarith
  have aux_sym_4939 : h ≤ sc.G := by
    have h_step_36435 : (1 : ℝ) ≤ h * sc.T := by nlinarith
    calc h ≤ h * sc.T := le_mul_of_one_le_right aux_sym_8602.le aux_sym_9572
      _ ≤ (h * sc.T) ^ c := le_self_pow₀ h_step_36435 (by omega)
      _ ≤ sc.G := h_step_55044.fld_2759
  set ϖ : ℝ≥0 := Real.toNNReal (2 / 5 * h) with h_step_1453
  have h_step_41469 : (ϖ : ℝ) = 2 / 5 * h := Real.coe_toNNReal _ (by positivity)
  have h_step_47700 : 0 < ϖ := by rw [← NNReal.coe_pos, h_step_41469]; positivity
  have h_step_3930 : sc.T ≤ ϖ := by rw [h_step_41469]; nlinarith
  have h_step_27148 : (ϖ : ℝ) ≤ sc.G := by rw [h_step_41469]; nlinarith
  have h_step_43725 : Fintype.card (σ₀ × Fin (r + 1)) = Fintype.card σ₀ * (r + 1) := by
    simp [Fintype.card_prod, Fintype.card_fin]
  have h_step_19439 : 0 < Fintype.card σ₀ := Fintype.card_pos
  have hrM : r + 1 ≤ Fintype.card (σ₀ × Fin (r + 1)) := by rw [h_step_43725]; nlinarith
  have h_step_32357 : Fintype.card σ₀ ≤ Fintype.card (σ₀ × Fin (r + 1)) := by rw [h_step_43725]; nlinarith
  have h_step_45788 : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ Θ := h_step_49494.names
  have h_step_40464 : (Fintype.card σ₀ : ℝ) ≤ Θ := le_trans (by exact_mod_cast h_step_32357) h_step_45788
  have h_step_8765 : (r : ℝ) + 1 ≤ Θ := le_trans (by exact_mod_cast hrM) h_step_45788
  have h_step_8675 : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (Θ ^ 2) ^ (1000 : ℕ) ≤ sc.T := by
      rw [← pow_mul]; exact (pow_le_pow_right₀ h_step_36657 (by omega)).trans aux_sym_7601
    have e : ((Θ ^ 2) ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) = Θ ^ 2 := by
      rw [show (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
    calc Θ ^ 2 = ((Θ ^ 2) ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := e.symm
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have h_step_18324 : Θ + 3 ≤ Θ ^ 2 := by nlinarith
  have hnm : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have aux_sym_1068 : (r : ℝ) + ((0 : ℕ) : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [Nat.cast_zero, add_zero]; linarith
  have h_step_50788 : sc.ω.S.Nonempty := Finset.nonempty_iff_ne_empty.2 fun hS => by
    have h1 := sc.ω.aux_sym_7409
    rw [hS, Finset.sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨P, hP⟩ := h_step_50788
  have h_step_10118 : (7 : ℝ) ≤ sc.Y := le_trans (by exact_mod_cast sc.ω.aux_sym_9979 P hP) (sc.aux_sym_7862 P hP).2
  have hq' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q₀ :=
    aux_le_lem_4955 (by linarith) h_step_49552 h_step_23650 (by omega) h_step_55044.fld_2550 h_step_38679
  have hQ' : 3 ^ r * ((r : ℝ) + 1) * (Q₀ : ℝ) * sc.T ^ 10 ≤ Q₁ := by
    have : 3 ^ r * ((r : ℝ) + 1) * (Q₀ : ℝ) * sc.T ^ 10 = (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
    rw [this]; exact hQ
  have h_step_53529 : (ϖ : ℝ) * sc.G ^ 2 ≤ R' := by rw [h_step_41469]; exact h_step_17547
  have hB := aux_sym_142.le_of_log_nnreal_lem_2 h_step_50137 (fun a => (J a).aux_sym_3831) (fun a => (J a).le_one) J aux_sym_1068 hnm hQ'
    aux_sym_5417 hq' h_step_3930 h_step_27148 h_step_53529 (le_refl (Fintype.card σ₀ * R'))
  have hρ : ∀ v, aux_sym_142.aux_sym_8906 0 v = 0 := by intro v; cases v <;> simp [aux_sym_142.aux_sym_8906]
  have hA := of_nnreal_lem_30 h_step_47700 (Fintype.card σ₀ * R')
    (z := fun v => aux_sym_86.aux_sym_201 (fun _ : σ₀ × Fin (r + 1) => Q₀) v 0
      (nnrealDef_57 r (AuxStruct302.aux_decl_151 fun a => (J a).toAuxStruct96.toAuxStruct302)))
    (z' := fun v => aux_sym_86.aux_sym_201 (fun _ : σ₀ × Fin (r + 1) => Q₀) v (aux_sym_142.aux_sym_8906 0 v)
      (aux_sym_86.zmodNnrealDef_29 (Q := fun _ : σ₀ × Fin (r + 1) => Q₁) (aux_sym_142.aux_sym_8906 0 v) fun α => J α.1))
    (fun v => by
      dsimp only
      rw [hρ v]
      exact aux_sym_86.of_zmod_nnreal_lem_5 v 0 (AuxNs3571.of_nnreal_lem_233 w r J))
  have h_step_43767 : ∀ a, aux_sym_7087 (aux_sym_142.zmodNnrealDef r 0 (J a) Q₀ ϖ R')
      (AuxStruct302.smul (10 * r : ℝ≥0) (AuxStruct302.aux_decl_151 fun β : Unit × Fin (r + 1) => (J₀ (a, β.2)).toAuxStruct96.toAuxStruct302))
      (Θ ^ (-(A + 1))) := fun a =>
    hN c hc1 Θ B x w sc h η m r (Fintype.card (σ₀ × Fin (r + 1))) (g a) h_step_55044 h_step_49494 hrM h1r hrm hmn
      ⟨fun _ k => h_step_29959.1 a k, fun _ k => h_step_29959.2 a k⟩ h_step_50137 Q₁ Q₀ hQ aux_sym_5417 h_step_38679 (J a) (fun l => J₀ (a, l)) R'
      h_step_17547 h_step_3500
  have h_step_15925 : (10 * r : ℝ≥0) ≠ 0 := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast h1r
    positivity
  have hE := of_nnreal_lem_213 h_step_15925
    (AuxNs3571.nnreal_of_zmod_lem_8 w r h1r (q' := Q₀) fun a l => (J₀ (a, l)).toAuxStruct96.toAuxStruct302)
  set ε : ℝ := sc.T ^ (-((1 / 3 : ℝ) ^ 6)) with h_step_14735
  have h_step_24773 : aux_sym_7357.aux_decl_302 sc 6 = ε := rfl
  have hu : (ϖ : ℝ)⁻¹ ≤ ε := by
    have h1 : (ϖ : ℝ)⁻¹ ≤ sc.T⁻¹ := inv_anti₀ aux_sym_4786 h_step_3930
    have h2 : sc.T⁻¹ ≤ ε := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
    linarith
  have h_step_6668 : ε * 10 ^ 6 ≤ Θ ^ (-A) := by
    have h1 : ε ≤ (Θ ^ c) ^ (-((1 / 3 : ℝ) ^ 6)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) aux_sym_7601 (by norm_num)
    have h2 : (Θ ^ c) ^ (-((1 / 3 : ℝ) ^ 6)) = Θ ^ (-((c : ℝ) * (1 / 3) ^ 6)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h_step_23845.le]; ring_nf
    have h_step_54585 : (729 * (|A| + 3) : ℝ) ≤ c :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈729 * (|A| + 3)⌉₊ ≤ c by omega))
    have h3 : Θ ^ (-((c : ℝ) * (1 / 3) ^ 6)) ≤ Θ ^ (-(A + 3)) :=
      Real.rpow_le_rpow_of_exponent_le h_step_36657 (by have := le_abs_self A; nlinarith)
    have hsplit : Θ ^ (-A) = Θ ^ (-(A + 3)) * Θ ^ ((3 : ℕ) : ℝ) := by
      rw [← Real.rpow_add h_step_23845]; congr 1; push_cast; ring
    rw [Real.rpow_natCast] at hsplit
    have h_step_7507 : (10 : ℝ) ^ 6 ≤ Θ ^ 3 := by
      calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
        _ ≤ Θ ^ 3 := pow_le_pow_left₀ (by norm_num) h_step_16016 3
    have hp : 0 ≤ Θ ^ (-(A + 3)) := (Real.rpow_pos_of_pos h_step_23845 _).le
    rw [h2] at h1
    nlinarith
  have hxA : Θ ^ (-(A + 1)) * 100 ≤ Θ ^ (-A) := by
    have hsplit : Θ ^ (-A) = Θ ^ (-(A + 1)) * Θ ^ ((1 : ℕ) : ℝ) := by
      rw [← Real.rpow_add h_step_23845]; congr 1; push_cast; ring
    rw [Real.rpow_natCast, pow_one] at hsplit
    have hp : 0 ≤ Θ ^ (-(A + 1)) := (Real.rpow_pos_of_pos h_step_23845 _).le
    nlinarith
  have hsq : Real.sqrt (∑ _a : σ₀, (Θ ^ (-(A + 1))) ^ 2) = Real.sqrt (Fintype.card σ₀) * Θ ^ (-(A + 1)) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq (Real.rpow_pos_of_pos h_step_23845 _).le]
  have hD := aux_sym_7087.aux_sym_254 (AuxNs207.aux_lem_18682 (aux_sym_86.auxDef_13167 fun _ : σ₀ × Fin (r + 1) => Q₀))
    (aux_lem_27641 (aux_sym_7087.aux_decl_151 h_step_43767) (le_of_eq hsq))
  have h_step_44924 : Real.sqrt (Fintype.card σ₀) ≤ Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) :=
    Real.sqrt_le_sqrt (by exact_mod_cast h_step_32357)
  have h_step_50117 : 1 ≤ Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) :=
    Real.one_le_sqrt.2 (by exact_mod_cast (le_trans (by omega) hrM))
  have hx0 : 0 ≤ Θ ^ (-(A + 1)) := (Real.rpow_pos_of_pos h_step_23845 _).le
  have h_step_37854 : 0 ≤ Θ ^ (-A) := (Real.rpow_pos_of_pos h_step_23845 _).le
  have hε0 : 0 ≤ ε := (Real.rpow_pos_of_pos aux_sym_4786 _).le
  have aux_sym_5336 : Real.sqrt (Fintype.card σ₀) * Θ ^ (-(A + 1)) ≤
      Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) * (Θ ^ (-A) / 100) :=
    mul_le_mul h_step_44924 (by linarith) hx0 (by positivity)
  have aux_sym_5555 : Θ ^ (-A) ≤ Θ ^ (-A) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) :=
    le_mul_of_one_le_right h_step_37854 h_step_50117
  have aux_sym_3246 := aux_lem_31878 (aux_lem_31878 (aux_lem_31878 hA hB.1) hD) hE
  intro X hX
  refine (aux_sym_3246 X hX).trans ?_
  linarith

end aux_sym_10207.AuxNs259.AuxNs2130
