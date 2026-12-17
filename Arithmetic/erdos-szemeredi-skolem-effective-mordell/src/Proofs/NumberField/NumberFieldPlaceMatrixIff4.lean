module
public import Proofs.NumberField.NumberFieldPlaceMatrixLe29

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380.AuxNs5888
open NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem aux_iff_lem_358 {R k : ℕ} {L : Fin R → Fin n → K} {om aux_sym_5885 : Fin (n.choose k) → K} :
    aux_sym_5885 ∈ submoduleDef_34 L om ↔
      ∀ J : Fin k → Fin R, auxDef_4515 L J ⬝ᵥ om = 0 → auxDef_4515 L J ⬝ᵥ aux_sym_5885 = 0 := Iff.rfl

theorem card_prod_le_of_place_lem {G : Type} [Fintype G] [DecidableEq G]
    (h_step_857 : InfinitePlace K → G) (T : Finset (FinitePlace K)) (aux_sym_10862 : FinitePlace K → G)
    (u₁ v₁ : InfinitePlace K → ℝ) (aux_sym_2424 v₂ : FinitePlace K → ℝ) {q : ℝ}
    (h : ∀ γ : G, (∏ w ∈ Finset.univ.filter (fun w => h_step_857 w = γ), u₁ w ^ w.mult) *
        ∏ v ∈ T.filter (fun v => aux_sym_10862 v = γ), aux_sym_2424 v ≤
      ((∏ w ∈ Finset.univ.filter (fun w => h_step_857 w = γ), v₁ w ^ w.mult) *
        ∏ v ∈ T.filter (fun v => aux_sym_10862 v = γ), v₂ v) * q)
    (hu₁ : ∀ w, 0 ≤ u₁ w) (hu₂ : ∀ v, 0 ≤ aux_sym_2424 v) :
    (∏ w, u₁ w ^ w.mult) * ∏ v ∈ T, aux_sym_2424 v ≤
      ((∏ w, v₁ w ^ w.mult) * ∏ v ∈ T, v₂ v) * q ^ Fintype.card G := by
  calc (∏ w, u₁ w ^ w.mult) * ∏ v ∈ T, aux_sym_2424 v
      = ∏ γ : G, ((∏ w ∈ Finset.univ.filter (fun w => h_step_857 w = γ), u₁ w ^ w.mult) *
          ∏ v ∈ T.filter (fun v => aux_sym_10862 v = γ), aux_sym_2424 v) := by
        rw [Finset.prod_mul_distrib, Finset.prod_fiberwise, Finset.prod_fiberwise]
    _ ≤ ∏ γ : G, (((∏ w ∈ Finset.univ.filter (fun w => h_step_857 w = γ), v₁ w ^ w.mult) *
          ∏ v ∈ T.filter (fun v => aux_sym_10862 v = γ), v₂ v) * q) :=
        Finset.prod_le_prod₀ (fun γ _ => mul_nonneg
          (Finset.prod_nonneg fun w _ => pow_nonneg (hu₁ w) _)
          (Finset.prod_nonneg fun v _ => hu₂ v)) fun γ _ => h γ
    _ = ((∏ w, v₁ w ^ w.mult) * ∏ v ∈ T, v₂ v) * q ^ Fintype.card G := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_fiberwise,
          Finset.prod_fiberwise, Finset.prod_const, Finset.card_univ]

theorem prod_le_lem_35 {k : ℕ} {lam : Fin n → ℝ} (aux_sym_6910 : ∀ j, 0 < lam j) (hmono : Monotone lam)
    (hk : k < n) (aux_sym_6640 : 1 ≤ k) {I : Fin (n.choose k)} (hI : I ≠ auxDef_10043 n k hk.le) :
    (∏ b : Fin k, lam (Fin.castLE hk.le b)) * lam ⟨k, hk⟩ ≤
      (∏ b, lam (aux_decl_1017 n k I b)) * lam ⟨k - 1, by omega⟩ := by
  set last : Fin k := ⟨k - 1, by omega⟩ with hlast
  rw [← Finset.mul_prod_erase _ (fun b => lam (Fin.castLE hk.le b)) (Finset.mem_univ last),
    ← Finset.mul_prod_erase _ (fun b => lam (aux_decl_1017 n k I b)) (Finset.mem_univ last)]
  have h1 : ∏ b ∈ Finset.univ.erase last, lam (Fin.castLE hk.le b) ≤
      ∏ b ∈ Finset.univ.erase last, lam (aux_decl_1017 n k I b) :=
    Finset.prod_le_prod₀ (fun b _ => (aux_sym_6910 _).le) fun b _ =>
      hmono (Fin.le_def.mpr (by simpa using aux_le_lem_3254 (aux_lem_14799 I) b))
  have h2 : lam ⟨k, hk⟩ ≤ lam (aux_decl_1017 n k I last) :=
    hmono (Fin.le_def.mpr (aux_le_lem_1631 hk.le aux_sym_6640 hI))
  have h3 : Fin.castLE hk.le last = ⟨k - 1, by omega⟩ := Fin.ext rfl
  rw [h3]
  calc lam ⟨k - 1, by omega⟩ * (∏ b ∈ Finset.univ.erase last, lam (Fin.castLE hk.le b)) *
        lam ⟨k, hk⟩
      = lam ⟨k - 1, by omega⟩ *
          ((∏ b ∈ Finset.univ.erase last, lam (Fin.castLE hk.le b)) * lam ⟨k, hk⟩) := by ring
    _ ≤ lam ⟨k - 1, by omega⟩ *
          ((∏ b ∈ Finset.univ.erase last, lam (aux_decl_1017 n k I b)) * lam (aux_decl_1017 n k I last)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (aux_sym_6910 _).le
          (Finset.prod_nonneg fun b _ => (aux_sym_6910 _).le)) (aux_sym_6910 _).le
    _ = _ := by ring

theorem log_le_lem_66 (n k : ℕ) : Real.log (n.choose k : ℝ) ≤ n := by
  rcases Nat.eq_zero_or_pos (n.choose k) with h | h
  · rw [h, Nat.cast_zero, Real.log_zero]
    exact Nat.cast_nonneg n
  · calc Real.log (n.choose k : ℝ) ≤ Real.log ((2 : ℝ) ^ n) :=
          Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast Nat.choose_le_two_pow n k)
      _ = n * Real.log 2 := Real.log_pow _ _
      _ ≤ n * 1 := mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (Nat.cast_nonneg n)
      _ = n := mul_one _

theorem log_le_lem_297 (m : ℕ) : Real.log (m.factorial : ℝ) ≤ m * Real.log m := by
  rw [← Real.log_pow]
  exact Real.log_le_log (by exact_mod_cast Nat.factorial_pos m)
    (by exact_mod_cast Nat.factorial_le_pow m)

theorem log_le_lem_604 (m : ℕ) : Real.log (m.factorial : ℝ) ≤ (m : ℝ) ^ 2 :=
  (log_le_lem_297 m).trans (by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg m)) (Nat.cast_nonneg m))

theorem prod_le_of_place_finset_lem_2 {k : ℕ} (T : Finset (FinitePlace K))
    (p₁ p₂ p₃ P : InfinitePlace K → ℝ) (q₁ q₂ q₃ Q : FinitePlace K → ℝ)
    (hp₁ : ∀ w, 0 ≤ p₁ w) (hp₂ : ∀ w, 0 ≤ p₂ w) (hp₃ : ∀ w, 0 ≤ p₃ w)
    (hq₁ : ∀ v, 0 ≤ q₁ v) (hq₂ : ∀ v, 0 ≤ q₂ v) (h_step_19041 : ∀ v, 0 ≤ q₃ v)
    (hP : ∀ w, p₁ w ^ k * p₂ w * p₃ w ≤ P w) (hQ : ∀ v ∈ T, q₁ v ^ k * q₂ v * q₃ v ≤ Q v) :
    ((∏ w, p₁ w ^ w.mult) * ∏ v ∈ T, q₁ v) ^ k * ((∏ w, p₂ w ^ w.mult) * ∏ v ∈ T, q₂ v) *
      ((∏ w, p₃ w ^ w.mult) * ∏ v ∈ T, q₃ v) ≤ (∏ w, P w ^ w.mult) * ∏ v ∈ T, Q v := by
  have hw : ∀ w, 0 ≤ p₁ w ^ k * p₂ w * p₃ w := fun w =>
    mul_nonneg (mul_nonneg (pow_nonneg (hp₁ w) _) (hp₂ w)) (hp₃ w)
  have aux_sym_6589 : ∀ v, 0 ≤ q₁ v ^ k * q₂ v * q₃ v := fun v =>
    mul_nonneg (mul_nonneg (pow_nonneg (hq₁ v) _) (hq₂ v)) (h_step_19041 v)
  have e : ((∏ w, p₁ w ^ w.mult) * ∏ v ∈ T, q₁ v) ^ k * ((∏ w, p₂ w ^ w.mult) * ∏ v ∈ T, q₂ v) *
      ((∏ w, p₃ w ^ w.mult) * ∏ v ∈ T, q₃ v) =
      (∏ w, (p₁ w ^ k * p₂ w * p₃ w) ^ w.mult) * ∏ v ∈ T, (q₁ v ^ k * q₂ v * q₃ v) := by
    simp only [mul_pow, Finset.prod_mul_distrib, ← Finset.prod_pow]
    have h : ∀ w : InfinitePlace K, (p₁ w ^ w.mult) ^ k = (p₁ w ^ k) ^ w.mult :=
      fun w => pow_right_comm _ _ _
    simp only [h]
    ring
  rw [e]
  exact mul_le_mul
    (Finset.prod_le_prod₀ (fun w _ => pow_nonneg (hw w) _) fun w _ =>
      pow_le_pow_left₀ (hw w) (hP w) _)
    (Finset.prod_le_prod₀ (fun v _ => aux_sym_6589 v) hQ) (Finset.prod_nonneg fun v _ => aux_sym_6589 v)
    (Finset.prod_nonneg fun w _ => pow_nonneg ((hw w).trans (hP w)) _)

theorem log_le_lem_102 {k d R₁ R₂ : ℕ} {auxDef_2074 h_step_41416 Θ Δ D aux_sym_4159 aux_sym_5701 ρ h_step_45627 M c₂ AuxStruct245 aux_sym_10411 : ℝ}
    (h_step_28110 : 0 < auxDef_2074) (h_step_25155 : 0 < aux_sym_10411) (h_step_29593 : 0 < aux_sym_4159) (h_step_14542 : 0 < aux_sym_5701) (h_step_22640 : 0 ≤ ρ)
    (h_step_6872 : 0 ≤ h_step_45627) (aux_sym_7333 : 0 < M) (hc₂ : 0 < c₂) (h_step_41877 : 0 < AuxStruct245) (h_step_23845 : 0 ≤ Θ) (hD0 : 0 ≤ D)
    (hrel : auxDef_2074 ≤ h_step_41416) (hΘ : h_step_41416 ≤ Θ * (c₂ ^ d * auxDef_2074) ^ R₁) (hΔ : 1 ≤ Δ)
    (hD : 1 ≤ D * (AuxStruct245 ^ d) ^ R₂) (h_step_7688 : D ^ k * Δ * Θ ≤ aux_sym_4159 ^ d * aux_sym_5701 ^ d * ρ ^ d * h_step_45627 ^ k)
    (hM : h_step_45627 ≤ M) (hρ : ρ * aux_sym_10411 ≤ 1) :
    Real.log auxDef_2074 + d * Real.log aux_sym_10411 ≤ d * Real.log aux_sym_4159 + d * Real.log aux_sym_5701 + k * Real.log M +
      R₁ * (d * Real.log c₂ + Real.log auxDef_2074) + k * (R₂ * (d * Real.log AuxStruct245)) := by
  have hq₁ : 0 < (c₂ ^ d * auxDef_2074) ^ R₁ := by positivity
  have hq₂ : 0 < (AuxStruct245 ^ d) ^ R₂ := by positivity
  have h1 : auxDef_2074 ≤ (D ^ k * Δ * Θ) * (c₂ ^ d * auxDef_2074) ^ R₁ * ((AuxStruct245 ^ d) ^ R₂) ^ k := by
    have aux_sym_3753 : (1 : ℝ) ≤ Δ * (D * (AuxStruct245 ^ d) ^ R₂) ^ k :=
      one_le_mul_of_one_le_of_one_le hΔ (one_le_pow₀ hD)
    calc auxDef_2074 ≤ Θ * (c₂ ^ d * auxDef_2074) ^ R₁ := hrel.trans hΘ
      _ ≤ Θ * (c₂ ^ d * auxDef_2074) ^ R₁ * (Δ * (D * (AuxStruct245 ^ d) ^ R₂) ^ k) :=
        le_mul_of_one_le_right (mul_nonneg h_step_23845 hq₁.le) aux_sym_3753
      _ = _ := by ring
  have h2 : auxDef_2074 ≤ (aux_sym_4159 ^ d * aux_sym_5701 ^ d * ρ ^ d * M ^ k) * (c₂ ^ d * auxDef_2074) ^ R₁ *
      ((AuxStruct245 ^ d) ^ R₂) ^ k := by
    refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (h_step_7688.trans ?_) hq₁.le) (by positivity))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h_step_6872 hM k) (by positivity)
  have h3 : auxDef_2074 * aux_sym_10411 ^ d ≤
      aux_sym_4159 ^ d * aux_sym_5701 ^ d * M ^ k * (c₂ ^ d * auxDef_2074) ^ R₁ * ((AuxStruct245 ^ d) ^ R₂) ^ k := by
    calc auxDef_2074 * aux_sym_10411 ^ d ≤ (aux_sym_4159 ^ d * aux_sym_5701 ^ d * ρ ^ d * M ^ k) * (c₂ ^ d * auxDef_2074) ^ R₁ *
          ((AuxStruct245 ^ d) ^ R₂) ^ k * aux_sym_10411 ^ d := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (aux_sym_4159 ^ d * aux_sym_5701 ^ d * M ^ k * (c₂ ^ d * auxDef_2074) ^ R₁ * ((AuxStruct245 ^ d) ^ R₂) ^ k) *
          (ρ * aux_sym_10411) ^ d := by ring
      _ ≤ (aux_sym_4159 ^ d * aux_sym_5701 ^ d * M ^ k * (c₂ ^ d * auxDef_2074) ^ R₁ * ((AuxStruct245 ^ d) ^ R₂) ^ k) * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (mul_nonneg h_step_22640 h_step_25155.le) hρ) (by positivity)
      _ = _ := mul_one _
  have h4 := Real.log_le_log (by positivity) h3
  rw [Real.log_mul (by positivity : auxDef_2074 ≠ 0) (by positivity : aux_sym_10411 ^ d ≠ 0),
    Real.log_mul (by positivity : aux_sym_4159 ^ d * aux_sym_5701 ^ d * M ^ k * (c₂ ^ d * auxDef_2074) ^ R₁ ≠ 0)
      (by positivity : ((AuxStruct245 ^ d) ^ R₂) ^ k ≠ 0),
    Real.log_mul (by positivity : aux_sym_4159 ^ d * aux_sym_5701 ^ d * M ^ k ≠ 0)
      (by positivity : (c₂ ^ d * auxDef_2074) ^ R₁ ≠ 0),
    Real.log_mul (by positivity : aux_sym_4159 ^ d * aux_sym_5701 ^ d ≠ 0) (by positivity : M ^ k ≠ 0),
    Real.log_mul (by positivity : aux_sym_4159 ^ d ≠ 0) (by positivity : aux_sym_5701 ^ d ≠ 0)] at h4
  simp only [Real.log_pow] at h4
  rw [Real.log_mul (by positivity : c₂ ^ d ≠ 0) (by positivity : auxDef_2074 ≠ 0), Real.log_pow] at h4
  linarith

theorem exp_log_le_lem_25 {n k R : ℕ} (hk : k ≤ n) (hR : 1 ≤ R) {h₁ : ℝ} (hh₁ : 0 ≤ h₁) :
    Real.log ((n.choose k : ℝ) ^ 2 * (k.factorial : ℝ) ^ 3 * (n.factorial : ℝ) ^ k *
        Real.exp h₁ ^ k) +
      Real.log (((n.choose k - 1).factorial : ℝ) *
        ((k.factorial : ℝ) * Real.exp h₁ ^ k) ^ (n.choose k - 1)) +
      (R : ℝ) ^ k * Real.log ((n.choose k : ℝ) * ((k.factorial : ℝ) * Real.exp h₁ ^ k)) +
      k * ((R : ℝ) ^ n * Real.log ((n.factorial : ℝ) * Real.exp h₁ ^ n)) ≤
    16 * ((R : ℝ) ^ n + 1) * 2 ^ n * ((n : ℝ) + 1) ^ 3 * (1 + h₁) := by
  have hN : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  have hkf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have aux_sym_6672 : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h_step_53245 : (0 : ℝ) < (n.choose k - 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have he : (0 : ℝ) < Real.exp h₁ := Real.exp_pos h₁
  have e1 : Real.log ((n.choose k : ℝ) ^ 2 * (k.factorial : ℝ) ^ 3 * (n.factorial : ℝ) ^ k *
      Real.exp h₁ ^ k) = 2 * Real.log (n.choose k) + 3 * Real.log k.factorial +
        k * Real.log n.factorial + k * h₁ := by
    rw [Real.log_mul (by positivity : (n.choose k : ℝ) ^ 2 * (k.factorial : ℝ) ^ 3 *
        (n.factorial : ℝ) ^ k ≠ 0) (by positivity : Real.exp h₁ ^ k ≠ 0),
      Real.log_mul (by positivity : (n.choose k : ℝ) ^ 2 * (k.factorial : ℝ) ^ 3 ≠ 0)
        (by positivity : (n.factorial : ℝ) ^ k ≠ 0),
      Real.log_mul (by positivity : (n.choose k : ℝ) ^ 2 ≠ 0)
        (by positivity : (k.factorial : ℝ) ^ 3 ≠ 0)]
    simp only [Real.log_pow, Real.log_exp, Nat.cast_ofNat]
  have e2 : Real.log (((n.choose k - 1).factorial : ℝ) *
      ((k.factorial : ℝ) * Real.exp h₁ ^ k) ^ (n.choose k - 1)) =
      Real.log (n.choose k - 1).factorial +
        ((n.choose k - 1 : ℕ) : ℝ) * (Real.log k.factorial + k * h₁) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
  have aux_sym_7858 : Real.log ((n.choose k : ℝ) * ((k.factorial : ℝ) * Real.exp h₁ ^ k)) =
      Real.log (n.choose k) + Real.log k.factorial + k * h₁ := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_exp]
    ring
  have aux_sym_755 : Real.log ((n.factorial : ℝ) * Real.exp h₁ ^ n) = Real.log n.factorial + n * h₁ := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
  rw [e1, e2, aux_sym_7858, aux_sym_755]
  have ha0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have aux_sym_799 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hr1 : (1 : ℝ) ≤ (R : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hR)
  have f1 : Real.log (n.choose k) ≤ n := log_le_lem_66 n k
  have h_step_34432 : 0 ≤ Real.log (n.choose k) := Real.log_natCast_nonneg _
  have aux_sym_2616 : Real.log n.factorial ≤ (n : ℝ) ^ 2 := log_le_lem_604 n
  have h_step_2436 : 0 ≤ Real.log n.factorial := Real.log_natCast_nonneg _
  have f2 : Real.log k.factorial ≤ (n : ℝ) ^ 2 :=
    (Real.log_le_log hkf (by exact_mod_cast Nat.factorial_le hk)).trans aux_sym_2616
  have h_step_10618 : 0 ≤ Real.log k.factorial := Real.log_natCast_nonneg _
  have aux_sym_3991 : ((n.choose k - 1 : ℕ) : ℝ) ≤ 2 ^ n := by
    exact_mod_cast (Nat.sub_le _ _).trans (Nat.choose_le_two_pow n k)
  have h_step_27957 : Real.log ((n.choose k - 1 : ℕ) : ℝ) ≤ n := by
    rcases Nat.eq_zero_or_pos (n.choose k - 1) with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact ha0
    · exact (Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast Nat.sub_le _ _)).trans f1
  have aux_sym_9157 : Real.log (n.choose k - 1).factorial ≤ 2 ^ n * n :=
    (log_le_lem_297 _).trans (mul_le_mul aux_sym_3991 h_step_27957 (Real.log_natCast_nonneg _) (by linarith))
  have aux_sym_2362 : (k : ℝ) ≤ n := by exact_mod_cast hk
  have aux_sym_6272 : (R : ℝ) ^ k ≤ (R : ℝ) ^ n := pow_le_pow_right₀ (by exact_mod_cast hR) hk
  have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have aux_sym_8407 : (k : ℝ) * Real.log n.factorial ≤ n * (n : ℝ) ^ 2 := mul_le_mul aux_sym_2362 aux_sym_2616 h_step_2436 ha0
  have aux_sym_6691 : (k : ℝ) * h₁ ≤ n * h₁ := mul_le_mul_of_nonneg_right aux_sym_2362 hh₁
  have aux_sym_5404 : ((n.choose k - 1 : ℕ) : ℝ) * (Real.log k.factorial + k * h₁) ≤
      2 ^ n * ((n : ℝ) ^ 2 + n * h₁) :=
    mul_le_mul aux_sym_3991 (add_le_add f2 aux_sym_6691) (add_nonneg h_step_10618 (mul_nonneg aux_sym_6142 hh₁)) (by linarith)
  have aux_sym_9087 : (R : ℝ) ^ k * (Real.log (n.choose k) + Real.log k.factorial + k * h₁) ≤
      (R : ℝ) ^ n * (n + (n : ℝ) ^ 2 + n * h₁) :=
    mul_le_mul aux_sym_6272 (add_le_add (add_le_add f1 f2) aux_sym_6691)
      (add_nonneg (add_nonneg h_step_34432 h_step_10618) (mul_nonneg aux_sym_6142 hh₁)) (by linarith)
  have aux_sym_7089 : (k : ℝ) * ((R : ℝ) ^ n * (Real.log n.factorial + n * h₁)) ≤
      n * ((R : ℝ) ^ n * ((n : ℝ) ^ 2 + n * h₁)) :=
    mul_le_mul aux_sym_2362 (mul_le_mul_of_nonneg_left (add_le_add aux_sym_2616 le_rfl) (by linarith))
      (mul_nonneg (by linarith) (add_nonneg h_step_2436 (mul_nonneg ha0 hh₁))) ha0
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ((R : ℝ) ^ n + 1) * 2 ^ n * ((n : ℝ) + 1) ^ 3 := ⟨_, rfl⟩
  have key : ∀ x y z : ℝ, 0 ≤ x → x ≤ (R : ℝ) ^ n + 1 → 0 ≤ y → y ≤ 2 ^ n → 0 ≤ z →
      z ≤ ((n : ℝ) + 1) ^ 3 → x * y * z ≤ P := fun x y z hx hxr hy aux_sym_5826 hz hza => by
    rw [hP]
    exact mul_le_mul (mul_le_mul hxr aux_sym_5826 hy (by linarith)) hza hz (by positivity)
  have aux_sym_7014 : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 3 := by nlinarith
  have aux_sym_619 : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 3 := by nlinarith
  have aux_sym_2634 : (n : ℝ) ^ 3 ≤ ((n : ℝ) + 1) ^ 3 := pow_le_pow_left₀ ha0 (by linarith) 3
  have m1 := key 1 1 n zero_le_one (by linarith) zero_le_one aux_sym_799 ha0 aux_sym_7014
  have aux_sym_1112 := key 1 1 ((n : ℝ) ^ 2) zero_le_one (by linarith) zero_le_one aux_sym_799 (by positivity) aux_sym_619
  have aux_sym_9946 := key 1 1 ((n : ℝ) ^ 3) zero_le_one (by linarith) zero_le_one aux_sym_799 (by positivity) aux_sym_2634
  have aux_sym_3185 := key 1 (2 ^ n) n zero_le_one (by linarith) (by linarith) le_rfl ha0 aux_sym_7014
  have aux_sym_8362 := key 1 (2 ^ n) ((n : ℝ) ^ 2) zero_le_one (by linarith) (by linarith) le_rfl
    (by positivity) aux_sym_619
  have aux_sym_4723 := key ((R : ℝ) ^ n) 1 n (by linarith) (by linarith) zero_le_one aux_sym_799 ha0 aux_sym_7014
  have aux_sym_6905 := key ((R : ℝ) ^ n) 1 ((n : ℝ) ^ 2) (by linarith) (by linarith) zero_le_one aux_sym_799
    (by positivity) aux_sym_619
  have aux_sym_9427 := key ((R : ℝ) ^ n) 1 ((n : ℝ) ^ 3) (by linarith) (by linarith) zero_le_one aux_sym_799
    (by positivity) aux_sym_2634
  have hm1 := mul_le_mul_of_nonneg_right m1 hh₁
  have h_step_12318 := mul_le_mul_of_nonneg_right aux_sym_3185 hh₁
  have h_step_46769 := mul_le_mul_of_nonneg_right aux_sym_4723 hh₁
  have h_step_18030 := mul_le_mul_of_nonneg_right aux_sym_6905 hh₁
  have hgoal : 16 * ((R : ℝ) ^ n + 1) * 2 ^ n * ((n : ℝ) + 1) ^ 3 * (1 + h₁) =
      16 * P * (1 + h₁) := by
    rw [hP]
    ring
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  have h_step_35345 : 0 ≤ P * h₁ := mul_nonneg hP0 hh₁
  rw [hgoal]
  linarith [hP0, h_step_35345, hm1, h_step_12318, h_step_46769, h_step_18030, m1, aux_sym_1112, aux_sym_9946, aux_sym_3185, aux_sym_8362, aux_sym_4723, aux_sym_6905, aux_sym_9427, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089, aux_sym_9157]

end aux_sym_5167.AuxNs191.AuxNs380.AuxNs5888
