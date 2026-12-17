module
public import Proofs.Measure.MeasureZmodFilter22
public import Proofs.Measure.MeasureDistNnreal2
public import Proofs.Measure.MeasureDistNnrealEq5
public import Proofs.Measure.MeasureFilterNnrealEq6
public import Proofs.Measure.MeasureFilterDistLe20
public import Proofs.Measure.MeasureFilterDist19

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs77.AuxNs3708

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.MeasureFilterNs14

private def auxDef_5580 : AuxNs269 → ℕ
  | none => 4
  | some _ => 3

private theorem nnreal_eq_lem_51 (v : AuxNs269) : aux_sym_4323 v = (auxDef_5580 v : ℝ≥0) := by
  cases v <;> simp [aux_sym_4323, auxDef_5580]

private theorem aux_le_lem_10279 (v : AuxNs269) : ((aux_sym_4323 v : ℝ≥0) : ℝ) ≤ 4 := by
  cases v <;> norm_num [aux_sym_4323]

private theorem aux_le_lem_5602 (v : AuxNs269) : auxDef_5580 v ≤ 4 := by
  cases v <;> simp [auxDef_5580]

private theorem nnreal_sum_eq_lem (ρ : AuxNs269 → ℕ) :
    sum_aux_3 (fun v => (ρ v : ℝ≥0)) = ((∑ i : Fin 3, auxDef_5580 (aux_sym_1160 i) * ρ (aux_sym_1160 i) : ℕ) : ℝ≥0) := by
  simp only [sum_aux_3, nnreal_eq_lem_51]
  push_cast
  rfl

private theorem eq_of_nnreal_lem_2 {w : aux_sym_9833.AuxNs1686} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type}
    [∀ α, Fintype (Γ α)] (c : ℝ≥0) (F : ∀ α, AuxStruct302 w (Γ α)) :
    AuxStruct302.smul c (AuxStruct302.aux_decl_151 F) = AuxStruct302.aux_decl_151 fun α => AuxStruct302.smul c (F α) := by
  apply aux_sym_10207.AuxNs77.MeasureFilterNs11.aux_eq_lem_9321
  funext X
  show c • aux_sym_4518 Finset.univ (fun α => (F α).Y fun o => X o α) =
    aux_sym_4518 Finset.univ (fun α => c • (F α).Y fun o => X o α)
  unfold aux_sym_4518
  generalize (Finset.univ : Finset σ).toList = l
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, aux_sym_10020.aux_sym_7451, ih]

private theorem le_of_exp_nnreal_lem {sc : AuxStruct286} {g : aux_sym_6503} {c : ℕ} (hR : AuxNs1240 c sc g) {ϖ : ℝ≥0} {i₀ : ℕ}
    (hϖ : (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η))) : 0 < (ϖ : ℝ) ∧ (ϖ : ℝ)⁻¹ ≤ 3 * (sc.T ^ 8)⁻¹ := by
  have h_step_37521 : g.β⁻¹ ≤ sc.τ := hR.1.2
  have hβ := g.fld_2271
  have hη := g.fld_2681
  have aux_sym_4200 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by positivity)
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  have he0 := sc.aux_sym_1729
  have h_step_47700 : 0 < (ϖ : ℝ) := by rw [hϖ]; positivity
  refine ⟨h_step_47700, ?_⟩
  have hτ : sc.τ ≤ (sc.T ^ 8)⁻¹ := by
    have h1 := sc.fld_2523
    have h2 : sc.e / sc.T ≤ 1 / sc.T / sc.T := div_le_div_of_nonneg_right sc.aux_sym_2272 aux_sym_4786.le
    have h3 : (sc.e / sc.T) ^ 4 ≤ (1 / sc.T / sc.T) ^ 4 := pow_le_pow_left₀ (by positivity) h2 4
    have h4 : (1 / sc.T / sc.T) ^ 4 = (sc.T ^ 8)⁻¹ := by field_simp
    linarith
  have h_step_248 : g.β⁻¹ ≤ (sc.T ^ 8)⁻¹ := h_step_37521.trans hτ
  have h_step_14753 : 2 / 5 * g.β ≤ (ϖ : ℝ) := by
    rw [hϖ]; nlinarith
  have h5 : (ϖ : ℝ)⁻¹ ≤ (2 / 5 * g.β)⁻¹ := inv_anti₀ (by positivity) h_step_14753
  have aux_sym_10106 : (2 / 5 * g.β)⁻¹ = 5 / 2 * g.β⁻¹ := by field_simp
  have h7 : (0 : ℝ) ≤ (sc.T ^ 8)⁻¹ := by positivity
  linarith

private theorem aux_le_lem_5896 (sc : AuxStruct286) :
    0 ≤ aux_sym_7357.aux_decl_302 sc 6 ∧ aux_sym_7357.aux_decl_302 sc 6 ≤ aux_sym_7357.aux_decl_302 sc 7 ∧ sc.T⁻¹ ≤ aux_sym_7357.aux_decl_302 sc 7 := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  refine ⟨by unfold aux_sym_7357.aux_decl_302; positivity, ?_, ?_⟩
  · unfold aux_sym_7357.aux_decl_302
    apply Real.rpow_le_rpow_of_exponent_le hT
    norm_num
  · unfold aux_sym_7357.aux_decl_302
    rw [← Real.rpow_neg_one]
    apply Real.rpow_le_rpow_of_exponent_le hT
    norm_num

private theorem aux_le_lem_8524 {T Θ M Gc S ϖ δ' o o₁ aux_sym_8197 h_step_33036 : ℝ} (hT : 100 ≤ T) (h_step_23845 : 0 ≤ Θ) (aux_sym_7601 : Θ ≤ T)
    (hM : 1 ≤ M) (h_step_6722 : Gc ≤ M) (h_step_41509 : 0 ≤ Gc) (h_step_13020 : Gc ≤ T) (hS0 : 0 ≤ S) (hS : S ≤ 12 * Θ)
    (hϖ : 0 < ϖ) (h_step_7314 : ϖ⁻¹ ≤ 3 * (T ^ 8)⁻¹) (aux_sym_5513 : 0 ≤ δ') (ho : 0 ≤ o) (ho₁ : o₁ = 8 * Θ * (T ^ 10)⁻¹)
    (h_step_24773 : 0 ≤ aux_sym_8197) (h_step_40069 : aux_sym_8197 ≤ h_step_33036) (h_step_6786 : T⁻¹ ≤ h_step_33036) :
    3 * (4 * (δ' * √M) + 20 * (o + Gc * o₁) + 100 / ϖ) +
        2 * (3 * ((2 * o₁ + 22 / ϖ) * Gc) + √(Gc * (3 * (10 * (1 + S) * o₁ + 100 * (1 + S) / ϖ) + aux_sym_8197) ^ 2)) ≤
      100 * (δ' + o + h_step_33036) * √M := by
  have aux_sym_4786 : 0 < T := by linarith
  have h_step_52567 : T * T⁻¹ = 1 := mul_inv_cancel₀ aux_sym_4786.ne'
  set v := T⁻¹ with aux_sym_6589
  have aux_sym_10642 : 0 < v := inv_pos.mpr aux_sym_4786
  have hv1 : v ≤ 1 / 100 := by
    rw [aux_sym_6589, inv_le_comm₀ aux_sym_4786 (by norm_num)]
    norm_num
    linarith
  rw [← inv_pow] at h_step_7314 ho₁
  rw [← aux_sym_6589] at h_step_7314 ho₁
  set q := ϖ⁻¹ with hq
  have aux_sym_2439 : 0 < q := inv_pos.mpr hϖ
  simp only [div_eq_mul_inv]
  rw [← hq]
  have h_step_44402 : 0 ≤ o₁ := by
    rw [ho₁]
    exact mul_nonneg (mul_nonneg (by norm_num) h_step_23845) (pow_nonneg aux_sym_10642.le _)
  have h_step_32315 : o₁ ≤ 8 * v ^ 9 := by
    rw [ho₁]
    have h1 : Θ * v ^ 10 ≤ T * v ^ 10 := mul_le_mul_of_nonneg_right aux_sym_7601 (pow_nonneg aux_sym_10642.le _)
    have h2 : T * v ^ 10 = v ^ 9 := by linear_combination v ^ 9 * h_step_52567
    have h3 : 8 * Θ * v ^ 10 = 8 * (Θ * v ^ 10) := by ring
    rw [h3]
    linarith
  have h_step_2180 : Gc * o₁ ≤ 8 * v ^ 8 := by
    have h1 : Gc * o₁ ≤ T * (8 * v ^ 9) := mul_le_mul h_step_13020 h_step_32315 h_step_44402 (by linarith)
    have h2 : T * (8 * v ^ 9) = 8 * v ^ 8 := by linear_combination 8 * v ^ 8 * h_step_52567
    linarith
  have h_step_17067 : Gc * q ≤ 3 * v ^ 7 := by
    have h1 : Gc * q ≤ T * (3 * v ^ 8) := mul_le_mul h_step_13020 h_step_7314 aux_sym_2439.le (by linarith)
    have h2 : T * (3 * v ^ 8) = 3 * v ^ 7 := by linear_combination 3 * v ^ 7 * h_step_52567
    linarith
  have h_step_32488 : 1 + S ≤ 13 * T := by linarith
  have h_step_36010 : 0 ≤ 1 + S := by linarith
  have hSo : (1 + S) * o₁ ≤ 104 * v ^ 8 := by
    have h1 : (1 + S) * o₁ ≤ (13 * T) * (8 * v ^ 9) := mul_le_mul h_step_32488 h_step_32315 h_step_44402 (by linarith)
    have h2 : (13 * T) * (8 * v ^ 9) = 104 * v ^ 8 := by linear_combination 104 * v ^ 8 * h_step_52567
    linarith
  have h_step_36126 : (1 + S) * q ≤ 39 * v ^ 7 := by
    have h1 : (1 + S) * q ≤ (13 * T) * (3 * v ^ 8) := mul_le_mul h_step_32488 h_step_7314 aux_sym_2439.le (by linarith)
    have h2 : (13 * T) * (3 * v ^ 8) = 39 * v ^ 7 := by linear_combination 39 * v ^ 7 * h_step_52567
    linarith
  have h_step_22176 : v ^ 8 ≤ v ^ 7 := pow_le_pow_of_le_one aux_sym_10642.le (by linarith) (by norm_num)
  have h_step_29926 : 0 ≤ v ^ 7 := pow_nonneg aux_sym_10642.le _
  set X := 3 * (10 * (1 + S) * o₁ + 100 * (1 + S) * q) + aux_sym_8197 with hX
  have hXe : X = 30 * ((1 + S) * o₁) + 300 * ((1 + S) * q) + aux_sym_8197 := by rw [hX]; ring
  have h_step_54353 : 0 ≤ X := by
    rw [hXe]
    have := mul_nonneg h_step_36010 h_step_44402
    have := mul_nonneg h_step_36010 aux_sym_2439.le
    linarith
  have h_step_42629 : X ≤ 15000 * v ^ 7 + h_step_33036 := by
    rw [hXe]
    linarith
  have hsG : √(Gc * X ^ 2) = √Gc * X := by
    rw [Real.sqrt_mul h_step_41509, Real.sqrt_sq h_step_54353]
  rw [hsG]
  have h_step_35520 : 1 ≤ √M := Real.one_le_sqrt.mpr hM
  have h_step_34897 : √Gc ≤ √M := Real.sqrt_le_sqrt h_step_6722
  have aux_sym_5336 : √Gc * X ≤ √M * (15000 * v ^ 7 + h_step_33036) :=
    mul_le_mul h_step_34897 h_step_42629 h_step_54353 (by linarith)
  have k1' : √Gc * X ≤ 15000 * (v ^ 7 * √M) + h_step_33036 * √M := by
    have : √M * (15000 * v ^ 7 + h_step_33036) = 15000 * (v ^ 7 * √M) + h_step_33036 * √M := by ring
    linarith
  have h_step_35262 : v ^ 6 ≤ (1 / 100) ^ 6 := pow_le_pow_left₀ aux_sym_10642.le hv1 6
  have h_step_6727 : 32000 * v ^ 7 ≤ v := by
    have e1 : 32000 * v ^ 7 = v * (32000 * v ^ 6) := by ring
    have e2 : 32000 * v ^ 6 ≤ 1 := by norm_num at h_step_35262 ⊢; linarith
    rw [e1]
    calc v * (32000 * v ^ 6) ≤ v * 1 := mul_le_mul_of_nonneg_left e2 aux_sym_10642.le
      _ = v := mul_one v
  have h_step_35554 : 0 ≤ √M := by linarith
  have aux_sym_5555 : o ≤ o * √M := le_mul_of_one_le_right ho h_step_35520
  have aux_sym_3657 : v ^ 7 ≤ v ^ 7 * √M := le_mul_of_one_le_right h_step_29926 h_step_35520
  have aux_sym_9236 : 32000 * (v ^ 7 * √M) ≤ h_step_33036 * √M := by
    have : 32000 * (v ^ 7 * √M) = (32000 * v ^ 7) * √M := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (h_step_6727.trans h_step_6786) h_step_35554
  have aux_sym_4183 : 0 ≤ δ' * √M := mul_nonneg aux_sym_5513 h_step_35554
  have aux_sym_7150 : 0 ≤ h_step_33036 * √M := mul_nonneg (le_trans aux_sym_10642.le h_step_6786) h_step_35554
  have aux_sym_9378 : 0 ≤ o * √M := mul_nonneg ho h_step_35554
  have eL : 3 * (4 * (δ' * √M) + 20 * (o + Gc * o₁) + 100 * q) +
      2 * (3 * ((2 * o₁ + 22 * q) * Gc) + √Gc * X) =
      12 * (δ' * √M) + 60 * o + 72 * (Gc * o₁) + 300 * q + 132 * (Gc * q) + 2 * (√Gc * X) := by ring
  have aux_sym_3783 : 100 * (δ' + o + h_step_33036) * √M = 100 * (δ' * √M) + 100 * (o * √M) + 100 * (h_step_33036 * √M) := by ring
  rw [eL, aux_sym_3783]
  linarith

theorem aux_le_lem_7739 : ∀ c₀ ce : ℕ, ∃ C₁ : ℕ, ∀ (C c : ℕ), 8 ≤ C → 1 ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c₀ sc g →
    aux_sym_4585 c sc g sc.T →
    (sc.T ^ ce)⁻¹ ≤ sc.e →
    (g.β * sc.T) ^ c ≤ sc.G → sc.G ^ c ≤ sc.ω.Λ → aux_sym_7357.auxDef_12108 sc →
    ∀ (ε Θ : ℝ) (m κ : ℕ), 0 < ε → ε ≤ 1 / 10 → g.η ≤ 1 / 10 → κ = ⌈ε⁻¹ ^ 2⌉₊ → 1 ≤ m → m ≤ sc.n →
      (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → ε⁻¹ ≤ Θ → Real.log sc.Y ≤ Θ → 100 ≤ Θ → (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (ϖ : ℝ≥0) (i₀ kl aux_sym_2565 : ℕ), kl ≤ i₀ → i₀ + aux_sym_2565 ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → aux_sym_2565 = ⌈Real.log 2 / g.η⌉₊ →
      kl = ⌈Real.log ε⁻¹ / g.η⌉₊ →
    ∀ (N : ℕ) [NeZero N], ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N → Real.log N ≤ Θ →
    ∀ 𝓔 : Finset (AuxStruct196 κ m → ℤ), 𝓔.Nonempty → Function.Injective (finsetDef_400 𝓔 N) →
      (∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
      AuxNs207.aux_sym_7087 (aux_sym_10576 (w := w) 𝓔 N ϖ R) (AuxNs207.nnreal_aux (5 * m : ℝ≥0) id (aux_sym_2578 𝓔 N ϖ R)) (aux_sym_7357.aux_decl_302 sc 6) →
      AuxNs207.AuxNs462 (aux_sym_2578 (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (aux_sym_7357.aux_decl_302 sc 7) →
    ∀ (G : Type) [Fintype G] [DecidableEq G] [Nonempty G] (q : auxDef_993 G κ m → ℕ) [∀ α, NeZero (q α)]
    (x : AuxNs269 → AuxStruct302 w (∀ α, ZMod (q α))) (ρ : AuxNs269 → ℕ) (δ' S Λ e : ℝ), (Fintype.card G : ℝ) ≤ sc.T →
    S ≤ sc.T ^ (1 / 1000 : ℝ) → Λ ≤ sc.T ^ (1 / 100 : ℝ) → (∀ v, (ρ v : ℝ) ≤ Θ) →
    (∀ α, (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ 4 ≤ q α) →
    (∀ v, AuxNs207.AuxNs462 (x v) S Λ e) → ∀ (Rx : ℕ) (o : ℝ), (∀ v, AuxNs207.AuxNs5581 (AuxStruct302.smul (aux_sym_4323 v) (x v)) (Rx / ϖ) o) →
    (∀ v, Le (zmodFinsetDef_19 𝓔 N) (x v)
      (AuxStruct302.aux_decl_151 fun _ : G => AuxNs207.nnreal_aux (ρ v : ℝ≥0) id (auxDef_66 (w := w) m v (finsetDef_400 𝓔 N))) (δ' * √(Fintype.card (auxDef_993 G κ m)))) →
      Le (zmodFinsetDef_19 𝓔 N) (nnrealDef_221 ϖ Rx x)
        (AuxStruct302.aux_decl_151 fun _ : G => AuxNs207.nnreal_aux ((5 * m : ℝ≥0) + sum_aux_3 fun v => (ρ v : ℝ≥0)) id (aux_sym_2578 (w := w) 𝓔 N ϖ R))
        (C₁ * (δ' + o + aux_sym_7357.aux_decl_302 sc 7) * √(Fintype.card (auxDef_993 G κ m))) := by
  intro c₀ ce
  refine ⟨100, ?_⟩
  intro C c h_step_3777 hc w sc g h_step_5876 h_step_36235 hce h_step_26254 h_step_29810 h_step_50137 ε Θ m κ hε aux_sym_3785 hη hκ hm hmn h_step_22233 h_step_14765 h_step_49939 hY hΘ h_step_36125
    aux_sym_7601 ϖ i₀ kl aux_sym_2565 aux_sym_8910 h_step_22961 hϖ h_step_31036 h_step_9585 N _ hN h_step_33088 𝓔 h_step_34279 hinj aux_sym_2965 R hR1 h_step_2433 h_step_42453 aux_sym_3024 G _ _ _ q _ x ρ
    δ' S Λ e hG hS hΛ hρ hq hx Rx o hxR hle
  set M : ℕ := Fintype.card (auxDef_993 G κ m) with h_step_20107
  obtain ⟨h_step_47700, h_step_781⟩ := le_of_exp_nnreal_lem h_step_5876 hϖ
  have ht : (0 : ℝ≥0) < ϖ := by exact_mod_cast h_step_47700
  have aux_sym_2202 : AuxNs207.auxDef_4804 (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := by
    refine ⟨by decide, fun v => by simp⟩
  have hk : 0 < 3 := by norm_num
  have h_step_56185 : (ϖ : ℝ) * Θ ^ 8 ≤ R :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) h_step_3777) h_step_47700.le).trans hR1
  obtain ⟨h_step_21675, h_step_9325, hIP⟩ := nnreal_le_of_log_finset_lem_2 (w := w) (sc := sc) hc (by omega) hε aux_sym_3785 hκ hm h_step_22233 h_step_14765 hΘ h_step_36125 aux_sym_7601 hN h_step_33088
    hinj aux_sym_2965 h_step_47700 h_step_56185
  set o₁ : ℝ := 8 * Θ * (sc.T ^ 10)⁻¹ with ho₁
  set z : Fin 3 → AuxStruct302 w (aux_sym_8954 𝓔 N) := fun i =>
    AuxNs207.nnreal_aux ((auxDef_5580 (aux_sym_1160 i) * ρ (aux_sym_1160 i) : ℕ) : ℝ≥0) id
      (AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 i)) (auxDef_66 (w := w) m (aux_sym_1160 i) (finsetDef_400 𝓔 N))) with hz
  have h_step_8374 : ∀ i : Fin 3, AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 i))
      (AuxStruct302.aux_decl_151 fun _ : G => AuxNs207.nnreal_aux (ρ (aux_sym_1160 i) : ℝ≥0) id (auxDef_66 (w := w) m (aux_sym_1160 i) (finsetDef_400 𝓔 N))) =
      AuxStruct302.aux_decl_151 fun _ : G => z i := by
    intro i
    have hc' : aux_sym_4323 (aux_sym_1160 i) * (ρ (aux_sym_1160 i) : ℝ≥0) = ((auxDef_5580 (aux_sym_1160 i) * ρ (aux_sym_1160 i) : ℕ) : ℝ≥0) := by
      rw [nnreal_eq_lem_51]; push_cast; ring
    rw [eq_of_nnreal_lem_2]
    congr 1
    funext _
    rw [aux_sym_10207.AuxNs77.MeasureFilterNs11.eq_of_nnreal_lem_512, hc']
  have h_step_708 : ∀ i : Fin 3, ((auxDef_5580 (aux_sym_1160 i) * ρ (aux_sym_1160 i) : ℕ) : ℝ) ≤ 4 * Θ := by
    intro i
    push_cast
    exact mul_le_mul (by exact_mod_cast aux_le_lem_5602 _) (hρ _) (by positivity) (by norm_num)
  have hzI : ∀ i, AuxNs207.AuxNs5581 (z i) (R / ϖ) o₁ := fun i => h_step_9325 _ _ (h_step_708 i)
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith [sc.aux_sym_5686]
  have h_step_23845 : (0 : ℝ) ≤ Θ := by linarith
  have h_step_44402 : 0 ≤ o₁ := mul_nonneg (mul_nonneg (by norm_num) h_step_23845) (inv_nonneg.mpr (pow_nonneg aux_sym_4786.le _))
  have h_step_28070 : 0 < κ := by rw [hκ]; exact Nat.ceil_pos.mpr (by positivity)
  have h_step_52482 : 0 < M := Fintype.card_pos_iff.mpr ⟨((Classical.arbitrary G, ⟨0, h_step_28070⟩), 0)⟩
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast h_step_52482
  have h_step_35520 : 0 < √(M : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have : Nonempty 𝓔 := h_step_34279.to_subtype
  obtain ⟨E, -, -, hE, -⟩ := aux_lem_31689 ((∀ α, ZMod (q α)) × (G → aux_sym_8954 𝓔 N)) ∅
  have aux_sym_6898 : 0 ≤ δ' := by
    have h := dist_nonneg.trans ((hle none).2 (fun ω => (E ω).1) (fun ω => (E ω).2) hE)
    by_contra hneg
    have := mul_neg_of_neg_of_pos (not_le.mp hneg) h_step_35520
    linarith
  have h_step_6475 : 0 ≤ o := by
    have h_step_42058 : AuxNs2909 (aux_sym_352 (fun ω => (E ω).1) (fun ω => (E ω).2)) := hE
    obtain ⟨u, -, hd⟩ := hxR none (fun ω => (E ω).1) (aux_sym_3104.mp h_step_42058).1
    exact dist_nonneg.trans hd
  have hyI : ∀ i : Fin 3, AuxNs207.AuxNs5581 (AuxStruct302.aux_decl_151 fun _ : G => z i) (((Fintype.card G * R : ℕ) : ℝ) / ϖ)
      (Fintype.card G * o₁) := by
    intro i
    refine aux_lem_6665 (card_lem_68 fun _ => hzI i) (le_of_eq ?_) le_rfl
    push_cast
    ring
  have hA : ∀ i : Fin 3, Le (zmodFinsetDef_19 𝓔 N) (AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 i)) (x (aux_sym_1160 i)))
      (AuxStruct302.aux_decl_151 fun _ : G => z i) (4 * (δ' * √(M : ℝ))) := by
    intro i
    rw [← h_step_8374 i]
    exact AuxNs207.aux_lem_29511 (AuxNs207.aux_lem_6993 (hle _) _)
      (mul_le_mul_of_nonneg_right (aux_le_lem_10279 _) (mul_nonneg aux_sym_6898 h_step_35520.le))
  have h_step_41509 : (0 : ℝ) ≤ Fintype.card G * o₁ := mul_nonneg (Nat.cast_nonneg _) h_step_44402
  have h_step_21762 := AuxNs207.of_nnreal_lem_162 aux_sym_11033 aux_sym_2202 hk ht (R := Rx) (R' := Fintype.card G * R)
    (ξ := fun i => AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 i)) (x (aux_sym_1160 i))) (y := fun i => AuxStruct302.aux_decl_151 fun _ : G => z i)
    (o := o + Fintype.card G * o₁) hA
    (fun i => aux_lem_6665 (hxR _) le_rfl (by linarith)) (fun i => aux_lem_6665 (hyI i) le_rfl (by linarith))
  have hD := AuxNs207.aux_lem_6993 h_step_21762 3
  have aux_sym_10280 := AuxNs207.card_of_nnreal_lem_3 aux_sym_11033 aux_sym_2202 hk ht (σ := G) (R := Fintype.card G * R) (R' := R) le_rfl
    (fun i (_ : G) => z i) (o := o₁) (fun i _ => hzI i)
  have h_step_10892 := AuxNs207.aux_sym_7087.smul 3 aux_sym_10280
  rw [eq_of_nnreal_lem_2] at h_step_10892
  have aux_sym_10123 := aux_sym_10207.aux_sym_86.nnreal_sum_lem_6 aux_sym_11033 aux_sym_2202 hk ht (R := R) (R₀ := R)
    (fun i => auxDef_5580 (aux_sym_1160 i) * ρ (aux_sym_1160 i))
    (fun i => AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 i)) (auxDef_66 (w := w) m (aux_sym_1160 i) (finsetDef_400 𝓔 N)))
    (o := o₁) (fun i => h_step_21675 _) (fun i => h_step_9325 _ _ (h_step_708 i)) hIP
  have aux_sym_8165 := AuxNs207.aux_sym_7087.smul 3 aux_sym_10123
  rw [aux_sym_10207.AuxNs77.MeasureFilterNs11.eq_of_nnreal_lem_512] at aux_sym_8165
  have h3 : (3 : ℝ≥0) * (((∑ v : Fin 3, auxDef_5580 (aux_sym_1160 v) * ρ (aux_sym_1160 v) : ℕ) : ℝ≥0) / ((3 : ℕ) : ℝ≥0)) =
      sum_aux_3 fun v => (ρ v : ℝ≥0) := by
    rw [nnreal_sum_eq_lem]
    push_cast
    field_simp
  rw [h3] at aux_sym_8165
  have aux_sym_3322 := AuxNs207.aux_sym_7087.nnreal_aux (sum_aux_3 fun v => (ρ v : ℝ≥0)) id h_step_42453
  rw [aux_sym_10207.AuxNs77.MeasureFilterNs11.eq_of_nnreal_lem_350] at aux_sym_3322
  have E2 := aux_sym_10207.AuxNs77.MeasureFilterNs11.aux_lem_17280 aux_sym_8165 aux_sym_3322
  have aux_sym_2639 := AuxNs207.aux_sym_7087.aux_decl_151 (σ := G) (fun _ : G => E2)
  have E := aux_sym_10207.AuxNs77.MeasureFilterNs11.aux_lem_17280 h_step_10892 aux_sym_2639
  have hF := AuxNs207.aux_lem_32163 hD E
  refine AuxNs207.aux_lem_29511 hF ?_
  obtain ⟨h_step_24773, h_step_40069, h_step_6786⟩ := aux_le_lem_5896 sc
  have h_step_29171 : Θ ≤ sc.T := (le_self_pow₀ (by linarith) (by omega)).trans aux_sym_7601
  have h_step_6722 : (Fintype.card G : ℝ) ≤ M := by
    have : Fintype.card G ≤ M := by
      rw [h_step_20107, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_assoc]
      exact Nat.le_mul_of_pos_right _ (Nat.mul_pos h_step_28070 (Nat.succ_pos m))
    exact_mod_cast this
  have hS0 : (0 : ℝ) ≤ ∑ v : Fin 3, ((auxDef_5580 (aux_sym_1160 v) * ρ (aux_sym_1160 v) : ℕ) : ℝ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hS : ∑ v : Fin 3, ((auxDef_5580 (aux_sym_1160 v) * ρ (aux_sym_1160 v) : ℕ) : ℝ) ≤ 12 * Θ := by
    rw [Fin.sum_univ_three]
    linarith [h_step_708 0, h_step_708 1, h_step_708 2]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, NNReal.coe_ofNat, Nat.cast_ofNat]
  exact aux_le_lem_8524 sc.aux_sym_5686 h_step_23845 h_step_29171 hM1 h_step_6722 (Nat.cast_nonneg _) hG hS0 hS h_step_47700 h_step_781 aux_sym_6898 h_step_6475 rfl h_step_24773 h_step_40069 h_step_6786

end AuxNs3708

end aux_sym_10207.AuxNs77
