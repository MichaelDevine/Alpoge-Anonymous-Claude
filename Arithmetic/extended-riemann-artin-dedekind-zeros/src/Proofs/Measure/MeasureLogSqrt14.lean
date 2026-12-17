module

public import Proofs.General.Nnreal36
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Measure.MeasureZmodLog9
public import Proofs.Measure.MeasureLogNnrealLe4
public import Proofs.Measure.MeasurableMeasureIntegrable100
public import Proofs.Measure.MeasureZmodDist31
public import Proofs.Measure.MeasureDistExpLe3
public import Proofs.Measure.MeasureExpLogEq4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs386

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838

private theorem of_nnreal_lem_109 {σ : Type} {P : σ → aux_sym_2427} {m : ℕ} {k₀ k₁ : ℤ} (θ : ℝ≥0)
    (hP : ∀ α, (P α).AuxNs149 m k₀ k₁) (α : σ) : (nnrealDef_87 θ P α).AuxNs149 m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP α
  refine ⟨fun k a b hab => ?_, fun i k => ?_, fun i k hi => ?_, fun i k aux_sym_8036 => ?_⟩
  · show min (P α b k) θ ≤ min (P α a k) θ
    exact min_le_min_right θ (h1 k hab)
  · show min (P α i k) θ ≤ 1
    exact (min_le_left _ _).trans (h2 i k)
  · show min (P α i k) θ = 0
    rw [h3 i k hi]
    exact min_eq_left bot_le
  · refine h4 i k fun h0 => aux_sym_8036 ?_
    show min (P α i k) θ = 0
    rw [h0]
    exact min_eq_left bot_le

private theorem aux_eq_lem_2261 {σ : Type} (P : σ → aux_sym_2427) :
    nnrealDef_179 2 (Sum.elim (nnrealDef_87 (1 / 2) P) (nnrealDef_34 (1 / 2) P)) = auxDef_5890 P := by
  funext x
  cases x <;> rfl

private theorem log_eq_lem_34 (k : ℕ) : Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := by
  push_cast
  rw [Real.log_pow]

private theorem log_le_lem_415 {k l : ℕ} (aux_sym_8910 : k ≤ l) :
    Real.log ((2 ^ k : ℕ) : ℝ) ≤ Real.log ((2 ^ l : ℕ) : ℝ) := by
  rw [log_eq_lem_34, log_eq_lem_34]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast aux_sym_8910) (Real.log_nonneg (by norm_num))

private theorem aux_le_lem_2364 {T : ℝ} {a b j : ℕ} (hT : 1 ≤ T) (h_step_1243 : T ^ 10 ≤ (2 : ℝ) ^ j)
    (hab : a + j ≤ b) : ((2 ^ a : ℕ) : ℝ) * T ^ 4 ≤ ((2 ^ b : ℕ) : ℝ) := by
  push_cast
  have h4 : T ^ 4 ≤ T ^ 10 := pow_le_pow_right₀ hT (by norm_num)
  calc (2 : ℝ) ^ a * T ^ 4 ≤ 2 ^ a * 2 ^ j := mul_le_mul_of_nonneg_left (h4.trans h_step_1243) (by positivity)
    _ = 2 ^ (a + j) := (pow_add 2 a j).symm
    _ ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hab

theorem log_sqrt_le_lem_81 : ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → aux_sym_2427} {D R o ε S S₁ h_step_27043 : ℝ} (e j : ℕ),
    aux_sym_7357.auxDef_12108 sc → sc.e ≤ (sc.T ^ c)⁻¹ → AuxNs2680 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).AuxNs149 m k₀ k₁) → zc ≤ Real.log ((2 ^ (e - 2 * j) : ℕ) : ℝ) → e * Real.log 2 ≤ z → 1 ≤ z →
    2 * (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → AuxNs207.AuxStruct74 S S₁ h_step_27043 →
    2 * (Fintype.card σ : ℝ) * z ≤ S₁ → 10 ^ 5 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ S₁ →
    10 ^ 12 * (S₁ ^ 6 * Real.log S) ≤ S → R ≤ S₁ / 8 → D ≤ S / 10 ^ 11 →
    e * Real.log 2 + 60 * Real.log sc.T ≤ U →
    lo + (c + 30) * Real.log sc.T ≤ U - 30 * Real.log sc.T → zc ≤ lo → 1 ≤ Fintype.card σ → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) → sc.T ^ 10 ≤ (2 : ℝ) ^ j → (2 : ℝ) ^ j ≤ 2 * sc.T ^ 10 →
    2 * j ≤ e →
    ∀ s : AuxStruct23 w sc h η P (fun _ => 2 ^ e) D R o ε,
      ∃ s' : AuxStruct23 w sc h η (auxDef_5890 P) (fun _ => 2 ^ (e - 2 * j)) (2 * D + 50 * S₁ ^ 6 * Real.log S)
          (2 * R + 5000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + h_step_27043) (2 * o + 70 * h_step_27043)
          (2 * ε + 4 * o₁ sc),
        s'.y = aux_decl_105 1 (fun _ => 2 ^ (e - 2 * j))
          ((aux_sym_7357.auxDef_6047 (1 / 2) (fun _ : σ => 2 ^ (e - j)) s.y).smul 2) ∧
        ∀ δ : ℝ, aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η P) s.y lo U δ →
          aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η (auxDef_5890 P)) s'.y lo (U - 30 * Real.log sc.T) (2 * δ + 4 * o₁ sc) := by
  obtain ⟨c₁, hsplit⟩ := aux_sym_10207.aux_sym_5838.log_sqrt_le_lem_32
  obtain ⟨c₂, aux_sym_3318⟩ := log_nnreal_le_lem_43
  obtain ⟨c₃, hres⟩ := aux_sym_10207.aux_sym_5838.log_sqrt_le_lem_53
  refine ⟨max c₁ (max c₂ c₃), ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P D R o ε S S₁ h_step_27043 e j hT hce hSup hP aux_sym_1439 h_step_7548 aux_sym_10234 hcard h_step_10213
    h_step_31628 h_step_54948 hS hR hD hU hlo h_step_15469 h_step_34771 hUT h_step_1243 h_step_23378 h_step_43179 s
  rw [← aux_eq_lem_2261 P]
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have aux_sym_10464 : (2 : ℝ) ≤ sc.T := le_trans ((by norm_num : (2 : ℝ) ≤ 10).trans (le_self_pow₀ (by norm_num) (by norm_num))) hT.1
  have hL : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have h_step_27828 : ∀ c, c ≤ max c₁ (max c₂ c₃) → sc.e ≤ (sc.T ^ c)⁻¹ := fun c hc =>
    hce.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 hc))
  have h_step_4953 := h_step_10213.fld_1307
  have h_step_14824 := h_step_10213.fld_2679
  have hδ1 := h_step_10213.fld_1423
  have hδ2 := h_step_10213.fld_2776
  have aux_sym_6035 : 0 ≤ h_step_27043 := le_trans (by positivity) hδ1
  have h_step_39578 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have h_step_39859 : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith)
  have hy0 : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) h_step_39578
  have hx0 : 0 ≤ Real.sqrt (Fintype.card σ * z) * Real.log S₁ :=
    mul_nonneg (Real.sqrt_nonneg _) h_step_39859
  have hcz : 0 ≤ (Fintype.card σ : ℝ) * z := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have h_step_7409 : (Fintype.card (σ ⊕ σ) : ℝ) = 2 * Fintype.card σ := by
    rw [Fintype.card_sum]
    push_cast
    ring
  have hσ2 : 1 ≤ Fintype.card (σ ⊕ σ) := by
    rw [Fintype.card_sum]; omega
  have hloc : ∀ c' : ℕ, c' ≤ max c₁ (max c₂ c₃) →
      lo + (c' + 30) * Real.log sc.T ≤ U - 30 * Real.log sc.T := fun c' hc' => by
    have hm := mul_le_mul_of_nonneg_right
      (show (c' : ℝ) ≤ ((max c₁ (max c₂ c₃) : ℕ) : ℝ) by exact_mod_cast hc') hL
    linarith
  have h_step_49918 : Real.sqrt (Fintype.card (σ ⊕ σ) * z) = Real.sqrt 2 * Real.sqrt (Fintype.card σ * z) := by
    rw [h_step_7409, mul_assoc, Real.sqrt_mul (by norm_num)]
  have aux_sym_4074 : Real.sqrt 2 ≤ 3 / 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hx2 : Real.sqrt 2 * (Real.sqrt (Fintype.card σ * z) * Real.log S₁) ≤
      3 / 2 * (Real.sqrt (Fintype.card σ * z) * Real.log S₁) := mul_le_mul_of_nonneg_right aux_sym_4074 hx0
  have h_step_24156 : ∀ {k : ℕ}, k ≤ e → Real.log ((2 ^ k : ℕ) : ℝ) ≤ e * Real.log 2 := fun hk =>
    (log_le_lem_415 hk).trans (le_of_eq (log_eq_lem_34 e))
  have h_step_18907 : zc ≤ Real.log ((2 ^ (e - j) : ℕ) : ℝ) := aux_sym_1439.trans (log_le_lem_415 (by omega))
  have h_step_55400 : zc ≤ Real.log ((2 ^ e : ℕ) : ℝ) := aux_sym_1439.trans (log_le_lem_415 (by omega))
  have h_step_49785 : ∀ α : σ ⊕ σ,
      zc ≤ Real.log ((Sum.elim (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ (e - j)) α : ℕ) : ℝ) := by
    rintro (a | a)
    exacts [h_step_55400, h_step_18907]
  have h_step_34078 : ∀ α : σ ⊕ σ,
      Real.log ((Sum.elim (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ (e - j)) α : ℕ) : ℝ) ≤ e * Real.log 2 := by
    rintro (a | a)
    exacts [h_step_24156 le_rfl, h_step_24156 (by omega)]
  have hP' : ∀ α, (Sum.elim (nnrealDef_87 (1 / 2) P) (nnrealDef_34 (1 / 2) P) α).AuxNs149 m k₀ k₁ := by
    rintro (a | a)
    exacts [of_nnreal_lem_109 _ hP a, of_nnreal_lem_263 _ hP a]
  have hκ : ∀ α i k, (2 : ℝ≥0) * Sum.elim (nnrealDef_87 (1 / 2) P) (nnrealDef_34 (1 / 2) P) α i k ≤ 1 := by
    rintro (a | a) i k
    · show 2 * min (P a i k) (1 / 2) ≤ 1
      calc (2 : ℝ≥0) * min (P a i k) (1 / 2) ≤ 2 * (1 / 2) := by gcongr; exact min_le_right _ _
        _ = 1 := by norm_num
    · show 2 * (P a i k - 1 / 2) ≤ 1
      have h1 : P a i k - 1 / 2 ≤ 1 / 2 := by
        rw [tsub_le_iff_right, add_halves]
        exact (hP a).2.1 i k
      calc (2 : ℝ≥0) * (P a i k - 1 / 2) ≤ 2 * (1 / 2) := by gcongr
        _ = 1 := by norm_num
  have hθ : (sc.T)⁻¹ ≤ ((1 / 2 : ℝ≥0) : ℝ) := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    norm_num
    linarith
  obtain ⟨s₁, hy₁, hab₁⟩ := hsplit (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := k₀) (k₁ := k₁)
    (lo := lo) (U := U) (zc := zc) (z := z) (P := P) (q := fun _ => 2 ^ e) (1 / 2)
    (fun _ => 2 ^ (e - j)) hT (h_step_27828 c₁ (le_max_left _ _)) hSup hP (fun _ => h_step_55400)
    (fun _ => (h_step_24156 le_rfl).trans h_step_7548) aux_sym_10234 (by linarith) h_step_10213 (by linarith) (by linarith)
    (by linarith) (fun _ => by linarith [h_step_24156 (le_refl e)]) (by linarith [hloc c₁ (le_max_left _ _)]) h_step_15469 hUT hθ
    (by norm_num) (fun _ => aux_le_lem_2364 aux_sym_9572 h_step_1243 (by omega)) (fun _ => h_step_18907) h_step_34771 (by linarith) s
  obtain ⟨s₂, hy₂, hab₂⟩ := aux_sym_3318 (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := k₀) (k₁ := k₁)
    (lo := lo) (U := U - 10 * Real.log sc.T) (zc := zc) (z := z) (σ := σ ⊕ σ)
    (P := Sum.elim (nnrealDef_87 (1 / 2) P) (nnrealDef_34 (1 / 2) P))
    (q := Sum.elim (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ (e - j))) (2 : ℝ≥0) hT
    (h_step_27828 c₂ (le_trans (le_max_left _ _) (le_max_right _ _))) (AuxNs2680.mono (by linarith) hSup) hP' h_step_49785
    (fun α => (h_step_34078 α).trans h_step_7548) aux_sym_10234 (by rw [h_step_7409]; linarith) h_step_10213 (by push_cast; linarith)
    (by rw [h_step_7409]; linarith) (by push_cast; linarith) (fun α => by linarith [h_step_34078 α])
    (by linarith [hloc c₂ (le_trans (le_max_left _ _) (le_max_right _ _))]) h_step_15469 hσ2
    (by linarith) (by norm_num) (by norm_num) hκ s₁
  obtain ⟨s₃, h_step_41241, h_step_34793⟩ := hres (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := k₀) (k₁ := k₁)
    (lo := lo) (U := U - 10 * Real.log sc.T - 10 * Real.log sc.T) (zc := zc) (z := z) (σ := σ ⊕ σ)
    (P := nnrealDef_179 2 (Sum.elim (nnrealDef_87 (1 / 2) P) (nnrealDef_34 (1 / 2) P)))
    (q := Sum.elim (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ (e - j))) (fun _ => 2 ^ (e - 2 * j)) hT
    (h_step_27828 c₃ (le_trans (le_max_right _ _) (le_max_right _ _))) (AuxNs2680.mono (by linarith) hSup)
    (fun α => by rw [aux_eq_lem_2261 P]; exact aux_lem_3971 hP α) h_step_49785 (fun α => (h_step_34078 α).trans h_step_7548) aux_sym_10234
    (by rw [h_step_7409]; linarith) h_step_10213 (by push_cast; linarith) (by rw [h_step_7409]; linarith)
    (by push_cast; linarith) (fun α => by linarith [h_step_34078 α])
    (by linarith [hloc c₃ (le_trans (le_max_right _ _) (le_max_right _ _))]) h_step_15469 (by linarith)
    (by
      rintro (a | a)
      exacts [aux_le_lem_2364 aux_sym_9572 h_step_1243 (by omega), aux_le_lem_2364 aux_sym_9572 h_step_1243 (by omega)])
    (fun _ => aux_sym_1439) hσ2 s₂
  obtain ⟨s₄, h_step_54157⟩ := AuxStruct23.mono (D' := 2 * D + 50 * S₁ ^ 6 * Real.log S)
    (R' := 2 * R + 5000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + h_step_27043) (o' := 2 * o + 70 * h_step_27043)
    (ε' := 2 * ε + 4 * o₁ sc) (by push_cast; linarith) (by rw [h_step_49918]; push_cast; linarith)
    (by push_cast; linarith) (by push_cast; linarith) s₃
  refine ⟨s₄, ?_, fun δ hδ => ?_⟩
  · rw [h_step_54157, h_step_41241, hy₂, hy₁]
  · rw [h_step_54157]
    exact of_nnreal_lem_6 (by linarith) (by push_cast; linarith) (h_step_34793 _ (hab₂ _ (hab₁ δ hδ)))

end aux_sym_10207.AuxNs200.AuxNs386
