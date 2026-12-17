module

public import Proofs.General.LogNnrealLe3
public import Proofs.General.ExpLogSqrt9
public import Proofs.Metric.DistLogSqrtLe4
public import Proofs.Measure.MeasureZmodLog25
public import Proofs.Metric.DistNnrealLe8
public import Proofs.Measure.MeasureExpLogEq4
public import Proofs.Measure.MeasureZmodDistLe13

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1625

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838

theorem sqrt_le_lem_40 {G M n δ δ₁ ce η e₀ L aux_sym_2733 : ℝ} (h_step_41509 : 0 ≤ G) (h_step_6722 : G ≤ M * n) (hM : 1 ≤ M) (hn : 1 ≤ n)
    (h_step_16038 : aux_sym_2733 = Real.sqrt n) (hδ : 0 ≤ δ) (h_step_10635 : 0 ≤ δ₁) (hδ₁ : δ₁ ≤ 1) (h_step_15648 : 0 ≤ ce) (hce : ce ≤ η)
    (hη : η ≤ 1) (he0 : 0 ≤ e₀) (hL : 0 ≤ L) (hb : e₀ + L ≤ η) :
    ((Real.sqrt G + ((δ₁ + ce) * Real.sqrt M + e₀ + L)) ^ 2 - G + 20 * (δ + ce) * M * aux_sym_2733) / M ≤
      30 * n * (δ + δ₁ + η) := by
  subst h_step_16038
  have hr : 1 ≤ Real.sqrt M := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hM
  have hp : 1 ≤ Real.sqrt n := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn
  have hM' : M = Real.sqrt M ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hn' : n = Real.sqrt n ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hG' : G = Real.sqrt G ^ 2 := (Real.sq_sqrt h_step_41509).symm
  have hg0 : 0 ≤ Real.sqrt G := Real.sqrt_nonneg _
  have hg : Real.sqrt G ≤ Real.sqrt M * Real.sqrt n := by
    rw [← Real.sqrt_mul (by linarith)]; exact Real.sqrt_le_sqrt h_step_6722
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < M)]
  generalize Real.sqrt G = g at hg0 hg hG' ⊢
  generalize Real.sqrt M = r at hr hM' hg ⊢
  generalize Real.sqrt n = p at hp hn' hg ⊢
  subst hM' hn' hG'
  have hu0 : 0 ≤ δ₁ + ce := by linarith
  have hu2 : δ₁ + ce ≤ 2 := by linarith
  have aux_sym_989 : 0 ≤ e₀ + L := by linarith
  have h_step_8187 : 1 ≤ r ^ 2 * p ^ 2 := by nlinarith [mul_le_mul hr hp zero_le_one (by linarith : (0 : ℝ) ≤ r)]
  have hpp : p ≤ p ^ 2 := by nlinarith
  have h_step_12771 : r ≤ r ^ 2 := by nlinarith
  have aux_sym_4352 : r ^ 2 ≤ r ^ 2 * p ^ 2 := by nlinarith
  have hrp : r * p ≤ r ^ 2 * p ^ 2 := by nlinarith [mul_le_mul h_step_12771 hpp (by linarith) (by nlinarith)]
  have h_step_38836 : r ^ 2 * p ≤ r ^ 2 * p ^ 2 := mul_le_mul_of_nonneg_left hpp (by positivity)
  have h1 : g * ((δ₁ + ce) * r + e₀ + L) ≤ r * p * ((δ₁ + ce) * r + e₀ + L) :=
    mul_le_mul_of_nonneg_right hg (by positivity)
  have h2 : ((δ₁ + ce) * r + e₀ + L) ^ 2 ≤ 2 * ((δ₁ + ce) * r) ^ 2 + 2 * (e₀ + L) ^ 2 := by
    nlinarith [sq_nonneg ((δ₁ + ce) * r - (e₀ + L))]
  have h4 : ((δ₁ + ce) * r) ^ 2 ≤ 2 * (δ₁ + ce) * r ^ 2 := by
    have := mul_le_mul_of_nonneg_left hu2 (by positivity : (0 : ℝ) ≤ (δ₁ + ce) * r ^ 2)
    nlinarith
  have h5 : (e₀ + L) ^ 2 ≤ e₀ + L := by nlinarith
  have aux_sym_5336 : (δ₁ + ce) * (r ^ 2 * p) ≤ (δ₁ + ce) * (r ^ 2 * p ^ 2) := mul_le_mul_of_nonneg_left h_step_38836 hu0
  have aux_sym_5555 : (e₀ + L) * (r * p) ≤ (e₀ + L) * (r ^ 2 * p ^ 2) := mul_le_mul_of_nonneg_left hrp aux_sym_989
  have aux_sym_3657 : (δ₁ + ce) * r ^ 2 ≤ (δ₁ + ce) * (r ^ 2 * p ^ 2) := mul_le_mul_of_nonneg_left aux_sym_4352 hu0
  have aux_sym_9236 : (e₀ + L) * 1 ≤ (e₀ + L) * (r ^ 2 * p ^ 2) := mul_le_mul_of_nonneg_left h_step_8187 aux_sym_989
  have aux_sym_4183 : (δ + ce) * (r ^ 2 * p) ≤ (δ + ce) * (r ^ 2 * p ^ 2) := mul_le_mul_of_nonneg_left h_step_38836 (by linarith)
  have aux_sym_7150 : (r ^ 2 * p ^ 2) * (6 * (δ₁ + ce) + 4 * (e₀ + L) + 20 * δ + 20 * ce) ≤
      (r ^ 2 * p ^ 2) * (30 * (δ + δ₁ + η)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith [h1, h2, h4, h5, aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236, aux_sym_4183, aux_sym_7150]

set_option maxHeartbeats 800000 in
theorem log_sqrt_le_lem_27 (hH : expNnrealDef_4) : ∃ h_step_15061 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ c : ℕ, ∀ {B x h_step_41925 Θ : ℝ} {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → aux_sym_2427} {m e e₃ e'' : ℕ} {U R D o δ δ₁ Λ e₀ : ℝ} (v : AuxStruct302 w (Box fun _ : σ => 2 ^ e)),
    1 ≤ x → AuxNs3481 ce c C₀ B x h_step_41925 Θ sc h η (Fintype.card σ) →
    sc.T ^ (1 / 1000 : ℝ) / 32 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 → 0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ →
    0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → m ≤ sc.n → (e : ℝ) * Real.log 2 ≤ h_step_41925 →
    0 ≤ δ → δ ≤ 1 → 0 ≤ δ₁ → δ₁ ≤ 1 → (∀ α, (P α).AuxNs149 m 0 (AuxNs5455.logDef_54 η)) →
    AuxNs243 v R D o → aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η P) v (3 * sc.n * Real.log sc.Y) U δ →
    (∀ ζ : ∀ α, ZmodDistLogStruct2 w sc (2 ^ e₃) (aux_sym_9581 h η P α), (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α)) →
      Le zmodDef_292 v (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302) (δ₁ * Real.sqrt (Fintype.card σ))) →
    0 ≤ Λ → Λ ≤ Θ → 0 ≤ e₀ → e₀ ≤ sc.T ^ (-(1 / 2 : ℝ)) → AuxNs462 v (sc.T ^ (1 / 1000 : ℝ)) Λ e₀ →
    e₃ + sc.n ≤ e → e'' + sc.n ≤ e₃ → 5 * sc.n ≤ e'' →
    Nonempty (AuxStruct23 w sc h η P (fun _ : σ => 2 ^ e'') (D + h) (Θ ^ 3) (o + sc.T ^ (-(9 / 10 : ℝ)))
      (Real.sqrt (30 * sc.n * (δ + δ₁ + η)))) := by
  obtain ⟨h_step_47002, C₁, hsup⟩ := log_le_lem_850 hH
  obtain ⟨h_step_53793, C₂, -, -, h_step_8739⟩ := card_le_lem_295 hH
  obtain ⟨aux_sym_9789, aux_sym_9899⟩ := AuxNs200.zmod_log_le_lem_18
  obtain ⟨h_step_40920, h_step_46701⟩ := aux_le_lem_7664 (max aux_sym_9789 8)
  refine ⟨max h_step_47002 (max h_step_53793 h_step_40920), max (max aux_sym_9789 8) (max C₁ C₂), 1, le_rfl, fun ce hce => ?_⟩
  obtain ⟨c₁, hs1⟩ := hsup ce (le_trans (le_max_left _ _) hce)
  obtain ⟨c₂, aux_sym_4074⟩ := h_step_8739 ce (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce)
  obtain ⟨c₃, h_step_49251⟩ := h_step_46701 ce (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce)
  refine ⟨max (max c₁ c₂) (max c₃ 10), ?_⟩
  intro B x h_step_41925 Θ w sc h η σ _ _ _ P m e e₃ e'' U R D o δ δ₁ Λ e₀ v hx hS aux_sym_8118 aux_sym_3777 h_step_12408 h_step_11209 hD0 h_step_39816 h_step_6475 h_step_52891
    hmn h_step_38040 aux_sym_6035 hδ1 h_step_10635 h_step_21177 hP aux_sym_8683 h_step_40959 aux_sym_10764 h_step_24673 h_step_9269 h_step_47883 h_step_22552 aux_sym_3024 h_step_9279 he'' h_step_37054
  have hS1 : AuxNs3481 ce c₁ C₁ B x h_step_41925 Θ sc h η (Fintype.card σ) := hS.mono hx (by simp) (by simp) le_rfl
  have hS2 : AuxNs3481 ce c₂ C₂ B x h_step_41925 Θ sc h η (Fintype.card σ) := hS.mono hx (by simp) (by simp) le_rfl
  have aux_sym_6639 : AuxNs3481 ce c₃ (max aux_sym_9789 8) B x h_step_41925 Θ sc h η (Fintype.card σ) := hS.mono hx (by simp) (le_max_left _ _) le_rfl
  obtain ⟨h_step_50137, h_step_3586, h_step_23329, h_step_19834, h_step_40926, -, h_step_4520, h_step_1806, aux_sym_7601, h_step_6216⟩ := h_step_49251 hx aux_sym_6639
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_16016 : (100 : ℝ) ≤ Θ := hS.step.ge
  have h_step_23845 : 0 < Θ := by linarith
  have h_step_5602 : h_step_41925 ≤ Θ := hS.fld_583
  have h_step_25833 : 0 < η := hS.fld_2681
  have h_step_21851 : η ≤ 1 / 10000 := hS.step.aux_sym_6187
  have h_step_16228 : Θ⁻¹ ≤ η := (inv_le_comm₀ h_step_25833 h_step_23845).mp hS.step.eta
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.aux_sym_1418
  have hσ1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have h_step_40464 : (Fintype.card σ : ℝ) ≤ Θ := hS.step.names
  have h_step_17450 : Real.log (h * sc.T) ≤ Θ := hS.step.hT
  have h_step_8625 : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log aux_sym_4786 h_step_23329
  have h_step_31917 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have h_step_25428 : (10 : ℝ) ≤ ((max (max c₁ c₂) (max c₃ 10) : ℕ) : ℝ) := by
    exact_mod_cast (by simp : 10 ≤ max (max c₁ c₂) (max c₃ 10))
  have h_step_40879 : 10 * Real.log sc.T ≤ sc.n := by
    linarith [hS.log_fld_44, mul_le_mul_of_nonneg_right h_step_25428 h_step_31917,
      mul_le_mul_of_nonneg_left h_step_8625 (by positivity : (0 : ℝ) ≤ ((max (max c₁ c₂) (max c₃ 10) : ℕ) : ℝ))]
  have h_step_8188 : 1 ≤ Real.log sc.Y := by
    have hY : Real.exp 1 ≤ sc.Y := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log sc.Y := Real.log_le_log (Real.exp_pos 1) hY
  have h_step_4250 : (sc.n : ℝ) ≤ Θ := by
    linarith [hS.step.aux_sym_4386, mul_le_mul_of_nonneg_left h_step_8188 (by positivity : (0 : ℝ) ≤ sc.n)]
  have h_step_48325 : Real.log sc.T ≤ Θ := by linarith
  set t : ℝ := sc.T ^ (1 / 10 ^ 5 : ℝ) with ht
  have aux_sym_9449 : 0 < t := Real.rpow_pos_of_pos aux_sym_4786 _
  have hrp : ∀ k : ℕ, sc.T ^ ((k : ℝ) / 10 ^ 5) = t ^ k := by
    intro k; rw [ht, ← Real.rpow_natCast (sc.T ^ (1 / 10 ^ 5 : ℝ)) k, ← Real.rpow_mul aux_sym_4786.le]; congr 1; ring
  have h_step_52051 : Θ ≤ t :=
    (le_self_pow₀ (by linarith) (lt_of_lt_of_le (by norm_num) (le_max_right aux_sym_9789 8)).ne').trans aux_sym_7601
  have h_step_15981 : 100 ≤ t := by linarith
  have aux_sym_799 : 1 ≤ t := by linarith
  have hmono : ∀ a b : ℕ, a ≤ b → t ^ a ≤ t ^ b := fun a b hab => pow_le_pow_right₀ aux_sym_799 hab
  have hA : sc.T ^ (1 / 1000 : ℝ) = t ^ 100 := by rw [← hrp]; norm_num
  have h_step_6520 : sc.T ^ (1 / 2 : ℝ) = t ^ 50000 := by rw [← hrp]; norm_num
  have h_step_23726 : sc.T = t ^ 100000 := by rw [← hrp]; norm_num
  have aux_sym_4050 : 100 * t ≤ t ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right h_step_15981 aux_sym_9449.le
  have aux_sym_393 : 10000 * t ≤ t ^ 3 := by
    rw [pow_succ]; linarith [mul_le_mul_of_nonneg_right aux_sym_4050 aux_sym_9449.le, mul_le_mul_of_nonneg_left h_step_15981 aux_sym_9449.le]
  have h_step_34214 : 100 * t ^ 100 ≤ t ^ 101 := by rw [pow_succ]; linarith [mul_le_mul_of_nonneg_left h_step_15981 (pow_nonneg aux_sym_9449.le 100)]
  have h_step_13304 := hmono 101 100000 (by norm_num)
  have h_step_32630 := hmono 2 100 (by norm_num)
  have h_step_33898 := hmono 3 100 (by norm_num)
  have h_step_44991 : t ≤ t ^ 100 := by simpa using hmono 1 100 (by norm_num)
  have htT : t ^ 100 ≤ sc.T := by rw [h_step_23726]; exact hmono 100 100000 (by norm_num)
  have h_step_40450 : Θ ≤ sc.T := by linarith
  rw [hA] at aux_sym_8118 aux_sym_3777
  have h_step_7983 : sc.T ^ 4 ≤ (2 : ℝ) ^ sc.n := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have := Real.log_two_gt_d9
    push_cast
    linarith [mul_le_mul_of_nonneg_left this.le (by positivity : (0 : ℝ) ≤ sc.n)]
  have hpow2 : ∀ a b : ℕ, a + sc.n ≤ b → (2 : ℝ) ^ a * sc.T ^ 4 ≤ (2 : ℝ) ^ b := fun a b hab =>
    calc (2 : ℝ) ^ a * sc.T ^ 4 ≤ 2 ^ a * 2 ^ sc.n := mul_le_mul_of_nonneg_left h_step_7983 (by positivity)
      _ = 2 ^ (a + sc.n) := (pow_add _ _ _).symm
      _ ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hab
  have h_step_34580 : sc.e ≤ (sc.T ^ aux_sym_9789)⁻¹ :=
    h_step_3586.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 (le_max_left _ _)))
  have hUT : U + 30 * Real.log sc.T ≤ sc.T / 4 := by linarith
  have h_step_43301 : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by rw [hA]; linarith
  have h_step_17314 : AuxNs2680 w sc h η m 0 (AuxNs5455.logDef_54 η) (3 * sc.n * Real.log sc.Y) (U + 30 * Real.log sc.T)
      (5 * sc.n * Real.log 2) := (hs1 (w := w) hx hS1 hmn hUT).1
  have h_step_52940 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by rw [hA]; linarith
  have h_step_19798 : 1 ≤ Real.sqrt sc.n := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn1
  have h_step_50322 : Real.sqrt sc.n ≤ sc.n := by
    linarith only [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ sc.n),
      mul_le_mul_of_nonneg_left h_step_19798 (Real.sqrt_nonneg (sc.n : ℝ))]
  have h_step_38455 : Real.sqrt sc.n ≤ sc.T ^ (1 / 1000 : ℝ) := by rw [hA]; linarith
  have h_step_51326 : ∀ α, integralNnrealFinsetDef sc.n (aux_sym_9581 h η P α) (aux_sym_9581 h η P α) ≤ sc.n := fun α =>
    (aux_sym_4074 (w := w) hx hS2 hmn hP α).trans (by exact_mod_cast hmn)
  have h_step_44860 : ∀ α, integralNnrealFinsetDef sc.n (aux_sym_9581 h η P α) (aux_sym_9581 h η P α) ≤ Real.sqrt sc.n ^ 2 := fun α => by
    rw [Real.sq_sqrt (by positivity)]; exact h_step_51326 α
  have h_step_51167 : ∀ α : σ, Real.log ((2 ^ e : ℕ) : ℝ) + 30 * Real.log sc.T ≤ U := fun _ => by
    push_cast; rw [Real.log_pow]; linarith
  have h_step_35509 : ∀ α : σ, ((2 ^ e'' : ℕ) : ℝ) * sc.T ^ 4 ≤ ((2 ^ e₃ : ℕ) : ℝ) := fun _ => by
    push_cast; exact hpow2 _ _ he''
  have h_step_43962 : ∀ α : σ, ((2 ^ e₃ : ℕ) : ℝ) * sc.T ^ 4 ≤ ((2 ^ e : ℕ) : ℝ) := fun _ => by
    push_cast; exact hpow2 _ _ h_step_9279
  have aux_sym_1439 : ∀ α : σ, 5 * sc.n * Real.log 2 ≤ Real.log ((2 ^ e'' : ℕ) : ℝ) := fun _ => by
    push_cast; rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_37054) (Real.log_nonneg (by norm_num))
  have h_step_42120 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have aux_sym_8910 : 12 * Θ ≤ (⌈12 * Θ / Real.log 2⌉₊ : ℝ) * Real.log 2 := by
    have := Nat.le_ceil (12 * Θ / Real.log 2); rwa [div_le_iff₀ h_step_42120] at this
  have hku : (⌈12 * Θ / Real.log 2⌉₊ : ℝ) * Real.log 2 ≤ 12 * Θ + 1 := by
    have := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (by positivity : 0 ≤ 12 * Θ / Real.log 2)) h_step_42120
    rw [add_mul, div_mul_cancel₀ _ h_step_42120.ne'] at this
    linarith [Real.log_two_lt_d9]
  have h_step_3981 : ∀ α : σ, ((2 ^ e : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ ⌈12 * Θ / Real.log 2⌉₊ : ℕ) : ℝ) := fun _ => by
    push_cast
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have hQ : ∀ α : σ, 3 * sc.n * Real.log sc.Y ≤ Real.log ((2 ^ ⌈12 * Θ / Real.log 2⌉₊ : ℕ) : ℝ) ∧
      Real.log ((2 ^ ⌈12 * Θ / Real.log 2⌉₊ : ℕ) : ℝ) ≤ U - 10 * Real.log sc.T := fun _ => by
    push_cast; rw [Real.log_pow]
    exact ⟨by linarith [hS.step.aux_sym_4386], by linarith⟩
  have hnorm : ∀ X, AuxNs2909 X → aux_sym_2804 (v.Y X) ≤ sc.T ^ (1 / 2 : ℝ) := by
    intro X hX
    rw [← aux_eq_lem_14495 v X hX, h_step_6520]
    have h1 := aux_sym_10207.AuxNs259.AuxNs5984.aux_le_lem_6835 h_step_12408 h_step_6475 aux_sym_8683
    have h2 : sc.T ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos aux_sym_9572 (by norm_num)
    have h3 := hmono 2 50000 (by norm_num)
    linarith
  have aux_sym_2101 : Real.log (∏ _α : σ, ((2 ^ e : ℕ) : ℝ)) = (Fintype.card σ : ℝ) * ((e : ℝ) * Real.log 2) := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]; push_cast; rw [Real.log_pow]
  have h_step_7315 : 0 ≤ (Fintype.card σ : ℝ) * ((e : ℝ) * Real.log 2) := by positivity
  have h_step_7700 : (Fintype.card σ : ℝ) * ((e : ℝ) * Real.log 2) ≤ Θ * Θ :=
    mul_le_mul h_step_40464 (h_step_38040.trans h_step_5602) (by positivity) h_step_23845.le
  obtain ⟨s, h_step_2211⟩ : ∃ s : ℝ, s = Real.sqrt (1 + Real.log (∏ _α : σ, ((2 ^ e : ℕ) : ℝ))) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [h_step_2211]; exact Real.sqrt_nonneg _
  have aux_sym_4074 : s ^ 2 = 1 + Real.log (∏ _α : σ, ((2 ^ e : ℕ) : ℝ)) := by
    rw [h_step_2211, Real.sq_sqrt (by rw [aux_sym_2101]; linarith)]
  have hs1 : 1 ≤ s := by
    rw [h_step_2211]
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ _ := Real.sqrt_le_sqrt (by rw [aux_sym_2101]; linarith)
  have h_step_56017 : s ≤ 2 * Θ := by
    have hsq : s ^ 2 ≤ (2 * Θ) ^ 2 := by rw [aux_sym_4074, aux_sym_2101]; linarith [mul_le_mul_of_nonneg_left h_step_16016 h_step_23845.le]
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq hs0, Real.sqrt_sq (by positivity)] at this
  have h_step_53037 : s ≤ sc.T := by linarith
  have h_step_20191 : Real.log (∏ _α : σ, ((2 ^ e : ℕ) : ℝ)) ≤ s ^ 2 := by rw [aux_sym_4074]; linarith
  have h_step_45882 : Real.log (s / sc.T⁻¹) ≤ 2 * Real.log sc.T := by
    rw [div_inv_eq_mul]
    calc Real.log (s * sc.T) ≤ Real.log (sc.T * sc.T) :=
          Real.log_le_log (mul_pos (by linarith) aux_sym_4786) (mul_le_mul_of_nonneg_right h_step_53037 aux_sym_4786.le)
      _ = 2 * Real.log sc.T := by rw [Real.log_mul aux_sym_4786.ne' aux_sym_4786.ne']; ring
  have h_step_15290 : 0 ≤ Real.log (s / sc.T⁻¹) := by
    rw [div_inv_eq_mul]; exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le hs1 aux_sym_9572)
  have h_step_24436 : R + 20 * s * (1 + Real.log (s / sc.T⁻¹)) + 2 ≤ Θ ^ 3 := by
    have h_step_41701 : s * (1 + Real.log (s / sc.T⁻¹)) ≤ (2 * Θ) * (1 + 2 * Θ) :=
      mul_le_mul h_step_56017 (by linarith) (by linarith) (by positivity)
    linarith [mul_le_mul_of_nonneg_left h_step_16016 (sq_nonneg Θ), mul_le_mul_of_nonneg_left h_step_16016 h_step_23845.le]
  have h_step_40774 : Θ ^ 3 ≤ sc.T := (pow_le_pow_left₀ h_step_23845.le h_step_52051 3).trans (h_step_33898.trans htT)
  have hX : R + 20 * s * (1 + Real.log (s / sc.T⁻¹)) + 2 ≤ sc.T := h_step_24436.trans h_step_40774
  have h0 : 0 < h := lt_of_lt_of_le (by positivity) h_step_6216
  have h_step_48966 : D ≤ h * sc.T ^ 2 / 10 ^ 9 := by
    have h5 : (100 : ℝ) ^ 5 ≤ t ^ 5 := pow_le_pow_left₀ (by norm_num) h_step_15981 5
    have aux_sym_10106 : 10 ^ 9 * t ≤ t ^ 6 := by rw [pow_succ]; linarith [mul_le_mul_of_nonneg_right h5 aux_sym_9449.le]
    have h7 := hmono 6 100 (by norm_num)
    have h_step_25366 : 10 ^ 9 * Θ ≤ sc.T ^ 2 := by rw [sq]; linarith [mul_le_mul_of_nonneg_left aux_sym_9572 aux_sym_4786.le]
    rw [le_div_iff₀ (by norm_num)]
    linarith [mul_le_mul_of_nonneg_left h_step_25366 h0.le]
  set u : ℝ := sc.T⁻¹ with hu
  have hu0 : 0 < u := inv_pos.2 aux_sym_4786
  have h_step_73 : sc.T * u = 1 := mul_inv_cancel₀ aux_sym_4786.ne'
  have h_step_47965 : u ≤ 1 / 100 := by rw [hu, one_div]; exact inv_anti₀ (by norm_num) h_step_49552
  have h_step_33651 : (Fintype.card σ : ℝ) ≤ sc.T := by linarith
  have h_step_4432 : (sc.T ^ 4)⁻¹ = u ^ 4 := (inv_pow sc.T 4).symm
  have h_step_13642 : sc.T * u ^ 4 = u ^ 3 := by rw [show sc.T * u ^ 4 = (sc.T * u) * u ^ 3 by ring, h_step_73, one_mul]
  have h_step_9793 : sc.T * u ^ 3 = u ^ 2 := by rw [show sc.T * u ^ 3 = (sc.T * u) * u ^ 2 by ring, h_step_73, one_mul]
  have h_step_31128 : 0 < (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ := mul_pos (by linarith) (by positivity)
  have hτ : (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ u ^ 3 := by
    rw [h_step_4432, ← h_step_13642]; exact mul_le_mul_of_nonneg_right h_step_33651 (by positivity)
  have hτ1 : (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ 1 := by linarith [pow_le_one₀ hu0.le (by linarith : u ≤ 1) (n := 3)]
  have h_step_46343 : ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) ^ (3 / 4 : ℝ) ≤ Real.sqrt ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_ge h_step_31128 hτ1 (by norm_num)
  have h_step_12319 : Real.sqrt ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) ≤ u / 6 := by
    have : (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ (u / 6) ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left h_step_47965 (sq_nonneg u)]
    have := Real.sqrt_le_sqrt this
    rwa [Real.sqrt_sq (by positivity)] at this
  have h_step_49971 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by rw [hA]; linarith
  have h_step_24743 : (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ * sc.T ^ (1 / 1000 : ℝ) ≤ u ^ 2 := by
    calc _ ≤ u ^ 3 * sc.T := mul_le_mul hτ h_step_49971 (Real.rpow_pos_of_pos aux_sym_4786 _).le (pow_nonneg hu0.le 3)
      _ = u ^ 2 := by rw [mul_comm]; exact h_step_9793
  have h_step_26633 : 4 * Θ ^ 4 ≤ sc.T := by
    have h4 := pow_le_pow_left₀ h_step_23845.le h_step_52051 4
    have h5 := hmono 5 100 (by norm_num)
    linarith [mul_le_mul_of_nonneg_left h_step_15981 (pow_nonneg aux_sym_9449.le 4)]
  have hκ : aux_sym_406 ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) ≤ (2 * Θ ^ 2)⁻¹ := by
    unfold aux_sym_406
    rw [show (2 * Θ ^ 2)⁻¹ = Real.sqrt (((2 * Θ ^ 2)⁻¹) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    have hsq : ((2 * Θ ^ 2)⁻¹) ^ 2 = (4 * Θ ^ 4)⁻¹ := by rw [inv_pow]; ring
    have h_step_14865 : u ≤ (4 * Θ ^ 4)⁻¹ := inv_anti₀ (by positivity) h_step_26633
    rw [hsq]
    linarith [mul_le_mul_of_nonneg_left h_step_47965 hu0.le]
  have h_step_14704 : 0 ≤ Λ * aux_sym_406 ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) :=
    mul_nonneg h_step_24673 (by unfold aux_sym_406; exact Real.sqrt_nonneg _)
  have hL : Λ * aux_sym_406 ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) ≤ (2 * Θ)⁻¹ := by
    calc _ ≤ Θ * (2 * Θ ^ 2)⁻¹ :=
          mul_le_mul h_step_9269 hκ (by unfold aux_sym_406; exact Real.sqrt_nonneg _) h_step_23845.le
      _ = (2 * Θ)⁻¹ := by field_simp <;> ring
  have h_step_48278 : e₀ ≤ (2 * Θ)⁻¹ := by
    have h1 : sc.T ^ (-(1 / 2 : ℝ)) = (t ^ 50000)⁻¹ := by rw [Real.rpow_neg aux_sym_4786.le, h_step_6520]
    have h2 : 2 * Θ ≤ t ^ 50000 := by linarith [hmono 2 50000 (by norm_num)]
    rw [h1] at h_step_22552
    exact h_step_22552.trans (inv_anti₀ (by positivity) h2)
  have h_step_48989 : e₀ + Λ * aux_sym_406 ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) ≤ η := by
    have : (2 * Θ)⁻¹ + (2 * Θ)⁻¹ = Θ⁻¹ := by field_simp <;> ring
    linarith
  have h_step_15648 : 0 ≤ aux_sym_7357.auxDef_10536 sc := by unfold aux_sym_7357.auxDef_10536 aux_sym_7357.aux_decl_302; positivity
  have hce : aux_sym_7357.auxDef_10536 sc ≤ η := by
    have h_step_41027 : aux_sym_7357.auxDef_10536 sc ≤ aux_sym_7357.aux_decl_302 sc 9 := by
      unfold aux_sym_7357.auxDef_10536 aux_sym_7357.aux_decl_302; exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
    have : aux_sym_7357.aux_decl_302 sc 9 ≤ Θ ^ (max aux_sym_9789 8) * aux_sym_7357.aux_decl_302 sc 9 :=
      le_mul_of_one_le_left (by unfold aux_sym_7357.aux_decl_302; positivity) (one_le_pow₀ (by linarith))
    linarith
  have h_step_41509 : 0 ≤ ∑ α, integralNnrealFinsetDef sc.n (aux_sym_9581 h η P α) (aux_sym_9581 h η P α) :=
    Finset.sum_nonneg (fun α _ => le_of_nnreal_lem_14 _ _ _)
  have h_step_6722 : ∑ α, integralNnrealFinsetDef sc.n (aux_sym_9581 h η P α) (aux_sym_9581 h η P α) ≤ (Fintype.card σ : ℝ) * sc.n := by
    calc _ ≤ ∑ _α : σ, (sc.n : ℝ) := Finset.sum_le_sum (fun α _ => h_step_51326 α)
      _ = _ := by simp
  obtain ⟨st, -, -⟩ := aux_sym_9899 (q := fun _ : σ => 2 ^ e) (q₂ := fun _ : σ => 2 ^ e₃) (q'' := fun _ : σ => 2 ^ e'')
    (Q := fun _ : σ => 2 ^ ⌈12 * Θ / Real.log 2⌉₊) (S := sc.T ^ (1 / 1000 : ℝ)) (aux_sym_4890 := h * sc.T ^ 2)
    (S₁ := sc.T) (h_step_27043 := sc.T⁻¹) (aux_sym_2733 := Real.sqrt sc.n) (s := s) (δ' := δ₁) (Λ := Λ) (e₀ := e₀)
    v h_step_50137 h_step_34580 h_step_17314 hP h_step_52940 h_step_19798 h_step_38455 h_step_44860 h_step_43301 h_step_51167 h_step_35509 h_step_43962 aux_sym_1439 h_step_3981 hQ aux_sym_8683 h_step_40959 hnorm aux_sym_10764 aux_sym_3024 h_step_4520
    hs1 h_step_53037 h_step_20191 hX h_step_48966
  have h_step_39578 : Real.log (h * sc.T ^ 2) ≤ 2 * sc.T := by
    rw [show h * sc.T ^ 2 = (h * sc.T) * sc.T by ring, Real.log_mul (mul_pos h0 aux_sym_4786).ne' aux_sym_4786.ne']
    linarith
  have h_step_44833 : 4 * sc.T ^ 7 ≤ h := by
    have h1 : sc.T ^ 8 ≤ sc.T ^ (max aux_sym_9789 8) := pow_le_pow_right₀ aux_sym_9572 (le_max_right _ _)
    linarith [mul_le_mul_of_nonneg_left (by linarith : (4 : ℝ) ≤ sc.T) (pow_pos aux_sym_4786 7).le]
  have h_step_52377 : D + 2 * sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ D + h := by
    linarith [mul_le_mul_of_nonneg_left h_step_39578 (by positivity : (0 : ℝ) ≤ 2 * sc.T ^ 6)]
  have h_step_28340 : o + 5 * sc.T⁻¹ ≤ o + sc.T ^ (-(9 / 10 : ℝ)) := by
    have h_step_42554 : (5 : ℝ) ≤ sc.T ^ (1 / 10 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num : (1 / 1000 : ℝ) ≤ 1 / 10)
      rw [hA] at this; linarith
    have h_step_256 : sc.T ^ (-(9 / 10 : ℝ)) = sc.T ^ (1 / 10 : ℝ) * sc.T⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add aux_sym_4786]; norm_num
    rw [h_step_256]
    linarith [mul_le_mul_of_nonneg_right h_step_42554 (inv_nonneg.2 aux_sym_4786.le)]
  have h_step_11218 : Real.sqrt (sqrtDef_4 sc (∑ α, integralNnrealFinsetDef sc.n (aux_sym_9581 h η P α) (aux_sym_9581 h η P α)) (Fintype.card σ)
      (Real.sqrt sc.n) δ δ₁ e₀ Λ (sc.T ^ (1 / 1000 : ℝ)) / Fintype.card σ) ≤
        Real.sqrt (30 * sc.n * (δ + δ₁ + η)) := by
    apply Real.sqrt_le_sqrt
    unfold sqrtDef_4
    exact sqrt_le_lem_40 h_step_41509 h_step_6722 hσ1 hn1 rfl aux_sym_6035 h_step_10635 h_step_21177 h_step_15648 hce (by linarith) h_step_47883 h_step_14704 h_step_48989
  obtain ⟨s', -⟩ := AuxStruct23.mono h_step_52377 h_step_24436 h_step_28340 h_step_11218 st
  exact ⟨s'⟩

end aux_sym_10207.AuxNs200.AuxNs1625
