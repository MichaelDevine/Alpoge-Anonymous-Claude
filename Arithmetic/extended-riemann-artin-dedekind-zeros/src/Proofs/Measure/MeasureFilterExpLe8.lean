module

public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Measure.MeasureFilterLogLe4
public import Proofs.Measure.MeasurableMeasureZmod51
public import Proofs.Measure.MeasureZmodFilter27
public import Proofs.Measure.MeasureFilterDistLe20
public import Proofs.Measure.MeasureFilterNnrealLe11
public import Proofs.Measure.MeasureDistNnreal2
public import Proofs.Measure.MeasureDistSqrt2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.MeasureFilterNs3

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

theorem aux_le_lem_5397 {x aux_sym_2776 q : ℝ} (hx : 1 ≤ x) (hq : 0 ≤ q) {a b : ℕ} (hab : a ≤ b)
    (h : aux_sym_2776 * x ^ b ≤ q) : aux_sym_2776 * x ^ a ≤ q := by
  rcases le_total 0 aux_sym_2776 with hR | hR
  · exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx hab) hR) h
  · have := pow_nonneg (zero_le_one.trans hx) a
    nlinarith

theorem aux_lem_11541 : AuxNs207.auxDef_4804 (![0, 1, 2] : Fin 3 → ℤ) (1, 0) :=
  ⟨by decide, fun v => by simp⟩

theorem aux_le_lem_4769 {Θ T : ℝ} {c : ℕ} (hΘ : 100 ≤ Θ) (hc : 10000 ≤ c) (hT : Θ ^ c ≤ T) :
    Θ ^ 5 ≤ T ^ (1 / 2000 : ℝ) := by
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h1 : (Θ ^ 5) ^ (2000 : ℕ) ≤ T := by
    rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ h_step_36657 (by omega)) hT
  have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ ((2000 : ℕ) : ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast (by positivity) (by norm_num)] at h2
  convert h2 using 2; norm_num

theorem aux_le_lem_7104 {Θ : ℝ} (hΘ : 100 ≤ Θ) : Θ * (Θ + 1) * (1 + Θ ^ 2) ≤ Θ ^ 5 := by
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h1 : Θ ≤ Θ ^ 4 := by simpa using pow_le_pow_right₀ h_step_36657 (show 1 ≤ 4 by norm_num)
  have h2 : Θ ^ 2 ≤ Θ ^ 4 := pow_le_pow_right₀ h_step_36657 (by norm_num)
  have h3 : Θ ^ 3 ≤ Θ ^ 4 := pow_le_pow_right₀ h_step_36657 (by norm_num)
  have h4 : 4 * Θ ^ 4 ≤ Θ ^ 5 := by
    have e : Θ ^ 5 = Θ * Θ ^ 4 := by ring
    rw [e]; nlinarith [pow_pos (show (0 : ℝ) < Θ by linarith) 4]
  have e : Θ * (Θ + 1) * (1 + Θ ^ 2) = Θ ^ 4 + Θ ^ 3 + Θ ^ 2 + Θ := by ring
  rw [e]; linarith

theorem aux_le_lem_10279 (v : AuxNs269) : (aux_sym_4323 v : ℝ) ≤ 4 := by
  cases v <;> norm_num [aux_sym_4323]

theorem aux_le_lem_9997 (sc : AuxStruct286) (hT : (2 : ℝ) ^ 243 ≤ sc.T) :
    20 * aux_sym_7357.aux_decl_302 sc 2 ≤ aux_sym_7357.aux_decl_302 sc 5 ∧ 100 / sc.T ≤ aux_sym_7357.aux_decl_302 sc 5 := by
  have aux_sym_4786 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = sc.T ^ ((1 : ℝ) / 243) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; exact Real.rpow_nonneg aux_sym_4786.le _
  have h_step_14262 : x ^ 243 = sc.T := by
    rw [hx, ← Real.rpow_natCast (sc.T ^ ((1 : ℝ) / 243)) 243, ← Real.rpow_mul aux_sym_4786.le]; norm_num
  have hx2 : 2 ≤ x := by
    rcases lt_or_ge x 2 with hlt | h2
    · have h := pow_lt_pow_left₀ hlt hx0 (by norm_num : (243 : ℕ) ≠ 0)
      rw [h_step_14262] at h; linarith
    · exact h2
  have h_step_54125 : 0 < x := by linarith
  have aux_sym_6595 : aux_sym_7357.aux_decl_302 sc 5 = x⁻¹ := by
    unfold aux_sym_7357.aux_decl_302
    rw [hx, ← Real.rpow_neg_one, ← Real.rpow_mul aux_sym_4786.le]; congr 1; norm_num
  have e2 : aux_sym_7357.aux_decl_302 sc 2 = (x ^ 27)⁻¹ := by
    unfold aux_sym_7357.aux_decl_302
    rw [hx, ← Real.rpow_natCast (sc.T ^ ((1 : ℝ) / 243)) 27, ← Real.rpow_mul aux_sym_4786.le, ← Real.rpow_neg_one,
      ← Real.rpow_mul aux_sym_4786.le]; congr 1; norm_num
  constructor
  · rw [aux_sym_6595, e2, ← one_div, ← one_div, mul_one_div, div_le_div_iff₀ (by positivity) h_step_54125]
    have h_step_27729 : (2 : ℝ) ^ 26 ≤ x ^ 26 := pow_le_pow_left₀ (by norm_num) hx2 26
    have e : x ^ 27 = x * x ^ 26 := by ring
    rw [e]; nlinarith [mul_le_mul_of_nonneg_left h_step_27729 hx0]
  · rw [aux_sym_6595, ← h_step_14262, div_le_iff₀ (by positivity)]
    have e : x ^ 243 = x * x ^ 242 := by ring
    rw [e, ← mul_assoc, inv_mul_cancel₀ h_step_54125.ne', one_mul]
    have h_step_44707 : (2 : ℝ) ^ 242 ≤ x ^ 242 := pow_le_pow_left₀ (by norm_num) hx2 242
    have h_step_40367 : (100 : ℝ) ≤ 2 ^ 242 := by norm_num
    linarith

theorem aux_lem_15416 {ϖ T G : ℝ} (hϖ : 1 ≤ ϖ) (hT : 1 ≤ T) (hG : 10 * ϖ * T ≤ G) :
    ∃ R' : ℕ, ϖ * G ^ 2 ≤ R' ∧ (R' : ℝ) ≤ G ^ 4 := by
  refine ⟨⌈ϖ * G ^ 2⌉₊, Nat.le_ceil _, ?_⟩
  have h_step_47700 : (0 : ℝ) ≤ 10 * ϖ := by linarith
  have h_step_46964 : 10 * ϖ ≤ G := by
    have := mul_le_mul_of_nonneg_left hT h_step_47700
    linarith
  have h_step_41509 : (10 : ℝ) ≤ G := by linarith
  have h1 := Nat.ceil_lt_add_one (show 0 ≤ ϖ * G ^ 2 by positivity)
  have a1 : 10 * (ϖ * G ^ 2) ≤ G ^ 3 :=
    calc 10 * (ϖ * G ^ 2) = (10 * ϖ) * G ^ 2 := by ring
      _ ≤ G * G ^ 2 := mul_le_mul_of_nonneg_right h_step_46964 (sq_nonneg G)
      _ = G ^ 3 := by ring
  have a2 : (1000 : ℝ) ≤ G ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) h_step_41509 3
    norm_num at this
    linarith
  have a3 : G ^ 3 ≤ G ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith

end aux_sym_10207.Filter.MeasureFilterNs3

namespace aux_sym_10207.Filter

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter.MeasureFilterNs3

set_option maxHeartbeats 800000 in
theorem exp_log_le_lem_113 (hH : expNnrealDef_4) : ∃ C c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), aux_sym_6649 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl aux_sym_2565 : ℕ),
      AuxNs6858 C c sc g ε Θ r κ m N ϖ i₀ kl aux_sym_2565 →
    ∀ 𝓔 : Finset (AuxStruct196 κ m → ℤ), Function.Injective (finsetDef_400 𝓔 N) →
    ∀ aux_sym_2776 : ℝ, (∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ aux_sym_2776) → Real.log aux_sym_2776 ≤ Θ ^ 2 →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ (sc' : AuxStruct286) (g' : aux_sym_6503), aux_sym_6649 c sc' g' → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → g'.β = 10 * ϖ →
      2 * (1 - 3 / sc.T) ≤ Real.exp (g'.K * g'.η) → Real.exp (g'.K * g'.η) ≤ 2 * (1 - 1 / sc.T) →
    ∀ k : Fin (m + 1) → ℕ, AuxNs3837 ((g'.β * sc'.T) ^ c) (fun i => 2 ^ k i) →
      (∀ i, Real.log ((2 : ℝ) ^ k i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
      (∀ i, aux_sym_2776 * (g'.β * sc'.T) ^ c ≤ (2 : ℝ) ^ k i) → (∀ i, sc'.n ≤ k i) →
    ∀ J : ∀ i, w.AuxNs3805 sc' (2 ^ k i) (aux_sym_9833.Cone.auxDef_5939 sc'.n ((Set.Ioc g'.β (g'.β * Real.exp (g'.K * g'.η))).indicator fun _ => (1 : ℝ≥0))),
      Le (zmodFinsetDef_12 (𝓔 := 𝓔) (N := N) (Q := fun i => 2 ^ k i) 1)
        (AuxStruct302.smul (5 * m : ℝ≥0) (AuxStruct302.aux_decl_151 fun α : AuxStruct196 κ m => (J α.2).toAuxStruct96.toAuxStruct302))
        (aux_sym_10576 (w := w) 𝓔 N ϖ R) (20 * aux_sym_7357.aux_decl_302 sc' 5) := by
  obtain ⟨ch, hh⟩ := log_finset_le_lem_21
  obtain ⟨cs, hs⟩ := MeasureZmodNs.nnreal_le_lem_88
  obtain ⟨_, cn, hn⟩ := measurable_log_le_lem_3 hH
  refine ⟨8, ch + cs + cn + 10300, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl aux_sym_2565 h_step_40194 𝓔 hinj aux_sym_2776 h_step_15686 h_step_33487 R hR1 _ sc' g' h_step_42058 _ h_step_23329 _ hβ' _ _ k hF h_step_47088
    h_step_53081 _ J
  generalize hc : ch + cs + cn + 10300 = c at *
  have hΘ : (100 : ℝ) ≤ Θ := h_step_40194.aux_sym_1209
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_7601 : Θ ^ c ≤ sc.T := h_step_40194.fld_748
  have h_step_29171 : Θ ^ c ≤ sc'.T := by rw [h_step_23329]; exact aux_sym_7601
  have h_step_49283 : sc.T ^ c ≤ g.β := hE.aux_sym_7415.2.2.2.1
  have aux_sym_4200 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.fld_2681.le; positivity)
  have h_step_14753 : 2 / 5 * g.β ≤ (ϖ : ℝ) := by
    rw [h_step_40194.exp_fld_16]
    have := mul_le_mul_of_nonneg_left aux_sym_4200 (by linarith [g.fld_2271] : (0 : ℝ) ≤ 2 / 5 * g.β)
    linarith
  have aux_sym_10464 : sc.T ^ 2 ≤ sc.T ^ c := pow_le_pow_right₀ aux_sym_9572 (by omega)
  have h_step_47700 : 0 < (ϖ : ℝ) := by linarith [g.fld_2271]
  have h_step_38219 : (0 : ℝ≥0) < ϖ := by exact_mod_cast h_step_47700
  have h_step_24165 : sc.T ≤ ϖ := by
    have h_step_40367 : 100 * sc.T ≤ sc.T ^ 2 := by nlinarith [sc.aux_sym_5686]
    linarith
  have h_step_32018 : sc'.T ≤ ϖ := by rw [h_step_23329]; exact h_step_24165
  have h_step_44204 : (1 : ℝ) ≤ sc'.T := by rw [h_step_23329]; exact aux_sym_9572
  have hm1 : 1 ≤ m := h_step_40194.fld_1701
  have h_step_22233 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast h_step_40194.fld_1062) h_step_40194.r_le
  have h_step_14765 : (κ : ℝ) ≤ Θ := h_step_40194.fld_2473
  have h_step_44170 : (1 : ℝ) ≤ ϖ := le_trans aux_sym_9572 h_step_24165
  have h_step_40652 : 1 ≤ g'.β * sc'.T := by
    rw [hβ']
    have := mul_le_mul h_step_44170 h_step_44204 zero_le_one (by linarith)
    linarith
  have h_step_35468 : (ϖ : ℝ) ≤ g'.β * sc'.T := by
    rw [hβ']
    have := mul_le_mul_of_nonneg_left h_step_44204 h_step_47700.le
    linarith
  have h_step_42729 : ∀ i, Real.log (((2 ^ k i : ℕ)) : ℝ) ≤ sc'.T ^ (1 / 1000 : ℝ) / 2 := by
    intro i; rw [h_step_23329]; push_cast; exact h_step_47088 i
  have hQR : ∀ i, aux_sym_2776 * (g'.β * sc'.T) ^ c ≤ (((2 ^ k i : ℕ)) : ℝ) := by
    intro i; push_cast; exact h_step_53081 i
  have h_step_36575 : ∀ i : Fin 3, Le (zmodFinsetDef_12 (𝓔 := 𝓔) (N := N) (Q := fun i => 2 ^ k i) (1 : ℤ))
      (AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 i)) (nnrealDef_22 (κ := κ) J (aux_sym_1160 i)))
      (AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 i)) (auxDef_66 (w := w) m (aux_sym_1160 i) (finsetDef_400 𝓔 N))) (4 * aux_sym_7357.aux_decl_302 sc' 5) := by
    intro i
    have aux_sym_10268 : aux_sym_1160 i = some (-1) ∨ aux_sym_1160 i = some (-2) ∨ aux_sym_1160 i = none := by
      fin_cases i <;> simp [aux_sym_1160]
    have aux_sym_5417 : (κ : ℝ) * (m + 1) * (1 + Real.log aux_sym_2776) ≤ sc'.T ^ (1 / 2000 : ℝ) := by
      have h5 := aux_le_lem_4769 (c := c) hΘ (by omega) h_step_29171
      have aux_sym_6142 : (0 : ℝ) ≤ κ * (m + 1) := by positivity
      have hA : (κ : ℝ) * (m + 1) * (1 + Real.log aux_sym_2776) ≤ (κ : ℝ) * (m + 1) * (1 + Θ ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) aux_sym_6142
      have hB : (κ : ℝ) * (m + 1) * (1 + Θ ^ 2) ≤ Θ * (Θ + 1) * (1 + Θ ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul h_step_14765 (by linarith) (by positivity) (by linarith)
      linarith [aux_le_lem_7104 hΘ]
    have hb : |((1 : ℤ) : ℝ)| * aux_sym_2776 * (g'.β * sc'.T) ^ ch ≤ (((2 ^ k (Fin.last m) : ℕ)) : ℝ) := by
      rw [Int.cast_one, abs_one, one_mul]
      exact aux_le_lem_5397 h_step_40652 (Nat.cast_nonneg _) (by omega) (hQR _)
    have h := hh w sc' g' (h_step_42058.mono (by omega)) 𝓔 aux_sym_2776 h_step_15686 aux_sym_5417 (fun i => 2 ^ k i)
      (hF.mono (pow_le_pow_right₀ h_step_40652 (by omega))) h_step_42729 1 hb sc'.n
      (Set.Ioc g'.β (g'.β * Real.exp (g'.K * g'.η))) J (aux_sym_1160 i) aux_sym_10268
    exact AuxNs207.aux_lem_29511 (AuxNs207.aux_lem_6993 h (aux_sym_4323 (aux_sym_1160 i)))
      (mul_le_mul_of_nonneg_right (aux_le_lem_10279 _) (aux_sym_4207 sc' 5))
  have aux_sym_4939 : g'.β * sc'.T ≤ sc'.G := le_trans (le_self_pow₀ h_step_40652 (by omega)) h_step_42058.aux_sym_7269
  rw [hβ'] at aux_sym_4939
  obtain ⟨R', h_step_17547, h_step_3500⟩ := aux_lem_15416 h_step_44170 h_step_44204 aux_sym_4939
  have h_step_25288 : ∀ i : Fin 3, AuxNs207.AuxNs5581 (AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 i)) (nnrealDef_22 (κ := κ) J (aux_sym_1160 i)))
      (R' / ϖ) (aux_sym_7357.aux_decl_302 sc' 2) := fun i =>
    hs w sc' g' (h_step_42058.mono (by omega)) Θ hΘ (le_trans (pow_le_pow_right₀ h_step_36657 (by omega)) h_step_29171) κ m hm1 h_step_22233 h_step_14765
      ϖ R' h_step_32018 h_step_17547 (fun i => 2 ^ k i) _ J (aux_sym_1160 i)
  have hyR : ∀ i : Fin 3, AuxNs207.AuxNs5581 (AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 i)) (auxDef_66 (w := w) m (aux_sym_1160 i) (finsetDef_400 𝓔 N)))
      (R / ϖ) (aux_sym_7357.aux_decl_302 sc' 2) := fun i =>
    AuxNs1162.of_log_nnreal_lem (c := c) (by omega) h_step_40194 hinj h_step_15686 h_step_33487 hR1 h_step_47700 h_step_23329 (aux_sym_1160 i)
  have h_step_25907 := AuxNs207.of_nnreal_lem_162 aux_sym_11033 aux_lem_11541 (by norm_num) h_step_38219 h_step_36575 h_step_25288 hyR
  have h3 := AuxNs207.aux_lem_6993 h_step_25907 3
  have h_step_42453 := hn w sc' g' (h_step_42058.mono (by omega)) Θ hΘ (le_trans (pow_le_pow_right₀ h_step_36657 (by omega)) h_step_29171)
    κ m hm1 h_step_22233 h_step_14765 ϖ R' h_step_32018 h_step_35468 h_step_17547 h_step_3500 (fun i => 2 ^ k i)
    (hF.mono (pow_le_pow_right₀ h_step_40652 (by omega))) h_step_42729 (Set.Ioc g'.β (g'.β * Real.exp (g'.K * g'.η)))
    measurableSet_Ioc (by rw [hβ']; exact Set.Ioc_subset_Icc_self.trans Set.Icc_subset_Ici_self) J
  have h_step_35576 : ((5 * m : ℕ) : ℝ≥0) = (5 * m : ℝ≥0) := by push_cast; ring
  rw [h_step_35576] at h_step_42453
  have hfin := AuxNs207.aux_lem_9056 h3 h_step_42453
  refine AuxNs207.aux_lem_29511 hfin ?_
  have h_step_29588 : (2 : ℝ) ^ 243 ≤ sc'.T :=
    calc (2 : ℝ) ^ 243 ≤ Θ ^ 243 := pow_le_pow_left₀ (by norm_num) (by linarith) 243
      _ ≤ Θ ^ c := pow_le_pow_right₀ h_step_36657 (by omega)
      _ ≤ sc'.T := h_step_29171
  obtain ⟨a, b⟩ := aux_le_lem_9997 sc' h_step_29588
  have h_step_30426 := aux_le_lem_3757 sc' 4
  have h_step_40367 : 100 / (ϖ : ℝ) ≤ 100 / sc'.T := div_le_div_of_nonneg_left (by norm_num) (by linarith) h_step_32018
  push_cast
  linarith

end aux_sym_10207.Filter
