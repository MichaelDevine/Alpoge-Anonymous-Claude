module

public import Proofs.Measure.MeasureDistLogLe14
public import Proofs.Metric.ZmodDistSqrtLe
public import Proofs.Measure.MeasureZmodNnreal15
public import Proofs.Measure.MeasureZmodPrimeNeZero4
public import Proofs.General.AuxLeLemmas163
public import Proofs.General.LogLt5
public import Proofs.Matrix.MatrixAlgHomZmodLe3
public import Proofs.Measure.MeasureDetDistNeZero
public import Proofs.Measure.MeasureIntegrableIntegralEq53
public import Proofs.Measure.MeasureNnreal12
public import Proofs.Measure.MeasureDetZmodLe
public import Proofs.Measure.MeasurableMeasureIntegrableLe73
public import Proofs.General.AuxLeLemmas192

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.AuxNs1530

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124

open Classical aux_sym_9833.ZmodPrimeNs6 in
set_option maxHeartbeats 800000 in
theorem log_nnreal_ne_zero_lem_2 (hS : expNnrealDef_4) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      AuxNs5511 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (aux_sym_8064 : ℝ), 2 ≤ aux_sym_8064 → auxDef_2464 e N 1 aux_sym_8064 → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, ((σ' : ℝ) + hi) * sc.G + 2 ≤ R → (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (B' : aux_sym_1797 → Box Q) (Z : aux_sym_1797 → Box N), AuxNs2909 (aux_sym_352 B' Z) → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ v : ℤ, (v = 0 ∨ v = 1) → (∀ u, ν u ≠ v) → s ≠ v →
    ∀ D : aux_sym_10033.AuxStruct29 w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = aux_sym_3825 (ν u)) → (∀ u, D.R u = R) →
      (∀ u : Fin k, D.z u.castSucc = aux_sym_10033.aux_decl_664 R (σ' • (zmodDef_263 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y (aux_sym_352 B' Z))) →
      D.g (Fin.last k) = aux_sym_3825 v →
      D.z (Fin.last k) = aux_sym_10033.aux_decl_664 R (lo.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_281 e v Z) ⊞₂
        lo.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_281 e v B')) →
      k * σ' * nnrealSumDef_5 sc.n st - nnrealSumDef_3 e sc.n st + lo * nnrealSumDef_16 e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log aux_sym_8064 / aux_sym_8064) + k)) / 2 + k * σ' * (sc.T ^ c₁)⁻¹) ≤
        aux_sym_6129 (D.aux_sym_228.aux_sym_347 ((s : ℚ), 1)) ((zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) s).Y (fun o => zmodDef_292 (B' o) (Z o))) := by
  obtain ⟨aux_sym_3979, hM⟩ := MeasureZmodNs128.zmod_dist_ne_zero_lem_4 hS (c₁ + 10)
  obtain ⟨aux_sym_10311, hA⟩ := AuxNs6573.nnreal_le_lem_17 hS (c₁ + 10)
  obtain ⟨aux_sym_519, hB⟩ := AuxNs6573.nnreal_le_lem_2 hS (c₁ + 10)
  obtain ⟨cN, hN⟩ := MeasureIntegrableNs4.log_nnreal_le_lem_35 hS (c₁ + 10)
  obtain ⟨h_step_24890, hU⟩ := MeasureIntegrableNs4.nnreal_eq_zero_lem_11
  refine ⟨aux_sym_3979 + aux_sym_10311 + aux_sym_519 + cN + h_step_24890 + 10 * c₁ + 400, ?_⟩
  intro c hc w sc g h_step_5876 hG Pl h_step_43816 σ _ _ _ _ e st m l L q₀ N Q _ _ H h_step_10179 lo hi hsupp hhi hlh aux_sym_8064 h_step_34109 aux_sym_3898 Θ h_step_22233 hΘ
    J k ν h_step_30667 hk h_step_33949 h_step_11153 σ' hσ1 h_step_41347 h_step_16452 hΛ R hR1 h_step_45356 h_step_2433 B' Z h_step_10233 s h_step_53213 h_step_6090 v aux_sym_6589 h_step_15461 aux_sym_4750 D h_step_5815 h_step_3064 hDz h_step_15703 h_step_29931
  have hT := sc.aux_sym_5686
  have h_step_41943 := sc.aux_sym_10381
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have aux_sym_4939 : (1 : ℝ) ≤ sc.G := by linarith
  have h_step_25584 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have aux_sym_9068 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have aux_sym_6640 : (1 : ℝ) ≤ k := by linarith
  have h_step_32893 : 1 + sc.T ≤ sc.T ^ 2 := by nlinarith
  have h_step_6650 : (k : ℝ) ≤ sc.T := h_step_33949.trans (by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have h_step_36102 : 2 * (k : ℝ) + 2 ≤ sc.T := by
    have h1 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
    have h2 : sc.T ^ ((1 : ℝ) / 2) = √sc.T := (Real.sqrt_eq_rpow sc.T).symm
    have h3 : √sc.T * √sc.T = sc.T := Real.mul_self_sqrt (by linarith)
    have h4 : (10 : ℝ) ≤ √sc.T := by
      rw [show (10 : ℝ) = √100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hT
    have h5 : (k : ℝ) ≤ √sc.T := by rw [← h2]; exact h_step_33949.trans h1
    nlinarith
  have hUX : AuxNs2909 fun o => zmodDef_292 (B' o) (Z o) := AuxNs2909.comp h_step_10233 aux_lem_29417
  set J' := fun α => (J α).toAuxStruct96.toAuxStruct302 with hJ'
  set y := (zmodDef_145 e J' s).Y (fun o => zmodDef_292 (B' o) (Z o)) with h_step_11123
  set X : Fin k → w.A.M.F := fun u => (zmodDef_263 e J' (ν u) N).Y (aux_sym_352 B' Z) with h_step_47152
  set X₀ : w.A.M.F := aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 (zmodDef_281 e v Z) (zmodDef_281 e v B')) with h_step_53333
  set o : ℝ := (sc.T ^ (c₁ + 10))⁻¹ with h_step_16635
  set g₄ : ℝ := (sc.G ^ 4)⁻¹ with h_step_18497
  have h_step_6475 : 0 < o := inv_pos.2 (pow_pos (by linarith) _)
  have h_step_6791 : o ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ aux_sym_9572)
  have h_step_9320 : o * sc.T ^ 10 ≤ (sc.T ^ c₁)⁻¹ := by
    have aux_sym_4786 : sc.T ≠ 0 := by positivity
    rw [h_step_16635, pow_add]
    field_simp
    rfl
  have hg0 : 0 ≤ g₄ := by positivity
  have h_step_10953 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ aux_sym_9572) h_step_5876.2.2.2.1
  have h_step_12396 : sc.T ^ c ≤ sc.G := le_trans (pow_le_pow_left₀ (by linarith) (by nlinarith) c) hG
  have h_step_46016 : g₄ ≤ o := by
    rw [h_step_18497, h_step_16635]
    refine inv_anti₀ (pow_pos (by linarith) _) ?_
    calc sc.T ^ (c₁ + 10) ≤ sc.T ^ c := pow_le_pow_right₀ aux_sym_9572 (by omega)
      _ ≤ sc.G := h_step_12396
      _ ≤ sc.G ^ 4 := le_self_pow₀ aux_sym_4939 (by norm_num)
  have h_step_47700 : 0 ≤ √(10 * Real.log aux_sym_8064 / aux_sym_8064) := Real.sqrt_nonneg _
  have hw0 : 0 ≤ hi * √(10 * Real.log aux_sym_8064 / aux_sym_8064) := mul_nonneg (by linarith) h_step_47700
  have h_step_11548 : (1 : ℝ) ≤ lo := h_step_25584.trans h_step_41347
  have h_step_54627 : (0 : ℝ) ≤ lo := by linarith
  have h_step_21306 : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ h_step_54627
  have h_step_50557 : 4 * lo ≤ k * σ' := by linarith
  have h_step_27813 : ∀ u, w.aux_sym_49 (X u) (sc.G ^ 4) (sc.G ^ 20) o := fun u =>
    hB c (by omega) w sc g h_step_5876 hG e st m l L q₀ N Q H h_step_10179 J (ν u) (h_step_11153 u) _ h_step_10233
  obtain ⟨h_step_53830, h_step_12257⟩ := hU c (by omega) w sc g h_step_5876 hG e st m l L q₀ N Q H h_step_10179 B' Z h_step_10233 v aux_sym_6589 lo.toNNReal
  let aux_sym_2741 : Fin (k + 1) → w.A.M.F := Fin.snoc (α := fun _ => w.A.M.F) X X₀
  let aux_sym_7758 : Fin (k + 1) → ℝ≥0 := Fin.snoc (α := fun _ => ℝ≥0) (fun _ => σ') lo.toNNReal
  let aux_sym_6104 : Fin (k + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) (fun _ => sc.G ^ 4) (sc.G / 2)
  let AuxStruct50 : Fin (k + 1) → ℝ := fun _ => sc.G ^ 20
  let h_step_2333 : Fin (k + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) (fun _ => o) g₄
  have hXs : ∀ u, w.aux_sym_49 (aux_sym_2741 u) (aux_sym_6104 u) (AuxStruct50 u) (h_step_2333 u) := by
    intro u
    induction u using Fin.lastCases with
    | last => simpa [aux_sym_2741, aux_sym_6104, AuxStruct50, h_step_2333] using h_step_12257
    | cast u => simpa [aux_sym_2741, aux_sym_6104, AuxStruct50, h_step_2333] using h_step_27813 u
  have aux_sym_1270 : ∀ u, 1 ≤ aux_sym_7758 u := by
    intro u
    induction u using Fin.lastCases with
    | last =>
      simp only [aux_sym_7758, Fin.snoc_last]
      rw [← NNReal.coe_le_coe, h_step_21306]; exact_mod_cast h_step_11548
    | cast u => simpa [aux_sym_7758] using hσ1
  have hg1 : g₄ ≤ 1 := h_step_46016.trans h_step_6791
  have h_step_4520 : ∀ u, (aux_sym_7758 u : ℝ) * (aux_sym_6104 u + h_step_2333 u) + 4 ≤ R := by
    intro u
    induction u using Fin.lastCases with
    | last =>
      simp only [aux_sym_7758, aux_sym_6104, h_step_2333, Fin.snoc_last, h_step_21306]
      have h1 : lo * (sc.G / 2 + g₄) ≤ lo * (sc.G / 2 + 1) := by gcongr
      have h2 : (2 : ℝ) ≤ σ' * sc.G := by nlinarith
      nlinarith
    | cast u =>
      simp only [aux_sym_7758, aux_sym_6104, h_step_2333, Fin.snoc_castSucc]
      have h1 : (σ' : ℝ) * (sc.G ^ 4 + o) ≤ σ' * (sc.G ^ 4 + 1) := by gcongr
      have h2 : sc.G ^ 4 * 99 ≤ sc.G ^ 5 := by
        have : sc.G ^ 5 = sc.G ^ 4 * sc.G := by ring
        rw [this]; gcongr; linarith
      have h3 : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ aux_sym_4939
      nlinarith
  have hzs : ∀ u, D.z u = aux_sym_10033.aux_decl_664 R (aux_sym_7758 u • aux_sym_2741 u) := by
    intro u
    induction u using Fin.lastCases with
    | last => simp only [aux_sym_7758, aux_sym_2741, Fin.snoc_last]; rw [h_step_29931, h_step_53830]
    | cast u => simp only [aux_sym_7758, aux_sym_2741, Fin.snoc_castSucc]; exact hDz u
  obtain ⟨D', h_step_39370, h_step_55488, hfin, h_step_1647, h_step_3280, h_step_23817⟩ :=
    MeasureDetNs3.dist_sum_ne_zero_of_nnreal_lem w D R h_step_3064 aux_sym_2741 aux_sym_7758 aux_sym_1270 aux_sym_6104 AuxStruct50 h_step_2333 hXs h_step_4520 hzs
  have hg' : ∀ u, D'.g u = aux_sym_3825 (MeasureZmodNs78.aux_decl_114 ν v u) := by
    intro u
    rw [h_step_39370]
    induction u using Fin.lastCases with
    | last => rw [MeasureZmodNs78.aux_eq_lem_1384]; exact h_step_15703
    | cast u => rw [MeasureZmodNs78.aux_eq_lem_9171]; exact h_step_5815 u
  have h_step_379 : ∀ u : Fin k, dist (D'.z u.castSucc) (σ' • X u) ≤ σ' * o + 4 := fun u => by
    have := h_step_3280 u.castSucc; simpa [aux_sym_7758, aux_sym_2741, h_step_2333] using this
  have h_step_35366 : dist (D'.z (Fin.last k)) (lo.toNNReal • X₀) ≤ lo * g₄ + 4 := by
    have := h_step_3280 (Fin.last k); simpa [aux_sym_7758, aux_sym_2741, h_step_2333, h_step_21306] using this
  have aux_sym_6035 : 0 ≤ σ' * o + 4 + lo * g₄ := by positivity
  have h_step_7369 : 0 ≤ (σ' : ℝ) * o := by positivity
  have h_step_46413 : 0 ≤ lo * g₄ := by positivity
  have h_step_50292 := hM c (by omega) w sc g h_step_5876 hG e st m l L q₀ N Q H h_step_10179 lo hi hsupp hhi hlh aux_sym_8064 h_step_34109 aux_sym_3898 Θ hΘ J ν
    h_step_30667 hk h_step_33949 h_step_11153 σ' hσ1 h_step_41347 h_step_16452 hΛ B' Z h_step_10233 s h_step_53213 h_step_6090 v aux_sym_6589 h_step_15461 aux_sym_4750 D' (σ' * o + 4 + lo * g₄) aux_sym_6035
    (fun u => (h_step_379 u).trans (by linarith)) (h_step_35366.trans (by linarith))
  rw [← h_step_16635] at h_step_50292
  have h_step_14260 := fun (u : ℤ) (hu : (|u| : ℝ) ≤ H) =>
    hN c (by omega) w sc g h_step_5876 hG e st m l L q₀ N Q H h_step_10179 J u hu B' Z h_step_10233
  have h_step_55645 : aux_sym_2804 y ^ 2 ≤ nnrealSumDef_5 sc.n st + o := by rw [h_step_16635]; exact (h_step_14260 s h_step_53213).1
  have h_step_35894 : ∀ u, aux_sym_2804 (X u) ^ 2 ≤ 2 * nnrealSumDef_5 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * o := fun u => by
    rw [h_step_16635]; exact (h_step_14260 (ν u) (h_step_11153 u)).2.1
  have h_step_8490 : aux_sym_2804 X₀ ^ 2 ≤ 2 * ∑ α, Real.log (Q α) := by
    rcases aux_sym_6589 with rfl | rfl
    · exact (h_step_14260 s h_step_53213).2.2.1
    · exact (h_step_14260 s h_step_53213).2.2.2
  obtain ⟨hsq, -, hPl, h_step_6634⟩ := AuxNs5731.log_card_le_of_nnreal_lem (by omega : 1 ≤ c) h_step_10179 hsupp h_step_11548 hhi
  have h_step_55692 : (Fintype.card σ : ℝ) ≤ sc.T := h_step_10179.card_le.trans (by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have h_step_33816 : ∑ α, Real.log (Q α) ≤ Fintype.card σ * (sc.T / 100) := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => h_step_10179.log_fld_21 α
      _ = Fintype.card σ * (sc.T / 100) := by simp
  have h_step_11388 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have h_step_1239 : 0 ≤ ∑ α, Real.log (Q α) := Finset.sum_nonneg fun α _ =>
    (add_nonneg (mul_nonneg hm0 (Real.log_nonneg one_le_two)) zero_le_one).trans (h_step_6634 α)
  have h_step_49023 : (Fintype.card σ : ℝ) = 0 ∨ (1 ≤ (Fintype.card σ : ℝ) ∧ 1 ≤ Θ ∧ (m : ℝ) ≤ sc.T / 69) := by
    rcases isEmpty_or_nonempty σ with h_step_44511 | ⟨⟨α₀⟩⟩
    · left; simp
    · right
      have h1 := (h_step_6634 α₀).trans (h_step_10179.log_fld_21 α₀)
      have h2 : (m : ℝ) * 0.69 ≤ (m : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left h_step_11388.le hm0
      refine ⟨by exact_mod_cast Fintype.card_pos_iff.2 ⟨α₀⟩, ?_, by linarith⟩
      have h3 := (h_step_6634 α₀).trans (hΘ α₀)
      have h4 : 0 ≤ (m : ℝ) * Real.log 2 := mul_nonneg hm0 (Real.log_nonneg one_le_two)
      linarith
  have h_step_31682 : sc.T ^ 2 = sc.T * sc.T := by ring
  have h_step_23329 : sc.T * 100 ≤ sc.T * sc.T := mul_le_mul_of_nonneg_left hT (by linarith)
  have h_step_39874 : nnrealSumDef_5 sc.n st + Fintype.card σ ≤ sc.T ^ 2 / 4 := by
    rcases h_step_49023 with h0 | ⟨h1, -, hm⟩
    · rw [h0] at hsq ⊢; simp only [zero_mul] at hsq; linarith
    · have h2 : (Fintype.card σ : ℝ) * m ≤ sc.T * (sc.T / 69) :=
        mul_le_mul h_step_55692 hm hm0 (by linarith)
      have h3 : sc.T * (sc.T / 69) = sc.T ^ 2 / 69 := by ring
      linarith
  have aux_sym_1836 : ∀ a b : ℝ, 0 ≤ b → a ≤ b ^ 2 → √a ≤ b := fun a b hb h =>
    (Real.sqrt_le_sqrt h).trans (le_of_eq (Real.sqrt_sq hb))
  set aux_sym_5393 := √(nnrealSumDef_5 sc.n st + Fintype.card σ) with h_step_5484
  set h_step_48203 := √(2 * nnrealSumDef_5 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) with h_step_1896
  set aux_sym_7894 := √(2 * nnrealSumDef_5 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ + 2) with h_step_42629
  set numberFieldPolyFinrankDef_5 := √(2 * ∑ α, Real.log (Q α)) with h_step_33167
  have h_step_27875 : 0 ≤ nnrealSumDef_5 sc.n st := by
    unfold nnrealSumDef_5 integralNnrealFinsetDef
    refine Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun j _ => setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    have : (0 : ℝ) < μ := hμ
    positivity
  have h_step_48604 : aux_sym_2804 y ≤ aux_sym_5393 := by
    rcases isEmpty_or_nonempty σ with h_step_44511 | h_step_11397
    · have hy0 : y = 0 := by
        show AuxStruct302.auxDef_6884 J' _ = 0
        simp [AuxStruct302.auxDef_6884, aux_sym_4518, Finset.univ_eq_empty]
      rw [hy0, aux_eq_zero_lem_2150]; exact Real.sqrt_nonneg _
    · have h1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
      exact Real.le_sqrt_of_sq_le (by linarith)
  have h_step_39760 : aux_sym_5393 ≤ sc.T := aux_sym_1836 _ _ (by linarith) (by linarith)
  have h_step_35106 : aux_sym_7894 ≤ sc.T := by
    apply aux_sym_1836 _ _ (by linarith)
    have h1 : ∑ α, Real.log (Q α) ≤ sc.T * (sc.T / 100) :=
      h_step_33816.trans (mul_le_mul_of_nonneg_right h_step_55692 (by positivity))
    have h3 : sc.T * (sc.T / 100) = sc.T ^ 2 / 100 := by ring
    linarith
  have h_step_25263 : numberFieldPolyFinrankDef_5 ≤ sc.T := by
    apply aux_sym_1836 _ _ (by linarith)
    have h1 : ∑ α, Real.log (Q α) ≤ sc.T * (sc.T / 100) :=
      h_step_33816.trans (mul_le_mul_of_nonneg_right h_step_55692 (by positivity))
    have h3 : sc.T * (sc.T / 100) = sc.T ^ 2 / 100 := by ring
    linarith
  have h_step_30511 : h_step_48203 ≤ aux_sym_7894 := Real.sqrt_le_sqrt (by linarith)
  have h_step_6307 : ∀ u, aux_sym_2804 (X u) ≤ aux_sym_7894 := fun u => Real.le_sqrt_of_sq_le (by
    have := h_step_35894 u
    have : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    linarith)
  have h_step_17120 : aux_sym_2804 X₀ ≤ numberFieldPolyFinrankDef_5 := Real.le_sqrt_of_sq_le h_step_8490
  have h_step_39114 : aux_sym_5393 ^ 2 ≤ 2 * Fintype.card σ * Θ := by
    rw [h_step_5484, Real.sq_sqrt (by positivity)]
    rcases h_step_49023 with h0 | ⟨h1, h_step_36657, -⟩
    · rw [h0] at hsq ⊢; simp only [zero_mul] at hsq ⊢; linarith
    · have h2 : (Fintype.card σ : ℝ) * m ≤ Fintype.card σ * Θ := mul_le_mul_of_nonneg_left h_step_22233 (by linarith)
      have h5 : (Fintype.card σ : ℝ) ≤ Fintype.card σ * Θ := le_mul_of_one_le_right (by linarith) h_step_36657
      linarith
  set h_step_29037 := D'.aux_sym_228.aux_sym_347 ((s : ℚ), 1) with h_step_51252
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := by simp [Prod.ext_iff]
  have hNF : aux_sym_2804 h_step_29037 ≤ k * (σ' * aux_sym_7894 + σ' * o + 4) + (lo * numberFieldPolyFinrankDef_5 + lo * g₄ + 4) := by
    refine (MeasureDetNs.sum_le_lem_278 D' hp0).trans ?_
    rw [Fin.sum_univ_castSucc]
    have h1 : ∑ u : Fin k, aux_sym_2804 (D'.z u.castSucc) ≤ k * (σ' * aux_sym_7894 + σ' * o + 4) := by
      calc ∑ u : Fin k, aux_sym_2804 (D'.z u.castSucc) ≤ ∑ _u : Fin k, (σ' * o + 4 + σ' * aux_sym_7894) :=
            Finset.sum_le_sum fun u _ => MeasureDetNs.le_of_dist_nnreal_lem_11 (h_step_379 u) (h_step_6307 u)
        _ = k * (σ' * aux_sym_7894 + σ' * o + 4) := by simp; ring
    have h2 := MeasureDetNs.le_of_dist_nnreal_lem_11 h_step_35366 h_step_17120
    rw [h_step_21306] at h2
    linarith
  have h_step_15226 : lo ≤ k * σ' / 4 := by linarith
  have h_step_29733 : aux_sym_2804 h_step_29037 ≤ (2 * k + 2) * (σ' * sc.T + σ' + 4) :=
    AuxNs1074.aux_le_lem_6111 (by linarith) (by positivity) (by linarith) h_step_35106 (Real.sqrt_nonneg _) h_step_25263 h_step_6791 hg0 hg1 h_step_54627
      h_step_15226 hNF
  have h_step_50446 : y.aux_sym_181 = 0 := (zmodDef_145 e J' s).mean _ hUX
  have hyA : w.aux_sym_49 y (sc.G ^ 4) (sc.G ^ 20) o :=
    hA c (by omega) w sc g h_step_5876 hG e st m l L q₀ N Q H h_step_10179 J s h_step_53213 _ hUX
  have h_step_6656 := h_step_10179.aux_sym_6723
  have h_step_45554 : Real.log (2 * H) ≤ 1 + sc.T := by
    have h2 : Real.log (2 * H) = Real.log 2 + Real.log H := Real.log_mul (by norm_num) (by linarith)
    have h3 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have h4 : Real.log H ≤ sc.T := h_step_10179.log_fld_53.trans (by
      calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
        _ = sc.T := Real.rpow_one _)
    linarith
  have h_step_3149 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have h_step_39491 : ∀ x : ℝ, |x| ≤ H → Real.log (1 + |x|) ≤ sc.T ^ 2 := by
    intro x hx
    have h1 : Real.log (1 + |x|) ≤ Real.log (2 * H) := Real.log_le_log (by positivity) (by linarith)
    exact h1.trans (h_step_45554.trans h_step_32893)
  have h_step_31351 : ∀ u, Real.log (1 + |((MeasureZmodNs78.aux_decl_114 ν v u : ℤ) : ℝ)|) ≤ sc.T ^ 2 := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [MeasureZmodNs78.aux_eq_lem_1384]; exact h_step_39491 _ (by rcases aux_sym_6589 with rfl | rfl <;> simp <;> linarith)
    | cast u => rw [MeasureZmodNs78.aux_eq_lem_9171]; exact h_step_39491 _ (h_step_11153 u)
  have hs' : ∀ u, s ≠ MeasureZmodNs78.aux_decl_114 ν v u := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [MeasureZmodNs78.aux_eq_lem_1384]; exact aux_sym_4750
    | cast u => rw [MeasureZmodNs78.aux_eq_lem_9171]; exact h_step_6090 u
  set aux_sym_5734 : ℝ := (D'.aux_sym_5734 : ℝ) with h_step_42841
  set S : ℝ := aux_sym_5734 + aux_sym_2804 h_step_29037 + sc.G ^ 4 + 2 with h_step_38171
  set K : ℝ := o ^ 2 / (8 * S + 4 * aux_sym_5734 + 1) with h_step_23840
  have h_step_47087 : 0 ≤ aux_sym_5734 := Nat.cast_nonneg _
  have aux_sym_4670 : 0 ≤ sc.G ^ 4 := by positivity
  have hS2 : 2 ≤ S := by have := aux_sym_6881 h_step_29037; linarith
  have hden : 0 < 8 * S + 4 * aux_sym_5734 + 1 := by linarith
  have hK : 0 < K := div_pos (by positivity) hden
  have h_step_6287 : o ^ 2 = 8 * (S * K) + 4 * (aux_sym_5734 * K) + K := by
    have : K * (8 * S + 4 * aux_sym_5734 + 1) = o ^ 2 := div_mul_cancel₀ _ hden.ne'
    rw [← this]; ring
  have hS : aux_sym_5734 + |h_step_29037.aux_sym_181| + 2 * o ≤ S := by
    have := aux_sym_6440.aux_le_lem_4862 (aux_eq_lem_4943 w.A) h_step_29037
    linarith
  have hS' : sc.G ^ 4 + 2 * o ≤ S := by linarith [aux_sym_6881 h_step_29037]
  have h_step_10213 : aux_sym_5734 ≤ sc.T * sc.G ^ 7 := by
    have h1 : D'.aux_sym_5734 ≤ (k + 1) * R := by
      unfold aux_sym_10033.AuxStruct29.aux_sym_5734
      calc ∑ u, D'.R u ≤ ∑ _u : Fin (k + 1), R := Finset.sum_le_sum fun u _ => by rw [h_step_55488]; exact (h_step_3064 u).le
        _ = (k + 1) * R := by simp
    have h2 : aux_sym_5734 ≤ ((k : ℝ) + 1) * R := by rw [h_step_42841]; exact_mod_cast h1
    exact h2.trans (mul_le_mul (by linarith) h_step_2433 (Nat.cast_nonneg _) (by linarith))
  have h_step_50579 : 0 ≤ ∑ u, w.d.D (D'.z u) := Finset.sum_nonneg fun u _ => AuxNs273.aux_sym_3481 w.d (hfin u)
  have h_step_49687 : ∑ u, w.d.D (D'.z u) ≤ (2 * k + 2) * (σ' * sc.G ^ 20) := by
    rw [Fin.sum_univ_castSucc]
    refine AuxNs1074.aux_le_lem_1854 (by linarith) (by positivity) (by positivity) h_step_15226 ?_ ?_
    · calc ∑ u : Fin k, w.d.D (D'.z u.castSucc) ≤ ∑ _u : Fin k, (σ' : ℝ) * sc.G ^ 20 :=
            Finset.sum_le_sum fun u _ => by have := h_step_1647 u.castSucc; simpa [aux_sym_7758, AuxStruct50] using this
        _ = k * (σ' * sc.G ^ 20) := by simp
    · have := h_step_1647 (Fin.last k); simpa [aux_sym_7758, AuxStruct50, h_step_21306] using this
  have h_step_24673 : 0 < sc.ω.Λ := sc.ω.fld_258
  have h_step_45126 : o + ((k : ℝ) + 2) ^ 2 * Real.log (2 * H) / sc.ω.Λ ≤
      (sc.T ^ (c₁ + 10))⁻¹ + (sc.T + 1) ^ 2 * (1 + sc.T) / sc.ω.Λ :=
    AuxNs1074.aux_le_lem_8075 (by linarith) (by linarith) h_step_3149 h_step_45554 h_step_24673
  have hε := LogNs6.lt_of_log_lem_5 (o := o) (T := sc.T) (G := sc.G) (σ' := σ') (k := 2 * k + 2) (aux_sym_5734 := aux_sym_5734)
    (NF := aux_sym_2804 h_step_29037) (S := S) (K := K) (Λ := sc.ω.Λ) (h_step_46820 := ∑ u, w.d.D (D'.z u)) (aux_decl_977 := AuxNs4.aux_decl_977 w D' sc.T)
    (aux_sym_3413 := AuxNs4.logSumDef_20 w D' sc.T) c₁ c hT h_step_41943 h_step_25584 (by positivity) h_step_36102 h_step_16635 h_step_47087 h_step_10213 (aux_sym_6881 _) h_step_29733
    rfl rfl h_step_50579 h_step_49687 rfl rfl (by omega) hΛ h_step_45126
  have h_step_30417 := AuxNs3369.le_of_zmod_log_lem w sc.ω D' (MeasureZmodNs78.aux_decl_114 ν v) hg' hfin h_step_31351 s hs' (h_step_39491 _ h_step_53213) h_step_50446 hyA h_step_6475
    hS hS' hK h_step_50292 hε
  rw [← h_step_42841, ← h_step_51252] at h_step_30417
  clear_value K S aux_sym_5734
  have hr : √(4 * aux_sym_5734 * K) ≤ o := by
    apply aux_sym_1836 _ _ h_step_6475.le
    have : 0 ≤ S * K := by positivity
    linarith [hK.le]
  have he₀ : 2 * (o + 4 * o) + √(8 * S * K) ≤ 11 * o := by
    have : √(8 * S * K) ≤ o := by
      apply aux_sym_1836 _ _ h_step_6475.le
      have : 0 ≤ aux_sym_5734 * K := by positivity
      linarith [hK.le]
    linarith
  have hdist : dist (D.aux_sym_228.aux_sym_347 ((s : ℚ), 1)) h_step_29037 ≤ k * (3 * (σ' * o) + 10) + (3 * (lo * g₄) + 10) := by
    have h := h_step_23817 ((s : ℚ), 1) hp0
    rw [Fin.sum_univ_castSucc] at h
    simp [aux_sym_7758, h_step_2333, h_step_21306] at h
    exact h.trans (le_of_eq (by ring))
  have hI : aux_sym_6129 h_step_29037 y - (k * (3 * (σ' * o) + 10) + (3 * (lo * g₄) + 10)) * aux_sym_2804 y ≤ aux_sym_6129 (D.aux_sym_228.aux_sym_347 ((s : ℚ), 1)) y := by
    have h1 := aux_le_lem_3977 y (D.aux_sym_228.aux_sym_347 ((s : ℚ), 1)) h_step_29037
    rw [aux_sym_876 y, aux_sym_876 y] at h1
    have h2 := (abs_le.mp h1).1
    have h3 := mul_le_mul_of_nonneg_left hdist (aux_sym_6881 y)
    linarith
  have h_step_26588 := AuxNs5719.aux_le_lem_9373 (k := k) (σ' := σ') (Y := aux_sym_2804 y) (aux_sym_5393 := aux_sym_5393) (aux_sym_7894 := aux_sym_7894) (h_step_48203 := h_step_48203)
    (aux_sym_2679 := numberFieldPolyFinrankDef_5) (NF := aux_sym_2804 h_step_29037) (o := o) (ε := (sc.T ^ c₁)⁻¹) (T := sc.T) (M := Fintype.card σ) (Θ := Θ) (c := c)
    (Pl := Fintype.card Pl) (lo := lo) (hi := hi) (ϖ := √(10 * Real.log aux_sym_8064 / aux_sym_8064))
    (q := √(Fintype.card σ : ℝ) * Θ * √(10 * Real.log aux_sym_8064 / aux_sym_8064)) (g := g₄) (AuxNs4330 := nnrealSumDef_5 sc.n st)
    (Dg := nnrealSumDef_3 e sc.n st - lo * nnrealSumDef_16 e sc.n st) (I := aux_sym_6129 (D.aux_sym_228.aux_sym_347 ((s : ℚ), 1)) y) (I' := aux_sym_6129 h_step_29037 y)
    (r := √(4 * aux_sym_5734 * K)) (e₀ := 2 * (o + 4 * o) + √(8 * S * K))
    aux_sym_9068 h_step_6650 h_step_25584 hT h_step_6475.le h_step_6791 h_step_9320 (aux_sym_6881 _) h_step_48604 h_step_39760 (Real.sqrt_nonneg _) h_step_35106 (Real.sqrt_nonneg _) h_step_30511
    (Real.sqrt_nonneg _) h_step_25263 (h_step_49023.imp id fun h => ⟨h.1, h.2.1⟩) h_step_39114 (Nat.cast_nonneg _) hPl
    (by exact_mod_cast (by omega : 200 ≤ c)) h_step_47700 h_step_11548 hlh h_step_50557 rfl hg0 h_step_46016 (aux_sym_6881 _) hNF (Real.sqrt_nonneg _) hr
    (by positivity) he₀ (by ring_nf; ring_nf at h_step_30417; linarith) hI
  linarith

end aux_sym_10207.AuxNs124.AuxNs1530
