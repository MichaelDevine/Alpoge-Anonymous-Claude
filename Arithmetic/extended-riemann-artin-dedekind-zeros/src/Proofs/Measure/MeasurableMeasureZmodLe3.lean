module

public import Proofs.Measure.MeasurableMeasureIntegral92
public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureZmodFilter37
public import Proofs.Measure.MeasurableMeasureMatrixEq4
public import Proofs.Measure.MeasureMatrixSubgroupMem2
public import Proofs.Measure.MeasurableMeasureIntegrable85
public import Proofs.Measure.MeasurableMeasureZmod25
public import Proofs.General.LogLt4
public import Proofs.ZMod.ZmodFinsetSum
public import Proofs.Measure.MeasureZmodPrime96
public import Proofs.Measure.MeasureLogFinsetEq2
public import Proofs.Measure.MeasureFilterContinuousEq3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.AuxNs1257

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

namespace MeasurableMeasureNs48

theorem dist_sum_le_lem_4 {X σ : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] (u v : σ → X) (l : List σ) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤ (l.map fun k => dist (u k) (v k)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_lem_19 _ _ _ _).trans (add_le_add le_rfl ih)

theorem dist_le_lem_145 {X σ : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] (s : Finset σ) (u v : σ → X) :
    dist (aux_sym_4518 s u) (aux_sym_4518 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold aux_sym_4518
  rw [← Finset.sum_map_toList]
  exact dist_sum_le_lem_4 u v s.toList

theorem aux_le_lem_8408 {A B : aux_sym_1797 → Prop} (h : ∀ o, A o → B o) : aux_sym_4249.aux_sym_1256.aux_sym_297 A ≤ aux_sym_4249.aux_sym_1256.aux_sym_297 B := by
  unfold aux_sym_4249.aux_sym_1256.aux_sym_297
  exact measureReal_mono (fun o ho => h o ho)

theorem aux_le_lem_9602 (A B : aux_sym_1797 → Prop) :
    aux_sym_4249.aux_sym_1256.aux_sym_297 (fun o => A o ∨ B o) ≤ aux_sym_4249.aux_sym_1256.aux_sym_297 A + aux_sym_4249.aux_sym_1256.aux_sym_297 B := by
  unfold aux_sym_4249.aux_sym_1256.aux_sym_297
  rw [Set.ofPred_or]
  exact measureReal_union_le _ _

theorem nnreal_indicator_of_measurable_lem_4 {r n : ℕ} {𝒥 : Set ℝ} (h_step_6528 : MeasurableSet 𝒥) (hrn : r ≤ n) (t : ℝ≥0) :
    auxDef_3059 n (t • auxDef_280 r r (𝒥.indicator fun _ => (1 : ℝ≥0))) := fun i => by
  rw [aux_sym_10207.AuxNs4908.nnreal_eq_lem_80]
  refine aux_sym_9833.MeasurableMeasureNs101.of_nnreal_lem_244 (aux_sym_9833.Cone.aux_lem_15404 (measurable_const.indicator h_step_6528) ⟨1, fun μ => ?_⟩ hrn) _
  by_cases h : μ ∈ 𝒥
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

theorem le_of_zmod_lem_69 {l N : ℕ} [NeZero N] {Z₁ Z₂ : aux_sym_1797 → Fin l → ZMod N} (h₁ : Loc Z₁) (h₂ : Loc Z₂) {q : ℝ}
    (hq : aux_sym_4249.aux_sym_1256.aux_sym_297 (fun o => Z₁ o ≠ Z₂ o) ≤ q) (aux_sym_5010 : q ≤ 1 / 2) :
    aux_sym_4249.aux_sym_1256.H (fun o => Z₁ o - Z₂ o) ≤ 3 * √q + q * ((l : ℝ) * Real.log N) := by
  have hL : Loc (fun o => Z₁ o - Z₂ o) :=
    (h₁.aux_sym_352 h₂).comp (fun x : (Fin l → ZMod N) × (Fin l → ZMod N) => x.1 - x.2)
  have hF := aux_sym_4249.aux_sym_1256.log_card_le_lem_33 hL 0
  have hp : aux_sym_4249.aux_sym_1256.aux_sym_297 (fun o => Z₁ o - Z₂ o ≠ 0) = aux_sym_4249.aux_sym_1256.aux_sym_297 (fun o => Z₁ o ≠ Z₂ o) :=
    aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_eq_lem_4678 fun o => by rw [Ne, sub_eq_zero]
  have hp0 : 0 ≤ aux_sym_4249.aux_sym_1256.aux_sym_297 (fun o => Z₁ o ≠ Z₂ o) := aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_sym_9130 _
  have hcard : Real.log (Fintype.card (Fin l → ZMod N)) = (l : ℝ) * Real.log N := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  have aux_sym_5417 : 0 ≤ (l : ℝ) * Real.log N := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg N)
  have h_step_24100 : Real.binEntropy (aux_sym_4249.aux_sym_1256.aux_sym_297 (fun o => Z₁ o ≠ Z₂ o)) ≤ 3 * √q :=
    (aux_sym_9833.aux_le_lem_1358 hp0 (hq.trans aux_sym_5010)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hq) (by norm_num))
  rw [hp, hcard] at hF
  exact hF.trans (add_le_add h_step_24100 (mul_le_mul_of_nonneg_right hq aux_sym_5417))

theorem le_of_zmod_lem_62 {κ m N : ℕ} {τ₁ τ₂ : ℝ} {R E₁ E₂ : AuxStruct196 κ m → aux_sym_1797 → ZMod N}
    (h₁ : ∀ α, aux_sym_4249.aux_sym_1256.aux_sym_297 (fun o => E₁ α o ≠ R α o) ≤ τ₁)
    (h₂ : ∀ α, aux_sym_4249.aux_sym_1256.aux_sym_297 (fun o => E₂ α o ≠ R α o) ≤ τ₂) (k : Fin κ) :
    aux_sym_4249.aux_sym_1256.aux_sym_297 (fun o => (fun l : Fin (m + 1) => E₁ (k, l) o) ≠ fun l => E₂ (k, l) o) ≤
      ((m : ℝ) + 1) * (τ₁ + τ₂) := by
  have himp : ∀ o, ((fun l : Fin (m + 1) => E₁ (k, l) o) ≠ fun l => E₂ (k, l) o) →
      ∃ l ∈ (Finset.univ : Finset (Fin (m + 1))), (E₁ (k, l) o ≠ R (k, l) o ∨ E₂ (k, l) o ≠ R (k, l) o) := by
    intro o h
    by_contra hc
    push Not at hc
    exact h (funext fun l => (hc l (Finset.mem_univ l)).1.trans (hc l (Finset.mem_univ l)).2.symm)
  calc _ ≤ _ := aux_le_lem_8408 himp
    _ ≤ ∑ l ∈ (Finset.univ : Finset (Fin (m + 1))),
          aux_sym_4249.aux_sym_1256.aux_sym_297 (fun o => E₁ (k, l) o ≠ R (k, l) o ∨ E₂ (k, l) o ≠ R (k, l) o) :=
      aux_sym_9833.sum_le_lem_174 _ _
    _ ≤ ∑ _l ∈ (Finset.univ : Finset (Fin (m + 1))), (τ₁ + τ₂) :=
      Finset.sum_le_sum fun l _ => (aux_le_lem_9602 _ _).trans (add_le_add (h₁ (k, l)) (h₂ (k, l)))
    _ = ((m : ℝ) + 1) * (τ₁ + τ₂) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

end MeasurableMeasureNs48

theorem measurable_zmod_le_lem_4 : ∃ c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (Θ : ℝ), 100 ≤ Θ → Θ ^ c ≤ sc.T → aux_sym_7357.auxDef_12108 sc →
    ∀ κ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)), (m : ℝ) * Real.log (P : ℕ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ (ϖ : ℝ≥0), 0 < ϖ → ∀ 𝒥 : Set ℝ, MeasurableSet 𝒥 →
    ∀ (τ₁ τ₂ : ℝ), τ₁ ≤ sc.T⁻¹ ^ 80 → τ₂ ≤ sc.T⁻¹ ^ 80 →
    ∀ (V : AuxStruct196 κ m → aux_sym_1797 → ℤ) (E₁ E₂ : AuxStruct196 κ m → aux_sym_1797 → ZMod ((P : ℕ) ^ m)), AuxNs1163 τ₁ E₁ V → AuxNs1163 τ₂ E₂ V →
      dist (ϖ⁻¹ • zmodNnrealFinsetDef_6 (w.sys P h7) (5 * ϖ) 𝒥 (fun o (k : Fin κ) (i : Fin (m + 1)) => E₁ (k, i) o))
        (ϖ⁻¹ • zmodNnrealFinsetDef_6 (w.sys P h7) (5 * ϖ) 𝒥 (fun o (k : Fin κ) (i : Fin (m + 1)) => E₂ (k, i) o)) ≤
          aux_sym_7357.aux_decl_302 sc 4 / 2 := by
  refine ⟨1, ?_⟩
  intro w sc Θ h_step_41972 aux_sym_7601 aux_sym_9897 κ m _hm h_step_22233 h_step_14765 P h7 h_step_44034 ϖ hϖ 𝒥 h_step_6528 τ₁ τ₂ hτ₁ hτ₂ V E₁ E₂ h_step_20940 h_step_26162
  obtain ⟨h_step_962, -, -⟩ := aux_sym_9897
  have h_step_49552 : (100 : ℝ) ≤ sc.T :=
    le_trans ((show (100 : ℝ) ≤ 10 ^ 2 by norm_num).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))) h_step_962
  clear h_step_962
  have aux_sym_4786 : 0 < sc.T := by linarith
  have h_step_29171 : Θ ≤ sc.T := by simpa using aux_sym_7601
  have h_step_25893 : (m : ℝ) ≤ sc.T := h_step_22233.trans h_step_29171
  have h_step_30688 : (κ : ℝ) ≤ sc.T := h_step_14765.trans h_step_29171
  have hrp : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_step_660 : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have h_step_23570 : (m : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T := h_step_44034.trans hrp
  have h_step_1806 : sc.T⁻¹ ≤ aux_sym_10207.aux_sym_7357.aux_decl_302 sc 4 := by
    unfold aux_sym_10207.aux_sym_7357.aux_decl_302
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  set u : ℝ := sc.T⁻¹ with hu
  have hu0 : 0 < u := inv_pos.mpr aux_sym_4786
  have h_step_73 : sc.T * u = 1 := mul_inv_cancel₀ aux_sym_4786.ne'
  have hu1 : u ≤ 1 / 100 := by nlinarith
  have hq : ∀ k : Fin κ, aux_sym_4249.aux_sym_1256.aux_sym_297 (fun o => (fun l : Fin (m + 1) => E₁ (k, l) o) ≠ fun l => E₂ (k, l) o) ≤
      4 * u ^ 79 := by
    intro k
    refine (MeasurableMeasureNs48.le_of_zmod_lem_62 h_step_20940.2 h_step_26162.2 k).trans ?_
    calc ((m : ℝ) + 1) * (τ₁ + τ₂) ≤ ((m : ℝ) + 1) * (2 * u ^ 80) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (2 * sc.T) * (2 * u ^ 80) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 4 * u ^ 79 := by linear_combination (4 * u ^ 79) * h_step_73
  have hH : ∀ k : Fin κ,
      √(aux_sym_4249.aux_sym_1256.H fun o => (fun l : Fin (m + 1) => E₁ (k, l) o) - fun l => E₂ (k, l) o) ≤ u ^ 19 := by
    intro k
    have hU₁ := aux_sym_10207.MeasureMatrixNs7.of_zmod_lem_27 P m h_step_20940.1 k
    have hU₂ := aux_sym_10207.MeasureMatrixNs7.of_zmod_lem_27 P m h_step_26162.1 k
    have h_step_41840 : u ^ 79 ≤ u := pow_le_of_le_one hu0.le (by linarith) (by norm_num)
    have h1 := MeasurableMeasureNs48.le_of_zmod_lem_69 hU₁.1 hU₂.1 (hq k) (by linarith)
    have s1 : √(4 * u ^ 79) ≤ 2 * u ^ 39 := by
      rw [show (2 : ℝ) * u ^ 39 = √((2 * u ^ 39) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      apply Real.sqrt_le_sqrt
      have : u ^ 79 ≤ u ^ 78 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
      calc 4 * u ^ 79 ≤ 4 * u ^ 78 := by linarith
        _ = (2 * u ^ 39) ^ 2 := by ring
    have h2 : 4 * u ^ 79 * (((m + 1 : ℕ) : ℝ) * Real.log (((P : ℕ) ^ m : ℕ) : ℝ)) ≤ 8 * u ^ 77 := by
      rw [Nat.cast_pow, Real.log_pow]
      push_cast
      calc 4 * u ^ 79 * (((m : ℝ) + 1) * ((m : ℝ) * Real.log ((P : ℕ) : ℝ)))
          ≤ 4 * u ^ 79 * ((2 * sc.T) * sc.T) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) h_step_23570 (mul_nonneg (Nat.cast_nonneg _) h_step_660)
              (by linarith)) (by positivity)
        _ = 8 * u ^ 77 := by linear_combination (8 * u ^ 77 * (sc.T * u + 1)) * h_step_73
    have h_step_48044 : u ^ 39 ≤ u ^ 38 / 100 := by
      have : u ^ 39 = u ^ 38 * u := pow_succ u 38
      rw [this]
      nlinarith [pow_pos hu0 38]
    have h_step_33438 : u ^ 77 ≤ u ^ 39 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    have h_step_6652 := h1.trans (add_le_add le_rfl h2)
    have h_step_43011 : aux_sym_4249.aux_sym_1256.H (fun o => (fun l : Fin (m + 1) => E₁ (k, l) o) - fun l => E₂ (k, l) o) ≤
        (u ^ 19) ^ 2 := by
      have : (u ^ 19) ^ 2 = u ^ 38 := by ring
      rw [this]
      refine h_step_6652.trans ?_
      linarith [s1, h_step_48044, h_step_33438, pow_pos hu0 38]
    calc _ ≤ √((u ^ 19) ^ 2) := Real.sqrt_le_sqrt h_step_43011
      _ = u ^ 19 := Real.sqrt_sq (by positivity)
  have aux_sym_8854 : ∀ v : Fin 3, aux_sym_10207.Filter.aux_decl_274 v ≤ 1 := by
    intro v
    fin_cases v <;> norm_num [aux_sym_10207.Filter.aux_decl_274, aux_sym_10207.Filter.A]
  have ht : ∀ v : Fin 3, 5 * ϖ * (aux_sym_10207.Filter.aux_decl_274 v).toNNReal ≤ 5 * ϖ := fun v =>
    mul_le_of_le_one_right (by positivity) (Real.toNNReal_le_one.mpr (aux_sym_8854 v))
  have h_step_2350 : ∀ t : ℝ≥0, t ≤ 5 * ϖ → ∀ (i : Fin (m + 1)) (μ : ℝ),
      (t • auxDef_280 m m (𝒥.indicator fun _ => (1 : ℝ≥0))) i 0 μ ≤ 5 * ϖ * m := by
    intro t ht' i μ
    have hγ : 𝒥.indicator (fun _ => (1 : ℝ≥0)) μ ≤ 1 := by
      by_cases h : μ ∈ 𝒥
      · simp [Set.indicator_of_mem h]
      · simp [Set.indicator_of_notMem h]
    have hmi : ((m - (i : ℕ) : ℕ) : ℝ≥0) ≤ m := by exact_mod_cast Nat.sub_le _ _
    have hb : aux_sym_9833.Cone.auxDef_5939 m (𝒥.indicator fun _ => (1 : ℝ≥0)) 0 μ ≤ 1 := by
      simp only [aux_sym_9833.Cone.auxDef_5939]
      split_ifs
      · exact hγ
      · simp
    rw [aux_sym_10207.AuxNs4908.nnreal_eq_lem_80]
    calc ((t * ((m - (i : ℕ) : ℕ) : ℝ≥0)) • aux_sym_9833.Cone.auxDef_5939 m (𝒥.indicator fun _ => (1 : ℝ≥0))) 0 μ
        = (t * ((m - (i : ℕ) : ℕ) : ℝ≥0)) * aux_sym_9833.Cone.auxDef_5939 m (𝒥.indicator fun _ => (1 : ℝ≥0)) 0 μ := rfl
      _ ≤ (5 * ϖ) * m * 1 := by gcongr
      _ = 5 * ϖ * m := mul_one _
  have aux_sym_4271 : ((aux_sym_10207.Filter.zmodFinsetDef_21 (P : ℕ)).card : ℝ) ≤ 3 := by
    have : (aux_sym_10207.Filter.zmodFinsetDef_21 (P : ℕ)).card ≤ 3 := by
      classical
      unfold aux_sym_10207.Filter.zmodFinsetDef_21
      calc _ ≤ (Finset.univ : Finset (Fin 3)).card := by convert Finset.card_image_le
        _ = 3 := by simp
    exact_mod_cast this
  have key : dist (zmodNnrealFinsetDef_6 (w.sys P h7) (5 * ϖ) 𝒥 (fun o (k : Fin κ) (i : Fin (m + 1)) => E₁ (k, i) o))
      (zmodNnrealFinsetDef_6 (w.sys P h7) (5 * ϖ) 𝒥 (fun o (k : Fin κ) (i : Fin (m + 1)) => E₂ (k, i) o)) ≤
        3 * ((κ : ℝ) * (4 * ((5 * ϖ * m : ℝ≥0) : ℝ) * u ^ 19)) := by
    have hc : 0 ≤ (κ : ℝ) * (4 * ((5 * ϖ * m : ℝ≥0) : ℝ) * u ^ 19) := by positivity
    unfold zmodNnrealFinsetDef_6
    refine (aux_sym_2444.dist_sum_le_of_zmod_lem_7 _ _ _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ ((κ : ℝ) * (4 * ((5 * ϖ * m : ℝ≥0) : ℝ) * u ^ 19))
      fun x _ => ?_).trans ?_
    · refine (MeasurableMeasureNs48.dist_le_lem_145 _ _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ (4 * ((5 * ϖ * m : ℝ≥0) : ℝ) * u ^ 19) fun k _ => ?_).trans ?_
      · refine (aux_sym_10207.MeasureMatrixNs7.dist_le_of_zmod_nnreal_lem_9 P h7 m (MeasurableMeasureNs48.nnreal_indicator_of_measurable_lem_4 h_step_6528 le_rfl _)
          (fun i μ _ => h_step_2350 _ (ht _) i μ) _ (aux_sym_10207.MeasureMatrixNs7.of_zmod_lem_27 P m h_step_20940.1 k)
          (aux_sym_10207.MeasureMatrixNs7.of_zmod_lem_27 P m h_step_26162.1 k)).trans ?_
        exact mul_le_mul_of_nonneg_left (hH k) (by positivity)
      · simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, le_refl]
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right aux_sym_4271 hc
  have h_step_47700 : (ϖ : ℝ) ≠ 0 := by exact_mod_cast hϖ.ne'
  have aux_sym_1515 : ((ϖ⁻¹ : ℝ≥0) : ℝ) * (3 * ((κ : ℝ) * (4 * ((5 * ϖ * m : ℝ≥0) : ℝ) * u ^ 19))) =
      60 * (κ : ℝ) * m * u ^ 19 := by
    push_cast
    rw [show (ϖ : ℝ)⁻¹ * (3 * ((κ : ℝ) * (4 * (5 * (ϖ : ℝ) * m) * u ^ 19))) =
      ((ϖ : ℝ)⁻¹ * ϖ) * (60 * (κ : ℝ) * m * u ^ 19) by ring, inv_mul_cancel₀ h_step_47700, one_mul]
  have h_step_10082 : 60 * (κ : ℝ) * m * u ^ 19 ≤ 60 * u ^ 17 := by
    have aux_sym_9143 : (κ : ℝ) * m ≤ sc.T * sc.T := mul_le_mul h_step_30688 h_step_25893 (by positivity) (by linarith)
    calc 60 * (κ : ℝ) * m * u ^ 19 = 60 * ((κ : ℝ) * m) * u ^ 19 := by ring
      _ ≤ 60 * (sc.T * sc.T) * u ^ 19 := by gcongr
      _ = 60 * u ^ 17 := by linear_combination (60 * u ^ 17 * (sc.T * u + 1)) * h_step_73
  have h_step_37835 : 60 * u ^ 17 ≤ u / 2 := by
    have h_step_17156 : u ^ 16 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    have h2 : u ^ 2 ≤ 1 / 10000 := by nlinarith
    calc 60 * u ^ 17 = 60 * (u * u ^ 16) := by ring
      _ ≤ 60 * (u * u ^ 2) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_step_17156 hu0.le) (by norm_num)
      _ ≤ 60 * (u * (1 / 10000)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hu0.le) (by norm_num)
      _ ≤ u / 2 := by linarith
  rw [aux_sym_4249.aux_sym_10020.dist_eq_of_nnreal_lem]
  calc ((ϖ⁻¹ : ℝ≥0) : ℝ) * dist _ _ ≤ ((ϖ⁻¹ : ℝ≥0) : ℝ) * (3 * ((κ : ℝ) * (4 * ((5 * ϖ * m : ℝ≥0) : ℝ) * u ^ 19))) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = 60 * (κ : ℝ) * m * u ^ 19 := aux_sym_1515
    _ ≤ 60 * u ^ 17 := h_step_10082
    _ ≤ u / 2 := h_step_37835
    _ ≤ aux_sym_7357.aux_decl_302 sc 4 / 2 := by linarith

end aux_sym_10207.Filter.AuxNs1257
