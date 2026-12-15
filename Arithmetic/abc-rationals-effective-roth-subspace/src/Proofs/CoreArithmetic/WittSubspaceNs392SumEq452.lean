import Proofs.CoreArithmetic.WittSubspaceNs392MatrixLinearNs108

open scoped ENNReal

namespace Arithmetic2.WittSubspaceNs392

private theorem sum_eq_lem_452 (r : ℕ → Prop) [DecidablePred r] (n : ℕ)
    (a : ℝ≥0∞) (hr : ∀ c, r c ↔ c < n) : ∑' c, (if r c then a else 0) = n * a := by
  simp only [hr]
  rw [tsum_eq_sum (s := Finset.range n) fun c hc => by simp_all,
    Finset.sum_ite_of_true fun c hc => Finset.mem_range.mp hc]
  simp [nsmul_eq_mul]

private theorem sum_eq_lem_512 {γ : Type*} (r : γ → Prop) [DecidablePred r]
    (F : γ → ℝ≥0∞) : ∑' x : {x // r x}, F x.1 = ∑' x, if r x then F x else 0 :=
  (tsum_subtype {x | r x} F).trans (tsum_congr fun x => by simp [Set.indicator_apply])

private theorem core_arithmetic_prop_of_sum_lem_132 {β γ : Type*} (f : β → ℝ≥0∞) (g : γ → ℝ≥0∞) :
    (∑' a, f a) * ∑' b, g b = ∑' matrixLinearDef_184 : β × γ, f matrixLinearDef_184.1 * g matrixLinearDef_184.2 := by
  rw [← ENNReal.tsum_mul_right]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← ENNReal.tsum_prod]

private theorem sum_eq_lem_440 {ι β : Type*} (r : ι × β → Prop)
    [DecidablePred r] (w : β → ℝ≥0∞) :
    ∑' x : {x : ι × β × β // r (x.1, x.2.1)}, w x.1.2.1 * w x.1.2.2 =
      (∑' z : ι × β, if r z then w z.2 else 0) * ∑' b, w b := by
  rw [sum_eq_lem_512 (fun x : ι × β × β => r (x.1, x.2.1)) fun x => w x.2.1 * w x.2.2,
    core_arithmetic_prop_of_sum_lem_132,
    ← (Equiv.prodAssoc ι β β).symm.tsum_eq]
  refine tsum_congr fun x => ?_
  simp only [Equiv.prodAssoc_symm_apply]
  split_ifs <;> simp

private theorem sum_lt_lem_32 {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞) (X : ℕ) :
    ∑' z : ℕ × β, (if z.1 + u z.2 < X then w z.2 else 0) =
      ∑' a, ((X - u a : ℕ) : ℝ≥0∞) * w a := by
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  exact tsum_congr fun a => sum_eq_lem_452 _ (X - u a) (w a) fun c => by
    dsimp only; omega

private theorem core_arithmetic_prop_of_sum_lem_18 {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞) (X : ℕ) :
    ∑' x : {x : ℕ × β × β // x.1 + u x.2.1 + u x.2.2 ≤ X}, w x.1.2.1 * w x.1.2.2 =
      ∑' matrixLinearDef_184 : β × β, ((X + 1 - (u matrixLinearDef_184.1 + u matrixLinearDef_184.2) : ℕ) : ℝ≥0∞) * (w matrixLinearDef_184.1 * w matrixLinearDef_184.2) := by
  rw [sum_eq_lem_512 (fun x : ℕ × β × β => x.1 + u x.2.1 + u x.2.2 ≤ X)
    fun x => w x.2.1 * w x.2.2]
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  exact tsum_congr fun matrixLinearDef_184 =>
    sum_eq_lem_452 _ (X + 1 - (u matrixLinearDef_184.1 + u matrixLinearDef_184.2)) (w matrixLinearDef_184.1 * w matrixLinearDef_184.2) fun c => by
      dsimp only; omega

private theorem core_arithmetic_lt_of_sum_lem_10 {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞) (Y V : ℕ) :
    ∑' x : ℕ × ℕ × β, (if Y + (x.1 + 1) * (V + x.2.1) < u x.2.2 then w x.2.2 else 0) =
      ∑' a, ((u a - (Y + V) : ℕ) : ℝ≥0∞) * w a +
        ∑' z : (ℕ × ℕ) × β, (if Y + (z.1.1 + 2) * (V + z.1.2) < u z.2 then w z.2 else 0) := by
  rw [ENNReal.tsum_prod', tsum_eq_zero_add' ENNReal.summable]
  congr 1
  · rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
    exact tsum_congr fun a =>
      sum_eq_lem_452 _ (u a - (Y + V)) (w a) fun s => by dsimp only; omega
  · rw [ENNReal.tsum_prod', ENNReal.tsum_prod']
    refine tsum_congr fun e => ?_
    rw [ENNReal.tsum_prod']

private theorem sum_le_lem_686 {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞)
    (X Y V : ℕ) (hX : Y + V = X) (R : ℝ≥0∞)
    (h_step_hyp_59630 : ∑' x : ℕ × ℕ × β, (if Y + (x.1 + 1) * (V + x.2.1) < u x.2.2 then w x.2.2 else 0) ≤
      R * ∑' a, w a) :
    ∑' a, ((X - u a : ℕ) : ℝ≥0∞) * w a + ∑' a, (u a : ℝ≥0∞) * w a +
        ∑' z : (ℕ × ℕ) × β, (if Y + (z.1.1 + 2) * (V + z.1.2) < u z.2 then w z.2 else 0) ≤
      (X + R) * ∑' a, w a := by
  subst hX
  have h_step_hyp_43502 : ∑' a, ((Y + V - u a : ℕ) : ℝ≥0∞) * w a + ∑' a, (u a : ℝ≥0∞) * w a =
      ((Y + V : ℕ) : ℝ≥0∞) * ∑' a, w a + ∑' a, ((u a - (Y + V) : ℕ) : ℝ≥0∞) * w a := by
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
    refine tsum_congr fun a => ?_
    rw [← add_mul, ← add_mul]
    congr 1
    exact_mod_cast (show Y + V - u a + u a = Y + V + (u a - (Y + V)) by omega)
  rw [h_step_hyp_43502, add_assoc, add_mul, ← core_arithmetic_lt_of_sum_lem_10]
  gcongr

private theorem sum_prop_lem_46 {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞) (M : ℕ) :
    ((M + 1 : ℕ) : ℝ≥0∞) * ((∑' a, w a) * ∑' a, w a) ≤
      ∑' matrixLinearDef_184 : β × β, ((M + 1 - (u matrixLinearDef_184.1 + u matrixLinearDef_184.2) : ℕ) : ℝ≥0∞) * (w matrixLinearDef_184.1 * w matrixLinearDef_184.2) +
        ((∑' a, (u a : ℝ≥0∞) * w a) * ∑' a, w a + (∑' a, w a) * ∑' a, (u a : ℝ≥0∞) * w a) := by
  rw [core_arithmetic_prop_of_sum_lem_132 w w, core_arithmetic_prop_of_sum_lem_132, core_arithmetic_prop_of_sum_lem_132,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun matrixLinearDef_184 => ?_
  have h_card_hyp_132 : ((M + 1 : ℕ) : ℝ≥0∞) ≤
      ((M + 1 - (u matrixLinearDef_184.1 + u matrixLinearDef_184.2) : ℕ) : ℝ≥0∞) + u matrixLinearDef_184.1 + u matrixLinearDef_184.2 := by
    exact_mod_cast (le_tsub_add.trans (add_assoc _ _ _).symm.le)
  calc _ ≤ (((M + 1 - (u matrixLinearDef_184.1 + u matrixLinearDef_184.2) : ℕ) : ℝ≥0∞) + u matrixLinearDef_184.1 + u matrixLinearDef_184.2) * (w matrixLinearDef_184.1 * w matrixLinearDef_184.2) := by
        gcongr
    _ = _ := by ring

private theorem exp_le_lem_122 (m D i : ℕ) {T : ℝ} (hT : 0 < T) : 0 ≤ logExpDef_8 m D i T := by
  unfold logExpDef_8
  have matrix_linear_eq_lem_5150 : Real.exp (-(i : ℝ) / T) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by simp) hT.le)
  have diff_on_diff_exists_lem_8 : Real.log (1 - Real.exp (-(i : ℝ) / T)) ≤ 0 :=
    Real.log_nonpos (by linarith) (by linarith [Real.exp_pos (-(i : ℝ) / T)])
  have hneg : 0 ≤ -T * Real.log (1 - Real.exp (-(i : ℝ) / T)) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) diff_on_diff_exists_lem_8
  exact mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
    (add_nonneg hneg (by positivity))

private theorem core_arithmetic_le_lem_5382 {q p m D i N : ℕ} {T μ : ℝ} (hq : 2 ≤ q) (hT : 0 < T) (hμ0 : 0 ≤ μ)
    (hμ : (p : ℝ) ^ m * (T * (harmonic m : ℝ) - 2) ≤ μ) (h_card_lt_hyp : ConvexMeasureNs326 q m D i N T) :
    (q : ℝ≥0∞) * (((D + i) * p ^ m : ℕ) + ENNReal.ofReal ((p : ℝ) ^ m * logExpDef_8 m D i T)) ≤
      ((N * p ^ m : ℕ) : ℝ≥0∞) + ((q - 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal μ := by
  unfold ConvexMeasureNs326 at h_card_lt_hyp
  have hpc := exp_le_lem_122 m D i hT
  have h_eq_hyp_6764 : (q : ℝ) * ((((D + i) * p ^ m : ℕ) : ℝ) + (p : ℝ) ^ m * logExpDef_8 m D i T) ≤
      ((N * p ^ m : ℕ) : ℝ) + ((q - 2 : ℕ) : ℝ) * μ := by
    have norm_le_lem_540 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have h1 := mul_le_mul_of_nonneg_right h_card_lt_hyp (pow_nonneg (Nat.cast_nonneg p) m)
    have h2 := mul_le_mul_of_nonneg_left hμ (sub_nonneg.mpr norm_le_lem_540)
    rw [Nat.cast_sub hq]
    push_cast
    linarith
  calc _ = ENNReal.ofReal
        ((q : ℝ) * ((((D + i) * p ^ m : ℕ) : ℝ) + (p : ℝ) ^ m * logExpDef_8 m D i T)) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg q),
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (((N * p ^ m : ℕ) : ℝ) + ((q - 2 : ℕ) : ℝ) * μ) :=
        ENNReal.ofReal_le_ofReal h_eq_hyp_6764
    _ = _ := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

private theorem core_arithmetic_lt_lem_744 {q M : ℕ} {A B K k X R U Z : ℝ≥0∞} (hq : 2 ≤ q) (h_diff_hyp : Z ≠ 0)
    (h_step_hyp_29724 : Z ≠ ⊤) (hk : k ≠ ⊤) (hK : K = k * Z) (h_diff_on_diff_eventually_hyp : A + K + B ≤ (X + R) * Z)
    (h_card_lt_hyp : q * (X + R) ≤ M + ((q - 2 : ℕ) : ℝ≥0∞) * k)
    (hU : ((M + 1 : ℕ) : ℝ≥0∞) * (Z * Z) ≤ U + (K * Z + Z * K)) :
    q * (A * Z + B * Z) < U := by
  have h_ne_hyp_420 : K * Z ≠ ⊤ := hK ▸ ENNReal.mul_ne_top (ENNReal.mul_ne_top hk h_step_hyp_29724) h_step_hyp_29724
  have hle : q * (A * Z + B * Z) + q * (K * Z) ≤
      (M : ℝ≥0∞) * (Z * Z) + ((q - 2 : ℕ) : ℝ≥0∞) * (K * Z) :=
    calc q * (A * Z + B * Z) + q * (K * Z) = q * ((A + K + B) * Z) := by ring
      _ ≤ q * ((X + R) * Z * Z) := by gcongr
      _ = (q * (X + R)) * (Z * Z) := by ring
      _ ≤ ((M : ℝ≥0∞) + ((q - 2 : ℕ) : ℝ≥0∞) * k) * (Z * Z) := by gcongr
      _ = _ := by rw [hK]; ring
  have h_eq_hyp_3206 : (q : ℝ≥0∞) = 2 + ((q - 2 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show q = 2 + (q - 2) by omega)
  have h_step_hyp_15540 : q * (A * Z + B * Z) + 2 * (K * Z) ≤ (M : ℝ≥0∞) * (Z * Z) := by
    refine (ENNReal.add_le_add_iff_right
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top (q - 2)) h_ne_hyp_420)).mp ?_
    calc _ = q * (A * Z + B * Z) + q * (K * Z) := by rw [h_eq_hyp_3206]; ring
      _ ≤ _ := hle
  have h_le_hyp_7514 : (M : ℝ≥0∞) * (Z * Z) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top h_step_hyp_29724 h_step_hyp_29724)
  refine lt_of_add_lt_add_right (a := 2 * (K * Z)) ?_
  calc _ ≤ (M : ℝ≥0∞) * (Z * Z) := h_step_hyp_15540
    _ < (M : ℝ≥0∞) * (Z * Z) + Z * Z := ENNReal.lt_add_right h_le_hyp_7514 (mul_ne_zero h_diff_hyp h_diff_hyp)
    _ = ((M + 1 : ℕ) : ℝ≥0∞) * (Z * Z) := by push_cast; ring
    _ ≤ _ := hU
    _ = _ := by ring

theorem core_arithmetic_eq_lem_8312 : IsCoreArithmeticEqPred808 := by
  intro h_eq_hyp_8354 h_step_hyp_59630 q p m D i N T hq hp hT hm hi h_card_lt_hyp
  obtain ⟨h_diff_hyp, h_step_hyp_29724, μ, hμ0, hμ, hK⟩ := h_eq_hyp_8354 p m T hp hT
  set w : (Fin m → ℕ) → ℝ≥0∞ := fun a => artin_galois_eq_lem_56 p m T ^ MatrixLinearNs108 p a
  have h_le_hyp_4390 : ∑' x : AbelianHeightsNs112 p m D i, artin_galois_eq_lem_56 p m T ^ (MatrixLinearNs108 p x.1.2.1 + MatrixLinearNs108 p x.1.2.2) =
      (∑' a, (((D + i) * p ^ m - IsAbsPropPred p a : ℕ) : ℝ≥0∞) * w a) * matrix_linear_eq_lem_60 p m T := by
    simp only [pow_add]
    exact (sum_eq_lem_440
      (fun z : ℕ × (Fin m → ℕ) => z.1 + IsAbsPropPred p z.2 < (D + i) * p ^ m) w).trans
      (by rw [sum_lt_lem_32]; rfl)
  have h_sum_hyp_356 : ∑' x : ArtinGaloisNs2818 p m D i, artin_galois_eq_lem_56 p m T ^ (MatrixLinearNs108 p x.1.2.1 + MatrixLinearNs108 p x.1.2.2) =
      (∑' z : (ℕ × ℕ) × (Fin m → ℕ), if D * p ^ m + (z.1.1 + 2) * (i * p ^ m + z.1.2) <
        IsAbsPropPred p z.2 then w z.2 else 0) * matrix_linear_eq_lem_60 p m T := by
    simp only [pow_add]
    exact sum_eq_lem_440 (fun z : (ℕ × ℕ) × (Fin m → ℕ) =>
      D * p ^ m + (z.1.1 + 2) * (i * p ^ m + z.1.2) < IsAbsPropPred p z.2) w
  have h_sum_hyp_106 : ∑' x : MatrixLinearStruct354 p m N, artin_galois_eq_lem_56 p m T ^ (MatrixLinearNs108 p x.1.2.1 + MatrixLinearNs108 p x.1.2.2) =
      ∑' matrixLinearDef_184 : (Fin m → ℕ) × (Fin m → ℕ),
        ((N * p ^ m + 1 - (IsAbsPropPred p matrixLinearDef_184.1 + IsAbsPropPred p matrixLinearDef_184.2) : ℕ) : ℝ≥0∞) * (w matrixLinearDef_184.1 * w matrixLinearDef_184.2) := by
    simp only [pow_add]
    exact core_arithmetic_prop_of_sum_lem_18 (IsAbsPropPred p) w (N * p ^ m)
  rw [h_le_hyp_4390, h_sum_hyp_356]
  refine core_arithmetic_lt_lem_744 hq h_diff_hyp h_step_hyp_29724 ENNReal.ofReal_ne_top hK
    (sum_le_lem_686 (IsAbsPropPred p) w ((D + i) * p ^ m) (D * p ^ m) (i * p ^ m)
      (add_mul D i (p ^ m)).symm _ (h_step_hyp_59630 p m D i T hp hT hm hi))
    (core_arithmetic_le_lem_5382 hq hT hμ0 hμ h_card_lt_hyp) ?_
  rw [h_sum_hyp_106]
  exact sum_prop_lem_46 (IsAbsPropPred p) w (N * p ^ m)

end Arithmetic2.WittSubspaceNs392
