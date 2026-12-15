import Proofs.CoreArithmetic.WittSubspaceNs392MatrixLinearNs108

open scoped ENNReal BigOperators

namespace Arithmetic2.WittSubspaceNs392

private lemma sum_eq_lem_2506 (r : ℕ → Prop) [DecidablePred r] (n : ℕ) (a : ℝ≥0∞)
    (h : ∀ c, r c ↔ c < n) : ∑' c, (if r c then a else 0) = n * a := by
  have hf : (fun c => if r c then a else 0) = fun c => if c < n then a else 0 := by
    funext c
    simp only [h c]
  rw [hf, tsum_eq_sum (s := Finset.range n) (fun c hc => by simp_all)]
  rw [Finset.sum_ite_of_true fun c hc => Finset.mem_range.mp hc]
  simp [nsmul_eq_mul]

private lemma sum_eq_lem_432 {γ : Type*} (r : γ → Prop) [DecidablePred r] (F : γ → ℝ≥0∞) :
    ∑' x : {x // r x}, F x.1 = ∑' x, if r x then F x else 0 :=
  (tsum_subtype {x | r x} F).trans (tsum_congr fun x => by simp [Set.indicator_apply])

private lemma sum_eq_lem_1758 {ι β : Type*} (g : ι × β → ℝ≥0∞) (h : β → ℝ≥0∞) :
    ∑' x : ι × β × β, g (x.1, x.2.1) * h x.2.2 = (∑' x : ι × β, g x) * ∑' b, h b := by
  rw [← ENNReal.tsum_mul_right]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← ENNReal.tsum_prod]
  exact ((Equiv.prodAssoc ι β β).tsum_eq fun x => g (x.1, x.2.1) * h x.2.2).symm

private lemma sum_eq_lem_1478 {ι β : Type*} (r : ι × β → Prop) [DecidablePred r] (w : β → ℝ≥0∞) :
    ∑' x : {x : ι × β × β // r (x.1, x.2.1)}, w x.1.2.1 * w x.1.2.2 =
      (∑' z : ι × β, if r z then w z.2 else 0) * ∑' b, w b := by
  rw [sum_eq_lem_432 (fun x : ι × β × β => r (x.1, x.2.1)) fun x => w x.2.1 * w x.2.2]
  rw [← sum_eq_lem_1758 (fun z : ι × β => if r z then w z.2 else 0) w]
  refine tsum_congr fun x => ?_
  split_ifs <;> simp

private lemma sum_lt_lem_82 {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞) (X : ℕ) :
    ∑' z : ℕ × β, (if z.1 + u z.2 < X then w z.2 else 0) = ∑' a, ((X - u a : ℕ) : ℝ≥0∞) * w a := by
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  exact tsum_congr fun a => sum_eq_lem_2506 _ (X - u a) (w a) fun c => by dsimp only; omega

private lemma core_arithmetic_prop_of_sum_lem_36 {β : Type*} (f g : β → ℝ≥0∞) :
    (∑' a, f a) * ∑' b, g b = ∑' matrixLinearDef_184 : β × β, f matrixLinearDef_184.1 * g matrixLinearDef_184.2 := by
  rw [← ENNReal.tsum_mul_right]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← ENNReal.tsum_prod]

private lemma core_arithmetic_prop_of_sum_lem_110 {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞) (X : ℕ) :
    ∑' x : {x : ℕ × β × β // x.1 + u x.2.1 + u x.2.2 ≤ X}, w x.1.2.1 * w x.1.2.2 =
      ∑' matrixLinearDef_184 : β × β, ((X + 1 - (u matrixLinearDef_184.1 + u matrixLinearDef_184.2) : ℕ) : ℝ≥0∞) * (w matrixLinearDef_184.1 * w matrixLinearDef_184.2) := by
  rw [sum_eq_lem_432 (fun x : ℕ × β × β => x.1 + u x.2.1 + u x.2.2 ≤ X)
    fun x => w x.2.1 * w x.2.2]
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  exact tsum_congr fun matrixLinearDef_184 =>
    sum_eq_lem_2506 _ (X + 1 - (u matrixLinearDef_184.1 + u matrixLinearDef_184.2)) (w matrixLinearDef_184.1 * w matrixLinearDef_184.2) fun c => by
      dsimp only; omega

private lemma core_arithmetic_lt_of_sum_lem {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞) (Y V : ℕ) :
    ∑' x : ℕ × ℕ × β, (if Y + (x.1 + 1) * (V + x.2.1) < u x.2.2 then w x.2.2 else 0) =
      ∑' a, ((u a - (Y + V) : ℕ) : ℝ≥0∞) * w a +
        ∑' z : (ℕ × ℕ) × β, (if Y + (z.1.1 + 2) * (V + z.1.2) < u z.2 then w z.2 else 0) := by
  rw [ENNReal.tsum_prod', tsum_eq_zero_add' ENNReal.summable]
  congr 1
  · rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
    exact tsum_congr fun a => sum_eq_lem_2506 _ (u a - (Y + V)) (w a) fun s => by
      dsimp only; omega
  · rw [ENNReal.tsum_prod', ENNReal.tsum_prod']
    refine tsum_congr fun e => ?_
    rw [ENNReal.tsum_prod']

private lemma exp_le_lem_122 (m D i : ℕ) {T : ℝ} (hT : 0 < T) : 0 ≤ logExpDef_8 m D i T := by
  unfold logExpDef_8
  have he : Real.exp (-(i : ℝ) / T) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by simp) hT.le)
  have hl : Real.log (1 - Real.exp (-(i : ℝ) / T)) ≤ 0 :=
    Real.log_nonpos (by linarith) (by linarith [Real.exp_pos (-(i : ℝ) / T)])
  have diff_on_diff_exists_lem_8 : 0 ≤ -T * Real.log (1 - Real.exp (-(i : ℝ) / T)) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) hl
  exact mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
    (add_nonneg diff_on_diff_exists_lem_8 (by positivity))

theorem core_arithmetic_eq_lem_8312 : IsCoreArithmeticEqPred808 := by
  intro h_eq_hyp_8354 h_step_hyp_59630 q p m D i N T hq hp hT hm hi h_card_lt_hyp
  obtain ⟨h_diff_hyp, h_step_hyp_29724, μ, hμ0, hμ, hK⟩ := h_eq_hyp_8354 p m T hp hT
  have h_eq_hyp_5400 := h_step_hyp_59630 p m D i T hp hT hm hi
  set y := artin_galois_eq_lem_56 p m T with hy
  set w : (Fin m → ℕ) → ℝ≥0∞ := fun a => y ^ MatrixLinearNs108 p a with hw
  set Z := matrix_linear_eq_lem_60 p m T with IsConvexMeasureExistsPred82
  have h_eq_hyp_1896 : Z = ∑' a, w a := rfl
  set K := ∑' a, (IsAbsPropPred p a : ℝ≥0∞) * w a with h_step_hyp_26958
  have hK' : K = ENNReal.ofReal μ * Z := hK
  set X := (D + i) * p ^ m with hX
  set A := ∑' a, ((X - IsAbsPropPred p a : ℕ) : ℝ≥0∞) * w a with hA
  set IsAbsLtPred38 := ∑' z : (ℕ × ℕ) × (Fin m → ℕ),
    (if D * p ^ m + (z.1.1 + 2) * (i * p ^ m + z.1.2) < IsAbsPropPred p z.2 then w z.2 else 0) with h_eq_hyp_7758
  set R := ENNReal.ofReal ((p : ℝ) ^ m * logExpDef_8 m D i T) with hR
  have h_le_hyp_4390 : ∑' x : AbelianHeightsNs112 p m D i, y ^ (MatrixLinearNs108 p x.1.2.1 + MatrixLinearNs108 p x.1.2.2) = A * Z := by
    simp only [pow_add]
    exact (sum_eq_lem_1478 (fun z : ℕ × (Fin m → ℕ) => z.1 + IsAbsPropPred p z.2 < X) w).trans
      (by rw [sum_lt_lem_82]; rfl)
  have h_sum_hyp_356 : ∑' x : ArtinGaloisNs2818 p m D i, y ^ (MatrixLinearNs108 p x.1.2.1 + MatrixLinearNs108 p x.1.2.2) = IsAbsLtPred38 * Z := by
    simp only [pow_add]
    exact sum_eq_lem_1478 (fun z : (ℕ × ℕ) × (Fin m → ℕ) =>
      D * p ^ m + (z.1.1 + 2) * (i * p ^ m + z.1.2) < IsAbsPropPred p z.2) w
  have h_sum_hyp_106 : ∑' x : MatrixLinearStruct354 p m N, y ^ (MatrixLinearNs108 p x.1.2.1 + MatrixLinearNs108 p x.1.2.2) =
      ∑' matrixLinearDef_184 : (Fin m → ℕ) × (Fin m → ℕ),
        ((N * p ^ m + 1 - (IsAbsPropPred p matrixLinearDef_184.1 + IsAbsPropPred p matrixLinearDef_184.2) : ℕ) : ℝ≥0∞) * (w matrixLinearDef_184.1 * w matrixLinearDef_184.2) := by
    simp only [pow_add]
    exact core_arithmetic_prop_of_sum_lem_110 (IsAbsPropPred p) w (N * p ^ m)
  have h_le_hyp_14774 : A + K + IsAbsLtPred38 ≤ (X + R) * Z := by
    have h1 : A + K = X * Z + ∑' a, ((IsAbsPropPred p a - X : ℕ) : ℝ≥0∞) * w a := by
      rw [h_eq_hyp_1896, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
      refine tsum_congr fun a => ?_
      rw [← add_mul, ← add_mul]
      congr 1
      exact_mod_cast (show X - IsAbsPropPred p a + IsAbsPropPred p a = X + (IsAbsPropPred p a - X) by omega)
    have hsplit := core_arithmetic_lt_of_sum_lem (IsAbsPropPred p) w (D * p ^ m) (i * p ^ m)
    rw [show D * p ^ m + i * p ^ m = X by rw [hX]; ring] at hsplit
    calc A + K + IsAbsLtPred38 = X * Z + (∑' a, ((IsAbsPropPred p a - X : ℕ) : ℝ≥0∞) * w a + IsAbsLtPred38) := by
          rw [h1, add_assoc]
      _ ≤ X * Z + R * Z := by
          gcongr
          rw [h_eq_hyp_7758, ← hsplit]
          exact h_eq_hyp_5400
      _ = (X + R) * Z := by rw [add_mul]
  have h_eq_hyp_6764 : (q : ℝ≥0∞) * (X + R) ≤ ((N * p ^ m : ℕ) : ℝ≥0∞) + ((q - 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal μ := by
    have hpc := exp_le_lem_122 m D i hT
    have hp0 : (0 : ℝ) ≤ (p : ℝ) ^ m := by positivity
    have norm_le_lem_540 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have key : (q : ℝ) * ((X : ℝ) + (p : ℝ) ^ m * logExpDef_8 m D i T) ≤
        ((N * p ^ m : ℕ) : ℝ) + ((q - 2 : ℕ) : ℝ) * μ := by
      rw [hX]
      push_cast [Nat.cast_sub hq]
      unfold ConvexMeasureNs326 at h_card_lt_hyp
      have h1 := mul_le_mul_of_nonneg_right h_card_lt_hyp hp0
      have h2 := mul_le_mul_of_nonneg_left hμ (show (0 : ℝ) ≤ q - 2 by linarith)
      linarith
    calc (q : ℝ≥0∞) * (X + R) = ENNReal.ofReal ((q : ℝ) * ((X : ℝ) + (p : ℝ) ^ m * logExpDef_8 m D i T)) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (((N * p ^ m : ℕ) : ℝ) + ((q - 2 : ℕ) : ℝ) * μ) := ENNReal.ofReal_le_ofReal key
      _ = _ := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  have hU : ((N * p ^ m + 1 : ℕ) : ℝ≥0∞) * (Z * Z) ≤
      ∑' x : MatrixLinearStruct354 p m N, y ^ (MatrixLinearNs108 p x.1.2.1 + MatrixLinearNs108 p x.1.2.2) + (K * Z + Z * K) := by
    rw [h_sum_hyp_106, h_step_hyp_26958, h_eq_hyp_1896, core_arithmetic_prop_of_sum_lem_36 w w, core_arithmetic_prop_of_sum_lem_36, core_arithmetic_prop_of_sum_lem_36,
      ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun matrixLinearDef_184 => ?_
    have hc : ((N * p ^ m + 1 : ℕ) : ℝ≥0∞) ≤
        ((N * p ^ m + 1 - (IsAbsPropPred p matrixLinearDef_184.1 + IsAbsPropPred p matrixLinearDef_184.2) : ℕ) : ℝ≥0∞) + IsAbsPropPred p matrixLinearDef_184.1 + IsAbsPropPred p matrixLinearDef_184.2 := by
      exact_mod_cast (le_tsub_add.trans (add_assoc _ _ _).symm.le)
    calc _ ≤ (((N * p ^ m + 1 - (IsAbsPropPred p matrixLinearDef_184.1 + IsAbsPropPred p matrixLinearDef_184.2) : ℕ) : ℝ≥0∞) + IsAbsPropPred p matrixLinearDef_184.1 + IsAbsPropPred p matrixLinearDef_184.2) *
          (w matrixLinearDef_184.1 * w matrixLinearDef_184.2) := by gcongr
      _ = _ := by ring
  have h_ne_hyp_420 : K * Z ≠ ⊤ := by
    rw [hK']
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h_step_hyp_29724) h_step_hyp_29724
  rw [h_le_hyp_4390, h_sum_hyp_356]
  have h1 : q * (A * Z + IsAbsLtPred38 * Z) + q * (K * Z) ≤
      ((N * p ^ m : ℕ) : ℝ≥0∞) * (Z * Z) + ((q - 2 : ℕ) : ℝ≥0∞) * (K * Z) :=
    calc q * (A * Z + IsAbsLtPred38 * Z) + q * (K * Z) = q * ((A + K + IsAbsLtPred38) * Z) := by ring
      _ ≤ q * ((X + R) * Z * Z) := by gcongr
      _ = (q * (X + R)) * (Z * Z) := by ring
      _ ≤ (((N * p ^ m : ℕ) : ℝ≥0∞) + ((q - 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal           μ) * (Z * Z) :=
          by gcongr
      _ = _ := by rw [hK']; ring
  have norm_le_lem_540 : (q : ℝ≥0∞) = 2 + ((q - 2 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show q = 2 + (q - 2) by omega)
  have h2 : q * (A * Z + IsAbsLtPred38 * Z) + 2 * (K * Z) ≤ ((N * p ^ m : ℕ) : ℝ≥0∞) * (Z * Z) := by
    have coeff_ne_zero_of_val_lem : ((q - 2 : ℕ) : ℝ≥0∞) * (K * Z) ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) h_ne_hyp_420
    refine (ENNReal.add_le_add_iff_right coeff_ne_zero_of_val_lem).mp ?_
    calc _ = q * (A * Z + IsAbsLtPred38 * Z) + q * (K * Z) := by rw [norm_le_lem_540]; ring
      _ ≤ _ := h1
  have h_step_hyp_28710 : ((N * p ^ m : ℕ) : ℝ≥0∞) * (Z * Z) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top h_step_hyp_29724 h_step_hyp_29724)
  have h3 : q * (A * Z + IsAbsLtPred38 * Z) + 2 * (K * Z) <
      ∑' x : MatrixLinearStruct354 p m N, y ^ (MatrixLinearNs108 p x.1.2.1 + MatrixLinearNs108 p x.1.2.2) + 2 * (K * Z) :=
    calc _ ≤ ((N * p ^ m : ℕ) : ℝ≥0∞) * (Z * Z) := h2
      _ < ((N * p ^ m : ℕ) : ℝ≥0∞) * (Z * Z) + Z * Z := ENNReal.lt_add_right h_step_hyp_28710 (mul_ne_zero h_diff_hyp h_diff_hyp)
      _ = ((N * p ^ m + 1 : ℕ) : ℝ≥0∞) * (Z * Z) := by push_cast; ring
      _ ≤ _ := hU
      _ = _ := by ring
  exact lt_of_add_lt_add_right h3

end Arithmetic2.WittSubspaceNs392
