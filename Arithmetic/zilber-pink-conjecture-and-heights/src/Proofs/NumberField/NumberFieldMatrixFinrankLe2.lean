import Proofs.NumberField.NumberFieldMatrixFinrankEq7
import Proofs.Measure.MeasureMatrixDetEq11
import Proofs.Matrix.MatrixLogFinsetEq2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 NumberField Module aux_sym_349

namespace AuxNs5333

variable {A : aux_sym_279} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : AuxNs4244 A F} {e : Basis (AuxNs1909 F) ℤ (𝓞 F × 𝓞 F)}

private theorem log_le_lem_734 (m n : ℕ) (hn : 0 < n) :
    aux_sym_9945 (m * (2 * n)) ≤ 2 * n * (aux_sym_9945 m + m * (1 + Real.log n)) := by
  unfold aux_sym_9945
  rcases m.eq_zero_or_pos with rfl | hm
  · simp
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have aux_sym_5417 : Real.log (2 * ((m * (2 * n) : ℕ) : ℝ)) = Real.log 2 + Real.log (2 * m) + Real.log n := by
    push_cast
    rw [show (2 : ℝ) * (m * (2 * n)) = 2 * (2 * m) * n by ring, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
  rw [aux_sym_5417]
  have h2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9.trans (by norm_num)).le
  have hmn : (0 : ℝ) ≤ m * n := by positivity
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h2 hmn]

private theorem finrank_exp_le_of_matrix_lem_2 (he : numberFieldFinrankExpDef_7 e) {ι κ : Type}
    (t : Matrix κ ι (𝓞 F)) {c : ℝ} (ht : ∀ k i, aux_sym_2211 (t k i) ≤ c) (k : κ × AuxNs1909 F) (i : ι × AuxNs1909 F) :
    (aux_sym_6273 e t k i).natAbs ≤ ⌈Real.exp (c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2)⌉₊ := by
  have hh : house ((t k.1 i.1 : 𝓞 F) : F) ≤ Real.exp (aux_sym_2211 (t k.1 i.1)) := by
    rw [aux_sym_2211, Real.exp_log (by positivity)]
    exact le_max_right _ _
  have h := (finrank_exp_le_of_matrix_lem e he t k i).trans
    (mul_le_mul_of_nonneg_left (hh.trans (Real.exp_le_exp.2 (ht k.1 i.1))) (Real.exp_pos _).le)
  rw [← Real.exp_add, add_comm (8 * _)] at h
  have h' : ((aux_sym_6273 e t k i).natAbs : ℝ) ≤ ⌈Real.exp (c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2)⌉₊ := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact h.trans (Nat.le_ceil _)
  exact_mod_cast h'

private theorem exp_log_le_lem_29 {x : ℝ} (hx : 0 ≤ x) : Real.log (⌈Real.exp x⌉₊ : ℝ) ≤ x + Real.log 2 := by
  have h1 : (1 : ℝ) ≤ Real.exp x := Real.one_le_exp hx
  have hpos : (0 : ℝ) < ⌈Real.exp x⌉₊ := by exact_mod_cast Nat.ceil_pos.2 (by linarith)
  have hle : (⌈Real.exp x⌉₊ : ℝ) ≤ 2 * Real.exp x := by
    have := Nat.ceil_lt_add_one (zero_le_one.trans h1)
    linarith
  calc Real.log (⌈Real.exp x⌉₊ : ℝ) ≤ Real.log (2 * Real.exp x) := Real.log_le_log hpos hle
    _ = x + Real.log 2 := by rw [Real.log_mul two_ne_zero (Real.exp_pos x).ne', Real.log_exp, add_comm]

theorem aux_lem_28226 (d : AuxNs273 A) (aux_sym_9569 : AuxNs1473 (ω := ω) B) (he : numberFieldFinrankExpDef_7 e) :
    matrixFinrankLogDef (finrankFinsetDef_2 aux_sym_9569.toNumberFieldMatrixFinrankStruct e d he) := by
  intro ι κ _ _ t S c s hS hc ht
  set aux_sym_8134 := aux_sym_9569.toNumberFieldMatrixFinrankStruct
  have hD : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hD' : (finrank ℚ F : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).ne'
  set Y := auxDef_12118 aux_sym_8134 e S
  have hY : A.AuxNs457 Y := aux_lem_13976 aux_sym_8134 e hS
  have hsum := d.summable (aux_sym_6273 e t) Y hY
  have hidx : ∀ ℓ, A.matrixEnnrealNnrealDef_2 ℓ (aux_sym_6273 e t) Y = 2 * ((finrank ℚ F : ℝ≥0∞) * B.matrixEnnrealNnrealDef_3 ℓ t S) := fun ℓ => by
    rw [of_matrix_lem_135, finrank_ennreal_of_matrix_lem aux_sym_9569]
  have hfin : ∀ ℓ, B.matrixEnnrealNnrealDef_3 ℓ t S ≠ ∞ := fun ℓ htop => aux_sym_279.aux_ne_lem_227 ℓ hsum (by
    rw [hidx, htop, ENNReal.mul_top hD', ENNReal.mul_top two_ne_zero])
  refine ⟨hfin, ?_⟩
  have h_step_38824 : ∀ ℓ, A.aux_sym_9836 ℓ (aux_sym_6273 e t) Y = 2 * finrank ℚ F * (B.matrixEnnrealNnrealDef_3 ℓ t S).toReal := fun ℓ => by
    rw [aux_sym_279.eq_of_matrix_lem_838, hidx, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofNat,
      mul_assoc]
  have hs : ∑ ℓ ∈ s, Real.log ℓ * A.aux_sym_9836 ℓ (aux_sym_6273 e t) Y ≤ A.aux_sym_358 (aux_sym_6273 e t) Y :=
    (aux_sym_279.log_of_matrix_lem hsum).sum_le_tsum s fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have hs' : ∑ ℓ ∈ s, Real.log ℓ * A.aux_sym_9836 ℓ (aux_sym_6273 e t) Y =
      2 * finrank ℚ F * ∑ ℓ ∈ s, Real.log ℓ * (B.matrixEnnrealNnrealDef_3 ℓ t S).toReal := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [h_step_38824]
    ring
  set x : ℝ := c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2
  have hx : 0 ≤ x := by positivity
  have hq : ⌈Real.exp x⌉₊ ≠ 0 := (Nat.ceil_pos.2 (Real.exp_pos x)).ne'
  have hvol := AuxNs5324.aux_le_lem_2273 d hY hq (finrank_exp_le_of_matrix_lem_2 he t ht)
  rw [AuxNs273.aux_sym_10069, ← of_matrix_lem_273 aux_sym_8134 e t S, ← of_matrix_lem_234 aux_sym_8134 e t S, finrank_lem_6] at hvol
  have aux_sym_5417 := exp_log_le_lem_29 hx
  have hl : Real.log 2 ≤ (1 + Real.log (finrank ℚ F)) ^ 2 := by
    have h2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9.trans (by norm_num)).le
    have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_natCast_nonneg _
    nlinarith
  have h_step_7959 : Real.log (⌈Real.exp x⌉₊ : ℝ) ≤ c + numberFieldFinrankLogDef_17 F := by
    unfold numberFieldFinrankLogDef_17
    linarith
  have hlg := aux_sym_3844.aux_le_lem_9167 (S.map (aux_sym_137 t) : B.M.Sub κ)
  have aux_sym_8200 := mul_le_mul_of_nonneg_left h_step_7959 (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * finrank ℚ F) hlg)
  have hcard : Fintype.card (ι × AuxNs1909 F) + Fintype.card (κ × AuxNs1909 F) =
      (Fintype.card ι + Fintype.card κ) * (2 * finrank ℚ F) := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    ring
  have aux_sym_6613 := log_le_lem_734 (Fintype.card ι + Fintype.card κ) (finrank ℚ F) Module.finrank_pos
  rw [← hcard] at aux_sym_6613
  push_cast at aux_sym_6613
  simp only [finrank_eq_lem_57]
  set D : ℝ := (finrank ℚ F : ℝ)
  set σ := ∑ ℓ ∈ s, Real.log ℓ * (B.matrixEnnrealNnrealDef_3 ℓ t S).toReal
  set R := aux_sym_3844.aux_sym_6360 (S.map (aux_sym_137 t) : B.M.Sub κ) * (c + numberFieldFinrankLogDef_17 F) +
      2 * (aux_sym_9945 (Fintype.card ι + Fintype.card κ) + (Fintype.card ι + Fintype.card κ) * (1 + Real.log D))
  have key : 2 * D * (d.deg Y / (2 * D) - d.deg (auxDef_12118 aux_sym_8134 e (S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_137 t) ⊥)) / (2 * D) -
      d.deg (auxDef_12118 aux_sym_8134 e (S.map (aux_sym_137 t))) / (2 * D) + σ) ≤ 2 * D * R := by
    have e1 : 2 * D * (d.deg Y / (2 * D) - d.deg (auxDef_12118 aux_sym_8134 e (S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_137 t) ⊥)) / (2 * D) -
        d.deg (auxDef_12118 aux_sym_8134 e (S.map (aux_sym_137 t))) / (2 * D) + σ) = d.deg Y -
        d.deg (auxDef_12118 aux_sym_8134 e (S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_137 t) ⊥)) -
        d.deg (auxDef_12118 aux_sym_8134 e (S.map (aux_sym_137 t))) + 2 * D * σ := by
      field_simp
    rw [e1]
    have aux_sym_3783 : 2 * D * R = 2 * D * aux_sym_3844.aux_sym_6360 (S.map (aux_sym_137 t) : B.M.Sub κ) * (c + numberFieldFinrankLogDef_17 F) +
        2 * (2 * D * (aux_sym_9945 (Fintype.card ι + Fintype.card κ) +
          (Fintype.card ι + Fintype.card κ) * (1 + Real.log D))) := by
      ring
    rw [aux_sym_3783]
    linarith
  exact le_of_mul_le_mul_left key (by positivity)

end AuxNs5333

end aux_sym_5167.aux_sym_10058
