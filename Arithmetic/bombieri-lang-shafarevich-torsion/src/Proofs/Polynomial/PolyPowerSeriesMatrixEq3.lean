import Mathlib
import Proofs.Polynomial.PolyMatrixDet13
import Proofs.Matrix.MatrixComplexAnalytic5

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.J.PolyPowerSeriesNs4

open UpperHalfPlane ModularForm SlashInvariantForm
open scoped MatrixGroups Pointwise

noncomputable section


theorem power_series_coeff_eq_lem_7 (n : ℕ) : (PowerSeries.coeff 0) (qExpansion 1 ⇑(E₄.pow n)) = 1 := by
  rw [ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL, PowerSeries.coeff_zero_eq_constantCoeff,
    map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff,
    EisensteinSeries.E_qExpansion_coeff_zero (by norm_num : 3 ≤ 4) ⟨2, rfl⟩, one_pow]

theorem poly_complex_le_lem_7 : ∀ (m : ℕ) (f : ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ)), ∃ P : Polynomial ℂ,
    P.natDegree ≤ m ∧ ∀ τ : ℍ, f τ = discriminant τ ^ m * P.eval (aux_sym_1422.aux_sym_8934 τ) := by
  intro m
  induction m with
  | zero =>
    intro f
    obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const
      (ModularForm.mcast (b := 0) (by simp) f)
    refine ⟨Polynomial.C c, by simp, fun τ => ?_⟩
    have h := congrFun hc τ
    simp only [coe_mcast, Function.const_apply] at h
    simp [h]
  | succ m ih =>
    intro f
    set c := (PowerSeries.coeff 0) (qExpansion 1 ⇑f) with hc
    let E : ModularForm 𝒮ℒ ((12 * (m + 1) : ℕ) : ℤ) :=
      ModularForm.mcast (by push_cast; ring) (E₄.pow (3 * (m + 1)))
    have h_step_7328 : ⇑E = ⇑(E₄.pow (3 * (m + 1))) := coe_mcast _ _
    let g : ModularForm 𝒮ℒ ((12 * (m + 1) : ℕ) : ℤ) := f - c • E
    have hg0 : (PowerSeries.coeff 0) (qExpansion 1 ⇑g) = 0 := by
      have h1 : ⇑g = ⇑f - ⇑(c • E) := rfl
      rw [h1, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL f (c • E),
        FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c E,
        map_sub, PowerSeries.coeff_smul, h_step_7328, power_series_coeff_eq_lem_7, smul_eq_mul, mul_one, ← hc, sub_self]
    let g' := CuspForm.discriminantEquiv (ModularForm.toCuspForm g hg0)
    let h' : ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ) := ModularForm.mcast (by push_cast; ring) g'
    obtain ⟨P', aux_sym_8921, hP'⟩ := ih h'
    refine ⟨Polynomial.C c * Polynomial.X ^ (m + 1) + P', ?_, fun τ => ?_⟩
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (aux_sym_8921.trans (Nat.le_succ m)))
      exact Polynomial.natDegree_C_mul_X_pow_le c (m + 1)
    · have hgt : g τ = discriminant τ * h' τ := by
        rw [show h' τ = g' τ from congrFun (coe_mcast _ _) τ,
          ModularForm.discriminant_mul_discriminantEquiv_apply, ModularForm.toCuspForm_apply]
      have hf : f τ = g τ + c * E τ := by
        show f τ = (f τ - c * E τ) + c * E τ
        ring
      have hE : E τ = (aux_sym_1422.aux_sym_8934 τ * discriminant τ) ^ (m + 1) := by
        rw [h_step_7328, ModularForm.coe_pow, Pi.pow_apply, aux_sym_1422.aux_eq_lem_13464, ← pow_mul]
      rw [hf, hgt, hP' τ, hE]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X]
      ring


def aux_sym_883 (n : ℕ) : GL (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![((n + 1 : ℕ) : ℚ), 0; 0, 1]
    (by simp [Matrix.det_fin_two_of]; positivity)

def aux_sym_533 (n : ℕ) : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) (aux_sym_883 n)

theorem matrix_eq_lem_35 (n : ℕ) : (aux_sym_533 n : Matrix (Fin 2) (Fin 2) ℝ) = !![((n + 1 : ℕ) : ℝ), 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [aux_sym_533, aux_sym_883, Matrix.GeneralLinearGroup.map]

theorem det_eq_lem_20 (n : ℕ) : ((aux_sym_533 n).det : ℝ) = ((n + 1 : ℕ) : ℝ) := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, matrix_eq_lem_35, Matrix.det_fin_two_of]; ring

theorem det_lt_lem_3 (n : ℕ) : 0 < ((aux_sym_533 n).det : ℝ) := by
  rw [det_eq_lem_20]; positivity

instance aux_lem_358 (n : ℕ) : (ConjAct.toConjAct (aux_sym_533 n)⁻¹ • 𝒮ℒ).IsArithmetic := by
  have h := Subgroup.IsArithmetic.conj 𝒮ℒ (aux_sym_883 n)⁻¹
  rwa [map_inv] at h

theorem complex_eq_lem_240 (n : ℕ) (w : ℍ) : ((aux_sym_533 n • w : ℍ) : ℂ) = ((n + 1 : ℕ) : ℂ) * (w : ℂ) := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (det_lt_lem_3 n)]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, matrix_eq_lem_35]

theorem eq_of_complex_lem_556 (n : ℕ) (z : ℂ) : UpperHalfPlane.σ (aux_sym_533 n) z = z := by
  have h := det_lt_lem_3 n
  rw [Matrix.GeneralLinearGroup.val_det_apply] at h
  simp [UpperHalfPlane.σ, h]

theorem eq_of_complex_lem_1006 (n : ℕ) (w : ℂ) : UpperHalfPlane.denom (aux_sym_533 n) w = 1 := by
  simp [UpperHalfPlane.denom, matrix_eq_lem_35]

def aux_sym_9700 (n : ℕ) (γ : SL(2, ℤ)) (τ : ℍ) : ℂ :=
  ((n + 1 : ℕ) : ℂ) ^ 11 * UpperHalfPlane.denom (γ⁻¹ : SL(2, ℤ)) τ ^ (-12 : ℤ)

theorem matrix_of_complex_lem {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F 𝒮ℒ 12] (f : F) (n : ℕ)
    (γ : SL(2, ℤ)) (τ : ℍ) :
    quotientFunc (ModularForm.translate f (aux_sym_533 n))
        (⟦⟨Matrix.SpecialLinearGroup.mapGL ℝ γ, ⟨γ, rfl⟩⟩⟧ :
          𝒮ℒ ⧸ (ConjAct.toConjAct (aux_sym_533 n)⁻¹ • 𝒮ℒ).subgroupOf 𝒮ℒ) τ =
      ((⇑f ∣[(12 : ℤ)] aux_sym_533 n) ∣[(12 : ℤ)] γ⁻¹) τ := by
  rw [quotientFunc_mk, ModularForm.coe_translate]
  show ((⇑f ∣[(12 : ℤ)] aux_sym_533 n) ∣[(12 : ℤ)] (Matrix.SpecialLinearGroup.mapGL ℝ γ)⁻¹) τ = _
  rw [← map_inv]
  rfl

theorem of_complex_lem_601 {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F 𝒮ℒ 12] (f : F) (n : ℕ)
    (γ : SL(2, ℤ)) (τ : ℍ) :
    ((⇑f ∣[(12 : ℤ)] aux_sym_533 n) ∣[(12 : ℤ)] γ⁻¹) τ =
      aux_sym_9700 n γ τ * f (aux_sym_533 n • (γ⁻¹ • τ)) := by
  rw [ModularForm.SL_slash_apply, ModularForm.slash_apply, eq_of_complex_lem_556, eq_of_complex_lem_1006, det_eq_lem_20, aux_sym_9700]
  have h : |((n + 1 : ℕ) : ℝ)| = ((n + 1 : ℕ) : ℝ) := abs_of_pos (by positivity)
  rw [h]
  norm_num
  ring

theorem aux_ne_zero_lem_897 (n : ℕ) (γ : SL(2, ℤ)) (τ : ℍ) : aux_sym_9700 n γ τ ≠ 0 := by
  unfold aux_sym_9700
  refine mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))) (zpow_ne_zero _ (UpperHalfPlane.denom_ne_zero _ _))

abbrev aux_sym_9917 (n : ℕ) : Subgroup (GL (Fin 2) ℝ) := ConjAct.toConjAct (aux_sym_533 n)⁻¹ • 𝒮ℒ

abbrev aux_sym_2117 (n : ℕ) : Type := 𝒮ℒ ⧸ (aux_sym_9917 n).subgroupOf 𝒮ℒ

def aux_sym_2639 : ModularForm 𝒮ℒ 12 := ModularForm.mcast (by norm_num) (E₄.pow 3)

def auxDef_1517 : ModularForm 𝒮ℒ 12 := (CuspForm.discriminant : ModularForm 𝒮ℒ 12)

def aux_sym_8003 (y : ℂ) : ModularForm 𝒮ℒ 12 := aux_sym_2639 - y • auxDef_1517

theorem aux_eq_lem_7204 (w : ℍ) : aux_sym_2639 w = E₄ w ^ 3 := by
  have h : ⇑aux_sym_2639 = ⇑(E₄.pow 3) := ModularForm.coe_mcast _ _
  rw [h, ModularForm.coe_pow, Pi.pow_apply]

theorem aux_eq_lem_1555 (w : ℍ) : auxDef_1517 w = discriminant w := rfl

theorem eq_of_complex_lem_847 (y : ℂ) (w : ℍ) : aux_sym_8003 y w = discriminant w * (aux_sym_1422.aux_sym_8934 w - y) := by
  have h1 : aux_sym_8003 y w = aux_sym_2639 w - y * auxDef_1517 w := rfl
  rw [h1, aux_eq_lem_7204, aux_eq_lem_1555, ← aux_sym_1422.aux_eq_lem_13464]
  ring

def aux_sym_9137 {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F 𝒮ℒ 12] (f : F) (n : ℕ) (q : aux_sym_2117 n)
    (τ : ℍ) : ℂ :=
  quotientFunc (ModularForm.translate f (aux_sym_533 n)) q τ

def matrixDef_139 (n : ℕ) (γ : SL(2, ℤ)) : aux_sym_2117 n :=
  ⟦⟨Matrix.SpecialLinearGroup.mapGL ℝ γ, ⟨γ, rfl⟩⟩⟧

theorem rep (n : ℕ) (q : aux_sym_2117 n) : ∃ γ : SL(2, ℤ), q = matrixDef_139 n γ := by
  induction q using Quotient.inductionOn with
  | h h =>
    obtain ⟨_, ⟨γ, rfl⟩⟩ := h
    exact ⟨γ, rfl⟩

theorem eq_of_complex_lem_869 {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F 𝒮ℒ 12] (f : F) (n : ℕ)
    (γ : SL(2, ℤ)) (τ : ℍ) :
    aux_sym_9137 f n (matrixDef_139 n γ) τ = aux_sym_9700 n γ τ * f (aux_sym_533 n • (γ⁻¹ • τ)) := by
  unfold aux_sym_9137 matrixDef_139
  rw [matrix_of_complex_lem, of_complex_lem_601]

theorem eq_of_complex_lem_120 (n : ℕ) (y : ℂ) (q : aux_sym_2117 n) (τ : ℍ) :
    aux_sym_9137 (aux_sym_8003 y) n q τ = aux_sym_9137 aux_sym_2639 n q τ - y * aux_sym_9137 auxDef_1517 n q τ := by
  obtain ⟨γ, rfl⟩ := rep n q
  rw [eq_of_complex_lem_869, eq_of_complex_lem_869, eq_of_complex_lem_869, eq_of_complex_lem_847, aux_eq_lem_7204, aux_eq_lem_1555, ← aux_sym_1422.aux_eq_lem_13464]
  ring

def polyComplexProdDef (n : ℕ) (τ : ℍ) : Polynomial ℂ :=
  letI := Fintype.ofFinite (aux_sym_2117 n)
  ∏ q : aux_sym_2117 n, (Polynomial.C (aux_sym_9137 aux_sym_2639 n q τ) - Polynomial.C (aux_sym_9137 auxDef_1517 n q τ) * Polynomial.X)

theorem norm_eval_eq_of_complex_lem (n : ℕ) (y : ℂ) (τ : ℍ) :
    (ModularForm.norm 𝒮ℒ (ModularForm.translate (aux_sym_8003 y) (aux_sym_533 n))) τ = (polyComplexProdDef n τ).eval y := by
  let _ := Fintype.ofFinite (aux_sym_2117 n)
  rw [ModularForm.coe_norm, Finset.prod_apply, polyComplexProdDef, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun q _ => ?_
  have h := eq_of_complex_lem_120 n y q τ
  unfold aux_sym_9137 at h
  rw [h]
  simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, aux_sym_9137]
  ring

theorem poly_card_le_lem_4 (n : ℕ) (τ : ℍ) : (polyComplexProdDef n τ).natDegree ≤ Nat.card (aux_sym_2117 n) := by
  let _ := Fintype.ofFinite (aux_sym_2117 n)
  rw [Nat.card_eq_fintype_card, polyComplexProdDef]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc _ ≤ ∑ _q : aux_sym_2117 n, 1 := Finset.sum_le_sum fun q _ =>
        (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
    _ = Fintype.card (aux_sym_2117 n) := by simp

theorem poly_eval_of_complex_lem_3 (n : ℕ) (y : ℂ) (q : aux_sym_2117 n) (τ : ℍ) :
    (Polynomial.C (aux_sym_9137 aux_sym_2639 n q τ) - Polynomial.C (aux_sym_9137 auxDef_1517 n q τ) * Polynomial.X).eval y =
      aux_sym_9137 (aux_sym_8003 y) n q τ := by
  rw [eq_of_complex_lem_120]
  simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
  ring

theorem eval_iff_of_complex_lem_2 (n : ℕ) (τ : ℍ) (y : ℂ) :
    (polyComplexProdDef n τ).eval y = 0 ↔ ∃ γ : SL(2, ℤ), aux_sym_1422.aux_sym_8934 (aux_sym_533 n • (γ⁻¹ • τ)) = y := by
  let _ := Fintype.ofFinite (aux_sym_2117 n)
  rw [polyComplexProdDef, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨q, -, hq⟩
    obtain ⟨γ, rfl⟩ := rep n q
    rw [poly_eval_of_complex_lem_3, eq_of_complex_lem_869, eq_of_complex_lem_847] at hq
    refine ⟨γ, ?_⟩
    rcases mul_eq_zero.mp hq with h | h
    · exact absurd h (aux_ne_zero_lem_897 n γ τ)
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h (discriminant_ne_zero _)
      · exact sub_eq_zero.mp h
  · rintro ⟨γ, hγ⟩
    refine ⟨matrixDef_139 n γ, Finset.mem_univ _, ?_⟩
    rw [poly_eval_of_complex_lem_3, eq_of_complex_lem_869, eq_of_complex_lem_847, hγ, sub_self, mul_zero, mul_zero]

theorem aux_ne_zero_lem_70 (n : ℕ) (τ : ℍ) : polyComplexProdDef n τ ≠ 0 := by
  let _ := Fintype.ofFinite (aux_sym_2117 n)
  rw [polyComplexProdDef, Finset.prod_ne_zero_iff]
  intro q _ h
  obtain ⟨γ, rfl⟩ := rep n q
  have h1 : (Polynomial.C (aux_sym_9137 aux_sym_2639 n (matrixDef_139 n γ) τ) -
      Polynomial.C (aux_sym_9137 auxDef_1517 n (matrixDef_139 n γ) τ) * Polynomial.X).coeff 1 =
        -aux_sym_9137 auxDef_1517 n (matrixDef_139 n γ) τ := by simp
  rw [h, Polynomial.coeff_zero, eq_of_complex_lem_869, aux_eq_lem_1555] at h1
  exact mul_ne_zero (aux_ne_zero_lem_897 n γ τ) (discriminant_ne_zero _) (neg_eq_zero.mp h1.symm)

def aux_sym_349 (n : ℕ) (y : ℂ) : ModularForm 𝒮ℒ ((12 * Nat.card (aux_sym_2117 n) : ℕ) : ℤ) :=
  ModularForm.mcast (by push_cast; ring)
    (ModularForm.norm 𝒮ℒ (ModularForm.translate (aux_sym_8003 y) (aux_sym_533 n)))

def aux_sym_3755 (n k : ℕ) : Polynomial ℂ := Classical.choose (poly_complex_le_lem_7 _ (aux_sym_349 n k))

theorem complex_card_eq_lem_11 (n k : ℕ) (τ : ℍ) :
    (polyComplexProdDef n τ).eval (k : ℂ) = discriminant τ ^ Nat.card (aux_sym_2117 n) * (aux_sym_3755 n k).eval (aux_sym_1422.aux_sym_8934 τ) := by
  rw [← norm_eval_eq_of_complex_lem]
  have h := (Classical.choose_spec (poly_complex_le_lem_7 _ (aux_sym_349 n k))).2 τ
  rw [show aux_sym_349 n k τ = _ from congrFun (ModularForm.coe_mcast _ _) τ] at h
  exact h

def AuxNs3026 (n : ℕ) : Polynomial (Polynomial ℂ) :=
  ∑ k ∈ Finset.range (Nat.card (aux_sym_2117 n) + 1),
    Polynomial.C (aux_sym_3755 n k) *
      (Lagrange.basis (Finset.range (Nat.card (aux_sym_2117 n) + 1)) (fun i : ℕ => (i : ℂ)) k).map
        Polynomial.C

theorem poly_card_of_complex_lem (n : ℕ) (τ : ℍ) (y : ℂ) :
    Polynomial.evalEval (aux_sym_1422.aux_sym_8934 τ) y (AuxNs3026 n) =
      (polyComplexProdDef n τ).eval y / discriminant τ ^ Nat.card (aux_sym_2117 n) := by
  have hΔ : discriminant τ ^ Nat.card (aux_sym_2117 n) ≠ 0 := pow_ne_zero _ (discriminant_ne_zero τ)
  set R := polyComplexProdDef n τ * Polynomial.C (discriminant τ ^ Nat.card (aux_sym_2117 n))⁻¹ with hR
  have aux_sym_8921 : R.degree < ((Finset.range (Nat.card (aux_sym_2117 n) + 1)).card : WithBot ℕ) := by
    rw [Finset.card_range]
    refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
    refine lt_of_le_of_lt (add_le_add (Polynomial.degree_le_natDegree)
      Polynomial.degree_C_le) ?_
    rw [add_zero]
    exact_mod_cast Nat.lt_succ_of_le (poly_card_le_lem_4 n τ)
  have hinj : Set.InjOn (fun i : ℕ => (i : ℂ)) (Finset.range (Nat.card (aux_sym_2117 n) + 1) : Set ℕ) :=
    fun a _ b _ h => Nat.cast_injective h
  have hL := Lagrange.eq_interpolate hinj aux_sym_8921
  have aux_sym_6589 : (fun i : ℕ => R.eval (i : ℂ)) = fun i => (aux_sym_3755 n i).eval (aux_sym_1422.aux_sym_8934 τ) := by
    funext i
    rw [hR, Polynomial.eval_mul, Polynomial.eval_C, complex_card_eq_lem_11]
    field_simp
  rw [aux_sym_6589] at hL
  have h2 : Polynomial.evalEval (aux_sym_1422.aux_sym_8934 τ) y (AuxNs3026 n) =
      (Lagrange.interpolate (Finset.range (Nat.card (aux_sym_2117 n) + 1)) (fun i : ℕ => (i : ℂ))
        fun i => (aux_sym_3755 n i).eval (aux_sym_1422.aux_sym_8934 τ)).eval y := by
    rw [Lagrange.interpolate_apply, AuxNs3026, Polynomial.eval_finsetSum, Polynomial.evalEval,
      Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Polynomial.eval_map]
  rw [h2, ← hL, hR, Polynomial.eval_mul, Polynomial.eval_C, div_eq_mul_inv]

theorem aux_lem_25830 : aux_sym_1422.J.polyComplexDef_5 := by
  intro N hN
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  refine ⟨AuxNs3026 n, ?_, fun x y => ?_⟩
  · intro h0
    apply aux_ne_zero_lem_70 n UpperHalfPlane.I
    refine Polynomial.funext fun y => ?_
    have h := poly_card_of_complex_lem n UpperHalfPlane.I y
    rw [h0] at h
    simp only [Polynomial.evalEval, Polynomial.eval_zero] at h
    rw [Polynomial.eval_zero]
    exact (div_eq_zero_iff.mp h.symm).resolve_right
      (pow_ne_zero _ (discriminant_ne_zero _))
  · have hΔ : ∀ τ : ℍ, discriminant τ ^ Nat.card (aux_sym_2117 n) ≠ 0 :=
      fun τ => pow_ne_zero _ (discriminant_ne_zero τ)
    constructor
    · intro h
      obtain ⟨τ, rfl⟩ := aux_sym_1422.J.aux_lem_4689 x
      rw [poly_card_of_complex_lem, div_eq_zero_iff, or_iff_left (hΔ τ), eval_iff_of_complex_lem_2] at h
      obtain ⟨γ, hγ⟩ := h
      refine ⟨γ⁻¹ • τ, aux_sym_533 n • (γ⁻¹ • τ), complex_eq_lem_240 n _, ?_, hγ.symm⟩
      exact ((aux_sym_1422.J.MatrixComplexNs16.matrix_complex_eq_lem_4 γ⁻¹ τ).1).symm
    · rintro ⟨σ, σ', hσ', rfl, rfl⟩
      rw [poly_card_of_complex_lem, div_eq_zero_iff, or_iff_left (hΔ σ), eval_iff_of_complex_lem_2]
      refine ⟨1, ?_⟩
      have h1 : aux_sym_533 n • ((1 : SL(2, ℤ))⁻¹ • σ) = σ' := by
        apply UpperHalfPlane.ext
        rw [inv_one, one_smul, complex_eq_lem_240, hσ']
      rw [h1]

end

end aux_sym_1422.J.PolyPowerSeriesNs4

namespace aux_sym_1422.J

theorem aux_lem_26721 : aux_sym_1422.J.polyComplexEvalDef_2 := PolyPowerSeriesNs4.poly_complex_le_lem_7

theorem aux_lem_23684 : aux_sym_1422.J.polyComplexDef_5 := PolyPowerSeriesNs4.aux_lem_25830

theorem aux_lem_16344 : aux_sym_1422.J.aux_sym_5891 := ⟨aux_lem_26721, aux_lem_23684⟩

end aux_sym_1422.J
