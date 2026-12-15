import Mathlib
import Proofs.MatrixLinear.JMatrixLinearNs120
import Proofs.CoreArithmetic.CoreArithmeticNs3272DiscrDiffOn

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.J.MatrixLinearNs2352

open UpperHalfPlane ModularForm SlashInvariantForm
open scoped MatrixGroups Pointwise

noncomputable section


theorem poly_discr_coeff_exists_lem (n : ℕ) : (PowerSeries.coeff 0) (qExpansion 1 ⇑(E₄.pow n)) = 1 := by
  rw [ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL, PowerSeries.coeff_zero_eq_constantCoeff,
    map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff,
    EisensteinSeries.E_qExpansion_coeff_zero (by norm_num : 3 ≤ 4) ⟨2, rfl⟩, one_pow]

theorem discr_eq_of_poly_nat_deg_lem : ∀ (m : ℕ) (f : ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ)), ∃ P : Polynomial ℂ,
    P.natDegree ≤ m ∧ ∀ τ : ℍ, f τ = discriminant τ ^ m * P.eval (PolynomialRingsNs360.discrDef_12 τ) := by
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
    have h_closed_hyp_24 : ⇑E = ⇑(E₄.pow (3 * (m + 1))) := coe_mcast _ _
    let g : ModularForm 𝒮ℒ ((12 * (m + 1) : ℕ) : ℤ) := f - c • E
    have hg0 : (PowerSeries.coeff 0) (qExpansion 1 ⇑g) = 0 := by
      have h1 : ⇑g = ⇑f - ⇑(c • E) := rfl
      rw [h1, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL f (c • E),
        FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c E,
        map_sub, PowerSeries.coeff_smul, h_closed_hyp_24, poly_discr_coeff_exists_lem, smul_eq_mul, mul_one, ← hc, sub_self]
    let g' := CuspForm.discriminantEquiv (ModularForm.toCuspForm g hg0)
    let h' : ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ) := ModularForm.mcast (by push_cast; ring) g'
    obtain ⟨P', IsPolyCoeffNatDegLePred6, hP'⟩ := ih h'
    refine ⟨Polynomial.C c * Polynomial.X ^ (m + 1) + P', ?_, fun τ => ?_⟩
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (IsPolyCoeffNatDegLePred6.trans (Nat.le_succ m)))
      exact Polynomial.natDegree_C_mul_X_pow_le c (m + 1)
    · have hgt : g τ = discriminant τ * h' τ := by
        rw [show h' τ = g' τ from congrFun (coe_mcast _ _) τ,
          ModularForm.discriminant_mul_discriminantEquiv_apply, ModularForm.toCuspForm_apply]
      have hf : f τ = g τ + c * E τ := by
        show f τ = (f τ - c * E τ) + c * E τ
        ring
      have hE : E τ = (PolynomialRingsNs360.discrDef_12 τ * discriminant τ) ^ (m + 1) := by
        rw [h_closed_hyp_24, ModularForm.coe_pow, Pi.pow_apply, PolynomialRingsNs360.discr_eq_lem_78, ← pow_mul]
      rw [hf, hgt, hP' τ, hE]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X]
      ring


def matrixDetDef_12 (n : ℕ) : GL (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![((n + 1 : ℕ) : ℚ), 0; 0, 1]
    (by simp [Matrix.det_fin_two_of]; positivity)

def matrixDef_32 (n : ℕ) : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) (matrixDetDef_12 n)

theorem matrix_det_lt_lem_2 (n : ℕ) : (matrixDef_32 n : Matrix (Fin 2) (Fin 2) ℝ) = !![((n + 1 : ℕ) : ℝ), 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixDef_32, matrixDetDef_12, Matrix.GeneralLinearGroup.map]

theorem matrix_det_lt_lem_8 (n : ℕ) : ((matrixDef_32 n).det : ℝ) = ((n + 1 : ℕ) : ℝ) := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, matrix_det_lt_lem_2, Matrix.det_fin_two_of]; ring

theorem det_lt_lem_12 (n : ℕ) : 0 < ((matrixDef_32 n).det : ℝ) := by
  rw [matrix_det_lt_lem_8]; positivity

instance abelian_heights_le_of_abs_lem (n : ℕ) : (ConjAct.toConjAct (matrixDef_32 n)⁻¹ • 𝒮ℒ).IsArithmetic := by
  have h := Subgroup.IsArithmetic.conj 𝒮ℒ (matrixDetDef_12 n)⁻¹
  rwa [map_inv] at h

theorem det_eq_lem_122 (n : ℕ) (w : ℍ) : ((matrixDef_32 n • w : ℍ) : ℂ) = ((n + 1 : ℕ) : ℂ) * (w : ℂ) := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (det_lt_lem_12 n)]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, matrix_det_lt_lem_2]

theorem matrix_linear_eq_lem_7340 (n : ℕ) (z : ℂ) : UpperHalfPlane.σ (matrixDef_32 n) z = z := by
  have h := det_lt_lem_12 n
  rw [Matrix.GeneralLinearGroup.val_det_apply] at h
  simp [UpperHalfPlane.σ, h]

theorem matrix_linear_eq_lem_12588 (n : ℕ) (w : ℂ) : UpperHalfPlane.denom (matrixDef_32 n) w = 1 := by
  simp [UpperHalfPlane.denom, matrix_det_lt_lem_2]

def MvpolyPolyStruct378 (n : ℕ) (γ : SL(2, ℤ)) (τ : ℍ) : ℂ :=
  ((n + 1 : ℕ) : ℂ) ^ 11 * UpperHalfPlane.denom (γ⁻¹ : SL(2, ℤ)) τ ^ (-12 : ℤ)

theorem matrix_dvd_lem {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F 𝒮ℒ 12] (f : F) (n : ℕ)
    (γ : SL(2, ℤ)) (τ : ℍ) :
    quotientFunc (ModularForm.translate f (matrixDef_32 n))
        (⟦⟨Matrix.SpecialLinearGroup.mapGL ℝ γ, ⟨γ, rfl⟩⟩⟧ :
          𝒮ℒ ⧸ (ConjAct.toConjAct (matrixDef_32 n)⁻¹ • 𝒮ℒ).subgroupOf 𝒮ℒ) τ =
      ((⇑f ∣[(12 : ℤ)] matrixDef_32 n) ∣[(12 : ℤ)] γ⁻¹) τ := by
  rw [quotientFunc_mk, ModularForm.coe_translate]
  show ((⇑f ∣[(12 : ℤ)] matrixDef_32 n) ∣[(12 : ℤ)] (Matrix.SpecialLinearGroup.mapGL ℝ γ)⁻¹) τ = _
  rw [← map_inv]
  rfl

theorem matrix_linear_dvd_lem_60 {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F 𝒮ℒ 12] (f : F) (n : ℕ)
    (γ : SL(2, ℤ)) (τ : ℍ) :
    ((⇑f ∣[(12 : ℤ)] matrixDef_32 n) ∣[(12 : ℤ)] γ⁻¹) τ =
      MvpolyPolyStruct378 n γ τ * f (matrixDef_32 n • (γ⁻¹ • τ)) := by
  rw [ModularForm.SL_slash_apply, ModularForm.slash_apply, matrix_linear_eq_lem_7340, matrix_linear_eq_lem_12588, matrix_det_lt_lem_8, MvpolyPolyStruct378]
  have h : |((n + 1 : ℕ) : ℝ)| = ((n + 1 : ℕ) : ℝ) := abs_of_pos (by positivity)
  rw [h]
  norm_num
  ring

theorem matrix_linear_ne_zero_lem_646 (n : ℕ) (γ : SL(2, ℤ)) (τ : ℍ) : MvpolyPolyStruct378 n γ τ ≠ 0 := by
  unfold MvpolyPolyStruct378
  refine mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))) (zpow_ne_zero _ (UpperHalfPlane.denom_ne_zero _ _))

abbrev CoreArithmeticNs3620 (n : ℕ) : Subgroup (GL (Fin 2) ℝ) := ConjAct.toConjAct (matrixDef_32 n)⁻¹ • 𝒮ℒ

abbrev CoreArithmeticNs842 (n : ℕ) : Type := 𝒮ℒ ⧸ (CoreArithmeticNs3620 n).subgroupOf 𝒮ℒ

def PolynomialRingsNs606 : ModularForm 𝒮ℒ 12 := ModularForm.mcast (by norm_num) (E₄.pow 3)

def discrDef : ModularForm 𝒮ℒ 12 := (CuspForm.discriminant : ModularForm 𝒮ℒ 12)

def MatrixLinearNs2076 (y : ℂ) : ModularForm 𝒮ℒ 12 := PolynomialRingsNs606 - y • discrDef

theorem matrix_linear_eq_lem_6154 (w : ℍ) : PolynomialRingsNs606 w = E₄ w ^ 3 := by
  have h : ⇑PolynomialRingsNs606 = ⇑(E₄.pow 3) := ModularForm.coe_mcast _ _
  rw [h, ModularForm.coe_pow, Pi.pow_apply]

theorem discr_eq_lem_6 (w : ℍ) : discrDef w = discriminant w := rfl

theorem discr_eq_lem_72 (y : ℂ) (w : ℍ) : MatrixLinearNs2076 y w = discriminant w * (PolynomialRingsNs360.discrDef_12 w - y) := by
  have h1 : MatrixLinearNs2076 y w = PolynomialRingsNs606 w - y * discrDef w := rfl
  rw [h1, matrix_linear_eq_lem_6154, discr_eq_lem_6, ← PolynomialRingsNs360.discr_eq_lem_78]
  ring

def matrixMatrixDef_250 {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F 𝒮ℒ 12] (f : F) (n : ℕ) (q : CoreArithmeticNs842 n)
    (τ : ℍ) : ℂ :=
  quotientFunc (ModularForm.translate f (matrixDef_32 n)) q τ

def IsMatrixExistsPred82 (n : ℕ) (γ : SL(2, ℤ)) : CoreArithmeticNs842 n :=
  ⟦⟨Matrix.SpecialLinearGroup.mapGL ℝ γ, ⟨γ, rfl⟩⟩⟧

theorem rep (n : ℕ) (q : CoreArithmeticNs842 n) : ∃ γ : SL(2, ℤ), q = IsMatrixExistsPred82 n γ := by
  induction q using Quotient.inductionOn with
  | h h =>
    obtain ⟨_, ⟨γ, rfl⟩⟩ := h
    exact ⟨γ, rfl⟩

theorem matrix_linear_eq_lem_11026 {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F 𝒮ℒ 12] (f : F) (n : ℕ)
    (γ : SL(2, ℤ)) (τ : ℍ) :
    matrixMatrixDef_250 f n (IsMatrixExistsPred82 n γ) τ = MvpolyPolyStruct378 n γ τ * f (matrixDef_32 n • (γ⁻¹ • τ)) := by
  unfold matrixMatrixDef_250 IsMatrixExistsPred82
  rw [matrix_dvd_lem, matrix_linear_dvd_lem_60]

theorem matrix_linear_eq_lem_1506 (n : ℕ) (y : ℂ) (q : CoreArithmeticNs842 n) (τ : ℍ) :
    matrixMatrixDef_250 (MatrixLinearNs2076 y) n q τ = matrixMatrixDef_250 PolynomialRingsNs606 n q τ - y * matrixMatrixDef_250 discrDef n q τ := by
  obtain ⟨γ, rfl⟩ := rep n q
  rw [matrix_linear_eq_lem_11026, matrix_linear_eq_lem_11026, matrix_linear_eq_lem_11026, discr_eq_lem_72, matrix_linear_eq_lem_6154, discr_eq_lem_6, ← PolynomialRingsNs360.discr_eq_lem_78]
  ring

def polyDef_54 (n : ℕ) (τ : ℍ) : Polynomial ℂ :=
  letI := Fintype.ofFinite (CoreArithmeticNs842 n)
  ∏ q : CoreArithmeticNs842 n, (Polynomial.C (matrixMatrixDef_250 PolynomialRingsNs606 n q τ) - Polynomial.C (matrixMatrixDef_250 discrDef n q τ) * Polynomial.X)

theorem matrix_linear_eq_lem_5540 (n : ℕ) (y : ℂ) (τ : ℍ) :
    (ModularForm.norm 𝒮ℒ (ModularForm.translate (MatrixLinearNs2076 y) (matrixDef_32 n))) τ = (polyDef_54 n τ).eval y := by
  let _ := Fintype.ofFinite (CoreArithmeticNs842 n)
  rw [ModularForm.coe_norm, Finset.prod_apply, polyDef_54, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun q _ => ?_
  have h := matrix_linear_eq_lem_1506 n y q τ
  unfold matrixMatrixDef_250 at h
  rw [h]
  simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, matrixMatrixDef_250]
  ring

theorem card_nat_deg_le_lem_2 (n : ℕ) (τ : ℍ) : (polyDef_54 n τ).natDegree ≤ Nat.card (CoreArithmeticNs842 n) := by
  let _ := Fintype.ofFinite (CoreArithmeticNs842 n)
  rw [Nat.card_eq_fintype_card, polyDef_54]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc _ ≤ ∑ _q : CoreArithmeticNs842 n, 1 := Finset.sum_le_sum fun q _ =>
        (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
    _ = Fintype.card (CoreArithmeticNs842 n) := by simp

theorem poly_eq_lem_294 (n : ℕ) (y : ℂ) (q : CoreArithmeticNs842 n) (τ : ℍ) :
    (Polynomial.C (matrixMatrixDef_250 PolynomialRingsNs606 n q τ) - Polynomial.C (matrixMatrixDef_250 discrDef n q τ) * Polynomial.X).eval y =
      matrixMatrixDef_250 (MatrixLinearNs2076 y) n q τ := by
  rw [matrix_linear_eq_lem_1506]
  simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
  ring

theorem matrix_linear_eq_lem_12428 (n : ℕ) (τ : ℍ) (y : ℂ) :
    (polyDef_54 n τ).eval y = 0 ↔ ∃ γ : SL(2, ℤ), PolynomialRingsNs360.discrDef_12 (matrixDef_32 n • (γ⁻¹ • τ)) = y := by
  let _ := Fintype.ofFinite (CoreArithmeticNs842 n)
  rw [polyDef_54, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨q, -, hq⟩
    obtain ⟨γ, rfl⟩ := rep n q
    rw [poly_eq_lem_294, matrix_linear_eq_lem_11026, discr_eq_lem_72] at hq
    refine ⟨γ, ?_⟩
    rcases mul_eq_zero.mp hq with h | h
    · exact absurd h (matrix_linear_ne_zero_lem_646 n γ τ)
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h (discriminant_ne_zero _)
      · exact sub_eq_zero.mp h
  · rintro ⟨γ, hγ⟩
    refine ⟨IsMatrixExistsPred82 n γ, Finset.mem_univ _, ?_⟩
    rw [poly_eq_lem_294, matrix_linear_eq_lem_11026, discr_eq_lem_72, hγ, sub_self, mul_zero, mul_zero]

theorem matrix_linear_ne_zero_lem_54 (n : ℕ) (τ : ℍ) : polyDef_54 n τ ≠ 0 := by
  let _ := Fintype.ofFinite (CoreArithmeticNs842 n)
  rw [polyDef_54, Finset.prod_ne_zero_iff]
  intro q _ h
  obtain ⟨γ, rfl⟩ := rep n q
  have h1 : (Polynomial.C (matrixMatrixDef_250 PolynomialRingsNs606 n (IsMatrixExistsPred82 n γ) τ) -
      Polynomial.C (matrixMatrixDef_250 discrDef n (IsMatrixExistsPred82 n γ) τ) * Polynomial.X).coeff 1 =
        -matrixMatrixDef_250 discrDef n (IsMatrixExistsPred82 n γ) τ := by simp
  rw [h, Polynomial.coeff_zero, matrix_linear_eq_lem_11026, discr_eq_lem_6] at h1
  exact mul_ne_zero (matrix_linear_ne_zero_lem_646 n γ τ) (discriminant_ne_zero _) (neg_eq_zero.mp h1.symm)

def WittSubspaceNs70 (n : ℕ) (y : ℂ) : ModularForm 𝒮ℒ ((12 * Nat.card (CoreArithmeticNs842 n) : ℕ) : ℤ) :=
  ModularForm.mcast (by push_cast; ring)
    (ModularForm.norm 𝒮ℒ (ModularForm.translate (MatrixLinearNs2076 y) (matrixDef_32 n)))

def CoreArithmeticNs1482 (n k : ℕ) : Polynomial ℂ := Classical.choose (discr_eq_of_poly_nat_deg_lem _ (WittSubspaceNs70 n k))

theorem discr_card_eq_lem (n k : ℕ) (τ : ℍ) :
    (polyDef_54 n τ).eval (k : ℂ) = discriminant τ ^ Nat.card (CoreArithmeticNs842 n) * (CoreArithmeticNs1482 n k).eval (PolynomialRingsNs360.discrDef_12 τ) := by
  rw [← matrix_linear_eq_lem_5540]
  have h := (Classical.choose_spec (discr_eq_of_poly_nat_deg_lem _ (WittSubspaceNs70 n k))).2 τ
  rw [show WittSubspaceNs70 n k τ = _ from congrFun (ModularForm.coe_mcast _ _) τ] at h
  exact h

def MatrixLinearNs1182 (n : ℕ) : Polynomial (Polynomial ℂ) :=
  ∑ k ∈ Finset.range (Nat.card (CoreArithmeticNs842 n) + 1),
    Polynomial.C (CoreArithmeticNs1482 n k) *
      (Lagrange.basis (Finset.range (Nat.card (CoreArithmeticNs842 n) + 1)) (fun i : ℕ => (i : ℂ)) k).map
        Polynomial.C

theorem poly_discr_card_eq_lem (n : ℕ) (τ : ℍ) (y : ℂ) :
    Polynomial.evalEval (PolynomialRingsNs360.discrDef_12 τ) y (MatrixLinearNs1182 n) =
      (polyDef_54 n τ).eval y / discriminant τ ^ Nat.card (CoreArithmeticNs842 n) := by
  have hΔ : discriminant τ ^ Nat.card (CoreArithmeticNs842 n) ≠ 0 := pow_ne_zero _ (discriminant_ne_zero τ)
  set R := polyDef_54 n τ * Polynomial.C (discriminant τ ^ Nat.card (CoreArithmeticNs842 n))⁻¹ with hR
  have IsPolyCoeffNatDegLePred6 : R.degree < ((Finset.range (Nat.card (CoreArithmeticNs842 n) + 1)).card : WithBot ℕ) := by
    rw [Finset.card_range]
    refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
    refine lt_of_le_of_lt (add_le_add (Polynomial.degree_le_natDegree)
      Polynomial.degree_C_le) ?_
    rw [add_zero]
    exact_mod_cast Nat.lt_succ_of_le (card_nat_deg_le_lem_2 n τ)
  have hinj : Set.InjOn (fun i : ℕ => (i : ℂ)) (Finset.range (Nat.card (CoreArithmeticNs842 n) + 1) : Set ℕ) :=
    fun a _ b _ h => Nat.cast_injective h
  have hL := Lagrange.eq_interpolate hinj IsPolyCoeffNatDegLePred6
  have core_arithmetic_eq_lem_15176 : (fun i : ℕ => R.eval (i : ℂ)) = fun i => (CoreArithmeticNs1482 n i).eval (PolynomialRingsNs360.discrDef_12 τ) := by
    funext i
    rw [hR, Polynomial.eval_mul, Polynomial.eval_C, discr_card_eq_lem]
    field_simp
  rw [core_arithmetic_eq_lem_15176] at hL
  have h2 : Polynomial.evalEval (PolynomialRingsNs360.discrDef_12 τ) y (MatrixLinearNs1182 n) =
      (Lagrange.interpolate (Finset.range (Nat.card (CoreArithmeticNs842 n) + 1)) (fun i : ℕ => (i : ℂ))
        fun i => (CoreArithmeticNs1482 n i).eval (PolynomialRingsNs360.discrDef_12 τ)).eval y := by
    rw [Lagrange.interpolate_apply, MatrixLinearNs1182, Polynomial.eval_finsetSum, Polynomial.evalEval,
      Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Polynomial.eval_map]
  rw [h2, ← hL, hR, Polynomial.eval_mul, Polynomial.eval_C, div_eq_mul_inv]

theorem matrix_linear_exists_lem_1180 : PolynomialRingsNs360.J.IsPolyIffPred := by
  intro N hN
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  refine ⟨MatrixLinearNs1182 n, ?_, fun x y => ?_⟩
  · intro h0
    apply matrix_linear_ne_zero_lem_54 n UpperHalfPlane.I
    refine Polynomial.funext fun y => ?_
    have h := poly_discr_card_eq_lem n UpperHalfPlane.I y
    rw [h0] at h
    simp only [Polynomial.evalEval, Polynomial.eval_zero] at h
    rw [Polynomial.eval_zero]
    exact (div_eq_zero_iff.mp h.symm).resolve_right
      (pow_ne_zero _ (discriminant_ne_zero _))
  · have hΔ : ∀ τ : ℍ, discriminant τ ^ Nat.card (CoreArithmeticNs842 n) ≠ 0 :=
      fun τ => pow_ne_zero _ (discriminant_ne_zero τ)
    constructor
    · intro h
      obtain ⟨τ, rfl⟩ := PolynomialRingsNs360.J.matrix_linear_mem_lem_374 x
      rw [poly_discr_card_eq_lem, div_eq_zero_iff, or_iff_left (hΔ τ), matrix_linear_eq_lem_12428] at h
      obtain ⟨γ, hγ⟩ := h
      refine ⟨γ⁻¹ • τ, matrixDef_32 n • (γ⁻¹ • τ), det_eq_lem_122 n _, ?_, hγ.symm⟩
      exact ((PolynomialRingsNs360.J.CoreArithmeticNs3272.discr_matrix_eq_lem γ⁻¹ τ).1).symm
    · rintro ⟨σ, σ', hσ', rfl, rfl⟩
      rw [poly_discr_card_eq_lem, div_eq_zero_iff, or_iff_left (hΔ σ), matrix_linear_eq_lem_12428]
      refine ⟨1, ?_⟩
      have h1 : matrixDef_32 n • ((1 : SL(2, ℤ))⁻¹ • σ) = σ' := by
        apply UpperHalfPlane.ext
        rw [inv_one, one_smul, det_eq_lem_122, hσ']
      rw [h1]

end

end PolynomialRingsNs360.J.MatrixLinearNs2352

namespace PolynomialRingsNs360.J

theorem matrix_linear_eq_lem_11298 : PolynomialRingsNs360.J.IsPolyDiscrNatDegExistsPred := MatrixLinearNs2352.discr_eq_of_poly_nat_deg_lem

theorem matrix_linear_eq_lem_9994 : PolynomialRingsNs360.J.IsPolyIffPred := MatrixLinearNs2352.matrix_linear_exists_lem_1180

theorem matrix_linear_eq_lem_7002 : PolynomialRingsNs360.J.IsComplexAnalyticMemPred12 := ⟨matrix_linear_eq_lem_11298, matrix_linear_eq_lem_9994⟩

end PolynomialRingsNs360.J
