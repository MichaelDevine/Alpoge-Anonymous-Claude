import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2352PolyDiscrCoeff
import Proofs.ArtinGalois.PolynomialRingsNs1996Zmod58

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TensorLiouvilleNs66.PolynomialRingsNs1996.MatrixLinearNs1422

open UpperHalfPlane ModularForm PolynomialRingsNs360.J.MatrixLinearNs2352
open scoped MatrixGroups Pointwise

noncomputable section

def suppSumDef (N : ℕ) (γ : SL(2, ℤ)) : ZMod N × ZMod N :=
  (((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ZMod N), ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ZMod N))

theorem matrix_eq_lem_1902 (g : SL(2, ℤ)) :
    ((Matrix.SpecialLinearGroup.mapGL ℝ g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of fun i j => (((g : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ℝ) := by
  ext i j
  rfl

theorem matrix_mem_lem_92 (n : ℕ) (δ : SL(2, ℤ))
    (h : ((n + 1 : ℕ) : ℤ) ∣ (δ : Matrix (Fin 2) (Fin 2) ℤ) 1 0) :
    Matrix.SpecialLinearGroup.mapGL ℝ δ ∈ CoreArithmeticNs3620 n := by
  obtain ⟨c, hc⟩ := h
  have diff_det_eq_of_matrix_lem_6 : (δ : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := δ.2
  rw [Matrix.det_fin_two, hc] at diff_det_eq_of_matrix_lem_6
  let δ' : SL(2, ℤ) := ⟨!![(δ : Matrix (Fin 2) (Fin 2) ℤ) 0 0,
      ((n + 1 : ℕ) : ℤ) * (δ : Matrix (Fin 2) (Fin 2) ℤ) 0 1; c, (δ : Matrix (Fin 2) (Fin 2) ℤ) 1 1],
    by rw [Matrix.det_fin_two_of]; linear_combination diff_det_eq_of_matrix_lem_6⟩
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv, ConjAct.toConjAct_smul]
  refine ⟨δ', ?_⟩
  rw [eq_mul_inv_iff_mul_eq]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, matrix_eq_lem_1902, matrix_eq_lem_1902, matrix_det_lt_lem_2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [δ', Matrix.mul_apply, Fin.sum_univ_two, hc] <;> ring

theorem matrix_linear_eq_lem_5270 (n : ℕ) (γ γ' : SL(2, ℤ)) (h : suppSumDef (n + 1) γ = suppSumDef (n + 1) γ') :
    IsMatrixExistsPred82 n γ = IsMatrixExistsPred82 n γ' := by
  unfold IsMatrixExistsPred82
  refine QuotientGroup.eq.mpr ?_
  rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, ← map_inv, ← map_mul]
  apply matrix_mem_lem_92
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [suppSumDef, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  push_cast
  rw [← h1, ← h2]
  ring

theorem inj_card_le_lem_2 (n : ℕ) : Nat.card (CoreArithmeticNs842 n) ≤ (n + 1) ^ 2 := by
  have hinj : Function.Injective
      (fun q : CoreArithmeticNs842 n => suppSumDef (n + 1) (Classical.choose (rep n q))) := by
    intro q q' hq
    calc q = IsMatrixExistsPred82 n (Classical.choose (rep n q)) := Classical.choose_spec (rep n q)
      _ = IsMatrixExistsPred82 n (Classical.choose (rep n q')) := matrix_linear_eq_lem_5270 n _ _ hq
      _ = q' := (Classical.choose_spec (rep n q')).symm
  have h := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_prod, Nat.card_zmod] at h
  rw [sq]
  exact h

theorem poly_nat_deg_eq_lem_28 (a b : ℂ) (hb : b ≠ 0) :
    (Polynomial.C a - Polynomial.C b * Polynomial.X).natDegree = 1 ∧
      (Polynomial.C a - Polynomial.C b * Polynomial.X).leadingCoeff = -b := by
  have e : Polynomial.C a - Polynomial.C b * Polynomial.X =
      Polynomial.C (-b) * Polynomial.X + Polynomial.C a := by
    rw [Polynomial.C_neg]; ring
  rw [e]
  exact ⟨Polynomial.natDegree_linear (neg_ne_zero.mpr hb),
    Polynomial.leadingCoeff_linear (neg_ne_zero.mpr hb)⟩

theorem matrix_linear_ne_zero_lem_446 (n : ℕ) (q : CoreArithmeticNs842 n) (τ : ℍ) : matrixMatrixDef_250 discrDef n q τ ≠ 0 := by
  obtain ⟨γ, rfl⟩ := rep n q
  rw [matrix_linear_eq_lem_11026, discr_eq_lem_6]
  exact mul_ne_zero (matrix_linear_ne_zero_lem_646 n γ τ) (discriminant_ne_zero _)

theorem card_coeff_ne_zero_lem (n : ℕ) (τ : ℍ) : (polyDef_54 n τ).coeff (Nat.card (CoreArithmeticNs842 n)) ≠ 0 := by
  let _ := Fintype.ofFinite (CoreArithmeticNs842 n)
  have hd : ∀ q : CoreArithmeticNs842 n, (Polynomial.C (matrixMatrixDef_250 PolynomialRingsNs606 n q τ) - Polynomial.C (matrixMatrixDef_250 discrDef n q τ) *
      Polynomial.X).natDegree = 1 ∧ (Polynomial.C (matrixMatrixDef_250 PolynomialRingsNs606 n q τ) - Polynomial.C (matrixMatrixDef_250 discrDef n q τ) *
      Polynomial.X).leadingCoeff = -matrixMatrixDef_250 discrDef n q τ := fun q => poly_nat_deg_eq_lem_28 _ _ (matrix_linear_ne_zero_lem_446 n q τ)
  have coeff_ne_zero_of_val_lem : ∀ q ∈ (Finset.univ : Finset (CoreArithmeticNs842 n)), (Polynomial.C (matrixMatrixDef_250 PolynomialRingsNs606 n q τ) -
      Polynomial.C (matrixMatrixDef_250 discrDef n q τ) * Polynomial.X) ≠ 0 := by
    intro q _ h0
    have := (hd q).1
    rw [h0, Polynomial.natDegree_zero] at this
    exact zero_ne_one this
  have IsPolyCoeffNatDegLePred6 : (polyDef_54 n τ).natDegree = Nat.card (CoreArithmeticNs842 n) := by
    rw [polyDef_54, Polynomial.natDegree_prod _ _ coeff_ne_zero_of_val_lem, Nat.card_eq_fintype_card]
    simp [fun q => (hd q).1]
  rw [← IsPolyCoeffNatDegLePred6, Polynomial.coeff_natDegree, polyDef_54, Polynomial.leadingCoeff_prod,
    Finset.prod_ne_zero_iff]
  intro q _
  rw [(hd q).2]
  exact neg_ne_zero.mpr (matrix_linear_ne_zero_lem_446 n q τ)

theorem discr_card_coeff_eq_lem (n : ℕ) (τ : ℍ) (i : ℕ) :
    ((MatrixLinearNs1182 n).coeff i).eval (PolynomialRingsNs360.discrDef_12 τ) =
      (polyDef_54 n τ).coeff i * (discriminant τ ^ Nat.card (CoreArithmeticNs842 n))⁻¹ := by
  have e : (MatrixLinearNs1182 n).map (Polynomial.evalRingHom (PolynomialRingsNs360.discrDef_12 τ)) =
      polyDef_54 n τ * Polynomial.C (discriminant τ ^ Nat.card (CoreArithmeticNs842 n))⁻¹ := by
    apply Polynomial.funext
    intro y
    rw [Polynomial.map_evalRingHom_eval, poly_discr_card_eq_lem, Polynomial.eval_mul, Polynomial.eval_C,
      div_eq_mul_inv]
  have := congrArg (fun p => Polynomial.coeff p i) e
  simp only [Polynomial.coeff_map, Polynomial.coe_evalRingHom, Polynomial.coeff_mul_C] at this
  exact this

theorem poly_card_coeff_exists_lem_2 (x : ℂ) : ∃ τ : ℍ, PolynomialRingsNs360.discrDef_12 τ = x := PolynomialRingsNs360.J.matrix_linear_mem_lem_374 x

theorem poly_card_coeff_ne_zero_lem (n : ℕ) : ∃ c : ℂ, c ≠ 0 ∧ (MatrixLinearNs1182 n).coeff (Nat.card (CoreArithmeticNs842 n)) = Polynomial.C c := by
  set p := (MatrixLinearNs1182 n).coeff (Nat.card (CoreArithmeticNs842 n))
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ x : ℂ, p.eval x ≠ 0 := by
    intro x
    obtain ⟨τ, rfl⟩ := poly_card_coeff_exists_lem_2 x
    rw [discr_card_coeff_eq_lem]
    exact mul_ne_zero (card_coeff_ne_zero_lem n τ) (inv_ne_zero (pow_ne_zero _ (discriminant_ne_zero τ)))
  have h0 : p.natDegree = 0 := by
    by_contra h
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root p (by
      rw [Polynomial.degree_eq_natDegree (fun h' => by rw [h'] at h; exact h rfl)]
      exact_mod_cast h)
    exact witt_subspace_prop_of_mvpoly_poly_lem_138 z (by rw [Polynomial.IsRoot.def] at hz; exact hz)
  refine ⟨p.coeff 0, ?_, Polynomial.eq_C_of_natDegree_eq_zero h0⟩
  intro hc
  apply witt_subspace_prop_of_mvpoly_poly_lem_138 0
  rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, Polynomial.eval_C]

theorem poly_card_coeff_le_lem_2 (n : ℕ) : (MatrixLinearNs1182 n).natDegree ≤ Nat.card (CoreArithmeticNs842 n) := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro i hi
  apply Polynomial.funext
  intro x
  obtain ⟨τ, rfl⟩ := poly_card_coeff_exists_lem_2 x
  rw [discr_card_coeff_eq_lem, Polynomial.eval_zero,
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (card_nat_deg_le_lem_2 n τ) (by exact_mod_cast hi)),
    zero_mul]

theorem poly_card_coeff_iff_lem_2 (n i : ℕ) : ((MatrixLinearNs1182 n).coeff i).natDegree ≤ Nat.card (CoreArithmeticNs842 n) := by
  rw [MatrixLinearNs1182, Polynomial.finsetSum_coeff]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
  refine (Polynomial.natDegree_mul_C_le _ _).trans ?_
  exact (Classical.choose_spec (discr_eq_of_poly_nat_deg_lem _ (WittSubspaceNs70 n k))).1

theorem poly_iff_lem_8 (n : ℕ) (x y : ℂ) :
    Polynomial.evalEval x y (MatrixLinearNs1182 n) = 0 ↔ PolynomialRingsNs360.IsPolynomialRingsExistsPred266 (n + 1) x y := by
  have hΔ : ∀ τ : ℍ, discriminant τ ^ Nat.card (CoreArithmeticNs842 n) ≠ 0 :=
    fun τ => pow_ne_zero _ (discriminant_ne_zero τ)
  constructor
  · intro h
    obtain ⟨τ, rfl⟩ := PolynomialRingsNs360.J.matrix_linear_mem_lem_374 x
    rw [poly_discr_card_eq_lem, div_eq_zero_iff, or_iff_left (hΔ τ), matrix_linear_eq_lem_12428] at h
    obtain ⟨γ, hγ⟩ := h
    refine ⟨γ⁻¹ • τ, matrixDef_32 n • (γ⁻¹ • τ), ?_, ?_, hγ.symm⟩
    · exact det_eq_lem_122 n _
    · exact ((PolynomialRingsNs360.J.CoreArithmeticNs3272.discr_matrix_eq_lem γ⁻¹ τ).1).symm
  · rintro ⟨σ, σ', hσ', rfl, rfl⟩
    rw [poly_discr_card_eq_lem, div_eq_zero_iff, or_iff_left (hΔ σ), matrix_linear_eq_lem_12428]
    refine ⟨1, ?_⟩
    have h1 : matrixDef_32 n • ((1 : SL(2, ℤ))⁻¹ • σ) = σ' := by
      apply UpperHalfPlane.ext
      rw [inv_one, one_smul, det_eq_lem_122, hσ']
    rw [h1]

theorem matrix_linear_exists_lem_1452 : TensorLiouvilleNs66.PolynomialRingsNs1996.AbelianHeightsNs24 := by
  intro N hN
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨c, hc0, hc⟩ := poly_card_coeff_ne_zero_lem n
  have IsPolyCoeffNatDegLePred6 : (MatrixLinearNs1182 n).natDegree = Nat.card (CoreArithmeticNs842 n) := by
    refine le_antisymm (poly_card_coeff_le_lem_2 n) (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [hc]
    exact Polynomial.C_ne_zero.mpr hc0
  refine ⟨Nat.card (CoreArithmeticNs842 n), MatrixLinearNs1182 n * Polynomial.C (Polynomial.C c⁻¹), ?_, ?_, ?_, ?_, ?_⟩
  · calc Nat.card (CoreArithmeticNs842 n) ≤ (n + 1) ^ 2 := inj_card_le_lem_2 n
      _ ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos n) (by norm_num)
  · rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      Polynomial.leadingCoeff, IsPolyCoeffNatDegLePred6, hc, ← Polynomial.C_mul, mul_inv_cancel₀ hc0, Polynomial.C_1]
  · exact (Polynomial.natDegree_mul_C_le _ _).trans (poly_card_coeff_le_lem_2 n)
  · intro i
    rw [Polynomial.coeff_mul_C]
    exact (Polynomial.natDegree_mul_C_le _ _).trans (poly_card_coeff_iff_lem_2 n i)
  · intro x y
    rw [Polynomial.evalEval_mul, Polynomial.evalEval_C, Polynomial.eval_C,
      mul_eq_zero, or_iff_left (inv_ne_zero hc0)]
    exact poly_iff_lem_8 n x y

end

end TensorLiouvilleNs66.PolynomialRingsNs1996.MatrixLinearNs1422
