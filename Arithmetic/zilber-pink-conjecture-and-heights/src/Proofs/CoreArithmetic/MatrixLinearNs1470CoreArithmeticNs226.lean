import Proofs.MatrixLinear.MatrixLinearNs1136MatrixEq346
import Proofs.MatrixLinear.MatrixLinearNs1270CoreArithmeticEq
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearIff
import Proofs.CoreArithmetic.MatrixLinearNs2372CoreArithmeticEqPart2
import Proofs.MatrixLinear.MatrixLinearNs2372AlgebraMatrixLinearEq
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixEq766
import Proofs.MatrixLinear.MatrixLinearNs2372SubmoduleLe82

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs642.MatrixLinearNs1470
open Matrix Complex CoreArithmeticNs192 Finset MatrixLinearNs642.B MatrixLinearNs642.MatrixLinearNs1136
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 IsMultiplicativeSpectrumPoint Lie artinGaloisDef_1040 arithmeticAction den IsSubmoduleEqPred8 IsAbsExistsPred6 absDef_314 artinGaloisDef_132 toR combinatoricsGraphDef_32 ConvexMeasureNs1540 finrankDef_12 matrixLinearDef_666 norm_sum_le_lem PolynomialRingsNs660 coefficientNorm ArtinGaloisNs94 ArtinGaloisNs1838 ConvexMeasureNs386 matrixMatrixDef_250 ArtinGaloisNs1668 submoduleAbsDef)
open PureShimura (MatrixMatrixSumStruct ad matrix_linear_mem_lem_2370 matrix_linear_nonempty_lem_12 matrix_linear_prop_of_mvpoly_poly_lem_2 matrixLinearDef_510 MatrixLinearNs718 IsFrame IsMatrixLinearEqPred634 SchemesCurvesGaloisNs)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : MatrixMatrixSumStruct n} {J₀ : Fin n → ℝ}

open MatrixLinearNs2372 (toC IsMvpolyPolyMvpolyLePred2 matrixLinearDef_416 co matrixLinearDef_1386 IsPolynomialRingsExistsPred102 slice matrixDef_106 matrixDef_792)

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {Y Y₀ A A' ξ val_fld_48 y : Matrix κ κ ℂ}
def CoreArithmeticNs226 (Y A : Matrix κ κ ℂ) : Prop := Y * A = I • A ∧ A * Y = -(I • A)

theorem core_arithmetic_iff_lem_534 {V : Type} [AddCommGroup V] [Module ℂ V] {v : V} (h : I • v = -(I • v)) : v = 0 :=
  (smul_eq_zero.1 ((add_smul I I v).trans (add_eq_zero_iff_eq_neg.2 h))).resolve_left
    (by rw [← two_mul]; exact mul_ne_zero two_ne_zero I_ne_zero)

theorem core_arithmetic_iff_lem_210 (s : Y * Y = -1) : CoreArithmeticNs226 Y A ↔ Y * A - A * Y = (2 : ℂ) • I • A := by
  refine ⟨fun h => by rw [h.1, h.2, sub_neg_eq_add, two_smul], fun h => ?_⟩
  have e : (2 * I) • (Y * A + A * Y) = 0 := by
    rw [smul_add, ← mul_smul_comm, ← smul_mul_assoc, mul_smul, ← h, mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, s,
      mul_assoc A, s, neg_one_mul, mul_neg_one]
    abel
  have e' := eq_neg_of_add_eq_zero_right ((smul_eq_zero.1 e).resolve_left (mul_ne_zero two_ne_zero I_ne_zero))
  rw [e', sub_neg_eq_add, ← two_smul ℂ] at h
  have e'' := smul_right_injective _ two_ne_zero h
  exact ⟨e'', e'.trans (congrArg Neg.neg e'')⟩

omit [DecidableEq κ] in
theorem CoreArithmeticNs226.mul (h : CoreArithmeticNs226 Y A) (h' : CoreArithmeticNs226 Y A') : A * A' = 0 := core_arithmetic_iff_lem_534 ((show A * (Y * A') = _ by
  rw [h'.1, Matrix.mul_smul]).symm.trans (by rw [← Matrix.mul_assoc, h.2, Matrix.neg_mul, Matrix.smul_mul]))

theorem move (e : ξ + val_fld_48 = y) (p : CoreArithmeticNs226 Y₀ val_fld_48) (q : CoreArithmeticNs226 (-Y₀) ξ) (h : Y * (1 + y) = (1 + y) * Y₀) (u : IsUnit (1 - y * y)) :
    CoreArithmeticNs226 Y₀ A ↔ CoreArithmeticNs226 Y ((1 + ξ) * A * (1 - ξ)) := by
  have witt_subspace_eq_lem_336 : Y₀ * ξ = -(I • ξ) := by rw [← q.1, neg_mul, neg_neg]
  have core_arithmetic_exists_lem_182 : ξ * Y₀ = I • ξ := neg_injective (by rw [← q.2, mul_neg])
  have matrix_linear_eq_lem_6810 : y * Y₀ = -(Y₀ * y) := by rw [← e, add_mul, mul_add, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, p.1, p.2, neg_add, neg_neg]
  rw [show 1 - y * y = (1 + y) * (1 - y) by noncomm_ring] at u
  have u1 := isUnit_of_mul_isUnit_left u
  have core_arithmetic_eq_lem_20322 := isUnit_of_mul_isUnit_right u
  have h' : (1 - y) * Y = Y₀ * (1 - y) := u1.mul_right_cancel (by
    have : y * (y * Y₀) = Y₀ * y * y := by rw [matrix_linear_eq_lem_6810, mul_neg, ← mul_assoc, matrix_linear_eq_lem_6810, neg_mul, neg_neg]
    rw [mul_assoc, h]
    linear_combination (norm := noncomm_ring) -this)
  have a : ∀ A, CoreArithmeticNs226 Y₀ A ↔ CoreArithmeticNs226 Y ((1 + y) * A * (1 - y)) := fun A => and_congr
    (by rw [← mul_assoc, ← mul_assoc, h, ← smul_mul_assoc, core_arithmetic_eq_lem_20322.mul_left_inj, ← mul_smul_comm, mul_assoc, u1.mul_right_inj])
    (by rw [mul_assoc _ _ Y, h', ← mul_assoc, ← smul_mul_assoc, ← neg_mul, core_arithmetic_eq_lem_20322.mul_left_inj, ← mul_smul_comm, ← mul_neg,
      mul_assoc, u1.mul_right_inj])
  have b : ∀ A, CoreArithmeticNs226 Y₀ A → (1 + y) * A * (1 - y) = (1 + ξ) * A * (1 - ξ) := fun A v => by
    rw [← e, ← add_assoc, add_mul _ val_fld_48, p.mul v, add_zero, mul_assoc, mul_assoc, ← sub_sub, mul_sub _ _ val_fld_48, v.mul p, sub_zero]
  refine ⟨fun v => b A v ▸ (a A).1 v, fun v => ?_⟩
  obtain ⟨w, hw⟩ := u1.exists_right_inv
  obtain ⟨w', hw'⟩ := core_arithmetic_eq_lem_20322.exists_left_inv
  obtain ⟨A₁, e1⟩ : ∃ A₁, (1 + y) * A₁ * (1 - y) = (1 + ξ) * A * (1 - ξ) :=
    ⟨w * ((1 + ξ) * A * (1 - ξ) * w'), by rw [← mul_assoc _ w, hw, one_mul, mul_assoc _ w', hw', mul_one]⟩
  have v1 := (a A₁).2 (e1 ▸ v)
  have core_arithmetic_le_lem_4728 : (1 + ξ) * (1 - ξ) = 1 := by linear_combination (norm := noncomm_ring) -q.mul q
  rw [b A₁ v1, (IsUnit.of_mul_eq_one_right _ core_arithmetic_le_lem_4728).mul_left_inj, (IsUnit.of_mul_eq_one _ core_arithmetic_le_lem_4728).mul_right_inj] at e1
  exact e1 ▸ v1
end

theorem matrix_eq_lem_460 (A B : AbelianHeightsNs14 g ℝ) : toC (A * B) = toC A * toC B := Matrix.map_mul (f := ofRealHom)
abbrev matrixDef_724 (L : MatrixMatrixSumStruct n) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ := ad L ℂ fun i => x i
variable (c : CombinatoricsGraphNs30 L J₀ g m)
theorem matrix_eq_lem_1258 (x : Fin n → ℝ) : toC (contDef_18 ℝ c x) = contDef_18 ℂ c fun i => x i := by
  ext p q; simp [toC, complex_analytic_eq_lem_734, Matrix.sum_apply]
theorem core_arithmetic_eq_lem_13532 (x : Fin n → ℝ) (v : Fin n → ℂ) :
    toC (c.matrixLinearDef_28 x) * contDef_18 ℂ c v - contDef_18 ℂ c v * toC (c.matrixLinearDef_28 x) = (2 : ℂ) • contDef_18 ℂ c (matrixDef_724 L x *ᵥ v) := by
  have e : toC (c.matrixLinearDef_28 x) = contDef_18 ℂ c ((2 : ℂ) • fun i => (x i : ℂ)) + submoduleZmodSubmoduleDef ℂ c fun i => c.t i := by
    ext p q; simp [toC, abs_exists_lem_170, complex_analytic_eq_lem_734, sum_eq_lem_630, Matrix.sum_apply, mul_sum, mul_assoc]
  have := matrix_linear_eq_lem_2164 c ((2 : ℂ) • fun i => (x i : ℂ)) v (fun i => c.t i) 0
  rw [map_zero, add_zero, matrix_linear_eq_lem_13338, map_smul (matrixDef_478 L ℂ), smul_mulVec, map_smul _ _ (_ *ᵥ _)] at this
  rw [e]
  exact this
variable {c}
theorem matrix_linear_eq_lem_8626 {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) : toC (artinGaloisDef_132 τ) * toC (artinGaloisDef_132 τ) = -1 := by
  rw [← matrix_eq_lem_460, ((MatrixLinearNs2372.matrix_linear_eq_lem_7998 g).1 τ h).1]
  exact (map_neg ofRealHom.mapMatrix 1).trans (by rw [map_one])
theorem core_arithmetic_iff_lem_366 {τ : ArtinGaloisNs1088 g} {x : Fin n → ℝ} (o : c.ArtinGaloisNs2824 τ x) (v : Fin n → ℂ) :
    CoreArithmeticNs226 (toC (artinGaloisDef_132 τ)) (contDef_18 ℂ c v) ↔ matrixDef_724 L x *ᵥ v = I • v := by
  rw [core_arithmetic_iff_lem_210 (matrix_linear_eq_lem_8626 o.1.1), o.2, core_arithmetic_eq_lem_13532, (smul_right_injective _ two_ne_zero).eq_iff, ← map_smul, (lin_indep_inj_eq_lem_4 c).eq_iff]

def coreArithmeticDef_782 (L : MatrixMatrixSumStruct n) (ζ : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := 1 + ad L ℂ ζ + (2 : ℂ)⁻¹ • (ad L ℂ ζ * ad L ℂ ζ)
theorem core_arithmetic_eq_lem_1258 {ζ : Fin n → ℂ} (h : contDef_18 ℂ c ζ * contDef_18 ℂ c ζ = 0) (v : Fin n → ℂ) :
    contDef_18 ℂ c (coreArithmeticDef_782 L ζ *ᵥ v) = (1 + contDef_18 ℂ c ζ) * contDef_18 ℂ c v * (1 - contDef_18 ℂ c ζ) := by
  rw [coreArithmeticDef_782, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec, map_add, map_add, map_smul, matrix_linear_eq_lem_8188 c ζ (_ *ᵥ _),
    matrix_linear_eq_lem_8188]
  generalize contDef_18 ℂ c ζ = ξ at h
  generalize contDef_18 ℂ c v = A
  rw [show ξ * (ξ * A - A * ξ) - (ξ * A - A * ξ) * ξ = (2 : ℂ) • -(ξ * A * ξ) by
    rw [two_smul]; linear_combination (norm := noncomm_ring) h * A + A * h, inv_smul_smul₀ two_ne_zero]
  noncomm_ring

variable (c) in
theorem split {s : ArtinGaloisNs1088 g} (hs : s ∈ slice c.complexAnalyticDef_2 c.τ₀) : s.IsSymm ∧ ∃ ζ val_fld_48, contDef_18 ℂ c ζ = IsMvpolyPolyMvpolyLePred2 c.τ₀ s ∧
    IsMvpolyPolyMvpolyLePred2 c.τ₀ s + val_fld_48 = toC (matrixLinearDef_416 c.τ₀ s) ∧ CoreArithmeticNs226 (toC (artinGaloisDef_132 c.τ₀)) val_fld_48 ∧ CoreArithmeticNs226 (-toC (artinGaloisDef_132 c.τ₀)) (IsMvpolyPolyMvpolyLePred2 c.τ₀ s) ∧
      matrixDef_724 L J₀ *ᵥ ζ = -(I • ζ) := by
  have o := matrix_linear_mem_lem_1350 c MatrixLinearNs2372.matrix_linear_eq_lem_7998
  obtain ⟨a1, -, -, a2⟩ := MatrixLinearNs2372.core_arithmetic_eq_lem_2146 g _ c.mem
  obtain ⟨s1, s2⟩ := ((a2 _ ((MatrixLinearNs2372.matrix_linear_eq_lem_10910 g _).2.1 _ (val_eq_lem_8 MatrixLinearNs2372.abs_mem_lem_390 o)).1).1 s).1 hs
  obtain ⟨η, -, e⟩ := (matrix_linear_eq_lem_11828 MatrixLinearNs2372.matrix_linear_eq_lem_7998 o).le ⟨s2, (a1 s s1).2⟩
  have matrix_linear_eq_lem_6810 : toC (artinGaloisDef_132 c.τ₀) * toC (matrixLinearDef_416 c.τ₀ s) + toC (matrixLinearDef_416 c.τ₀ s) * toC (artinGaloisDef_132 c.τ₀) = 0 := by
    rw [← matrix_eq_lem_460, ← matrix_eq_lem_460]
    exact ((map_add ofRealHom.mapMatrix _ _).symm.trans (congrArg _ (a1 s s1).2)).trans (map_zero _)
  have witt_subspace_eq_lem_336 : toC (artinGaloisDef_132 c.τ₀) * IsMvpolyPolyMvpolyLePred2 c.τ₀ s = -(I • IsMvpolyPolyMvpolyLePred2 c.τ₀ s) := by
    rw [IsMvpolyPolyMvpolyLePred2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (MatrixLinearNs1270.matrix_linear_eq_lem_862 c.mem).2.1, Matrix.smul_mul, Matrix.smul_mul, neg_smul]
  have p1 : toC (artinGaloisDef_132 c.τ₀) * (IsMvpolyPolyMvpolyLePred2 c.τ₀ s).map (starRingEnd ℂ) = I • (IsMvpolyPolyMvpolyLePred2 c.τ₀ s).map (starRingEnd ℂ) := by
    have := congrArg (fun M : AbelianHeightsNs14 g ℂ => M.map (starRingEnd ℂ)) witt_subspace_eq_lem_336
    simp only [Matrix.map_mul] at this
    exact (congrArg (· * _) (Matrix.ext fun _ _ => (conj_ofReal _).symm)).trans (this.trans (Matrix.ext fun _ _ => by simp))
  have e1 : IsMvpolyPolyMvpolyLePred2 c.τ₀ s + (IsMvpolyPolyMvpolyLePred2 c.τ₀ s).map (starRingEnd ℂ) = toC (matrixLinearDef_416 c.τ₀ s) := Matrix.ext fun _ _ => add_conj _
  have b := core_arithmetic_eq_lem_13532 c J₀ fun i => η i
  rw [← matrix_eq_lem_1258, e, ← o.2, ← e1] at b
  have e2 := (matrix_eq_lem_1258 c η).symm.trans ((congrArg toC e).trans e1.symm)
  have io := core_arithmetic_eq_lem_13532 c J₀
  rw [← e1] at matrix_linear_eq_lem_6810 ⊢
  rw [← o.2] at io
  generalize (IsMvpolyPolyMvpolyLePred2 c.τ₀ s).map (starRingEnd ℂ) = val_fld_48 at *
  generalize IsMvpolyPolyMvpolyLePred2 c.τ₀ s = ξ at *
  generalize toC (artinGaloisDef_132 c.τ₀) = Y at *
  have z : ξ * Y - I • ξ = -(val_fld_48 * Y + I • val_fld_48) := by
    rw [mul_add, add_mul, witt_subspace_eq_lem_336, p1] at matrix_linear_eq_lem_6810
    exact eq_neg_of_add_eq_zero_left ((by abel : _ = _).trans matrix_linear_eq_lem_6810)
  have z0 : ξ * Y - I • ξ = 0 := core_arithmetic_iff_lem_534 ((show Y * (ξ * Y - I • ξ) = _ by
    rw [z, mul_neg, smul_neg, mul_add, ← mul_assoc, mul_smul_comm, p1, smul_mul_assoc, smul_add]).symm.trans (by
      rw [mul_sub, ← mul_assoc, mul_smul_comm, witt_subspace_eq_lem_336, neg_mul, smul_mul_assoc, smul_neg, smul_sub, neg_sub']))
  have core_arithmetic_exists_lem_182 := sub_eq_zero.1 z0
  have p2 := eq_neg_of_add_eq_zero_left (neg_eq_zero.1 (z.symm.trans z0))
  have r : contDef_18 ℂ c ((2 : ℂ)⁻¹ • (fun i => (η i : ℂ)) + (I / 4) • (2 : ℂ) • matrixDef_724 L J₀ *ᵥ fun i => (η i : ℂ)) = ξ := by
    rw [map_add, map_smul, map_smul, map_smul, ← b, e2, mul_add, add_mul, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, p1, p2]
    ext p q
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (2⁻¹ * (val_fld_48 p q - ξ p q)) * I_mul_I
  refine ⟨s1, _, val_fld_48, r, rfl, ⟨p1, p2⟩, ⟨by rw [neg_mul, witt_subspace_eq_lem_336, neg_neg], by rw [mul_neg, core_arithmetic_exists_lem_182]⟩, lin_indep_inj_eq_lem_4 c
    (smul_right_injective _ (two_ne_zero (α := ℂ)) ?_)⟩
  beta_reduce
  rw [← io, map_neg, map_smul, r, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, two_smul, sub_eq_add_neg]

theorem artin_galois_eq_lem_7100 {τ : ArtinGaloisNs1088 g} {x : Fin n → ℝ} (o : c.ArtinGaloisNs2824 τ x) : co c.τ₀ τ ∈ slice c.complexAnalyticDef_2 c.τ₀ ∧ ∀ ζ, contDef_18 ℂ c ζ = IsMvpolyPolyMvpolyLePred2 c.τ₀ (co c.τ₀ τ) →
    coreArithmeticDef_782 L ζ * coreArithmeticDef_782 L (-ζ) = 1 ∧ ∀ v, matrixDef_724 L J₀ *ᵥ v = I • v ↔ matrixDef_724 L x *ᵥ coreArithmeticDef_782 L ζ *ᵥ v = I • coreArithmeticDef_782 L ζ *ᵥ v := by
  have artin_galois_eq_lem_252 := matrix_linear_mem_lem_1350 c MatrixLinearNs2372.matrix_linear_eq_lem_7998
  obtain ⟨norm_sum_eq_lem_28, e, -⟩ := (MatrixLinearNs2372.matrix_linear_eq_lem_10910 g _).2.1 _ (val_eq_lem_8 MatrixLinearNs2372.abs_mem_lem_390 artin_galois_eq_lem_252)
  have hs := (MatrixLinearNs2372.matrix_linear_mem_lem_936 g _ _ norm_sum_eq_lem_28 τ o.1.1).1 (e ▸ o.1)
  obtain ⟨-, -, val_fld_48, -, e1, p, q, -⟩ := split c hs
  obtain ⟨d1, d2⟩ := (MatrixLinearNs2372.matrix_linear_eq_lem_1422 g _ c.mem).1 τ o.1.1
  obtain ⟨a1, a2⟩ := (MatrixLinearNs2372.core_arithmetic_eq_lem_2146 g _ c.mem).2.2.1 _ d1
  rw [d2] at a1
  replace a1 := congrArg ofRealHom.mapMatrix a1
  replace a2 := (isUnit_of_mul_isUnit_right a2.isUnit).map ofRealHom.mapMatrix
  rw [map_mul, map_mul, map_add, map_one] at a1
  rw [map_sub, map_one, map_mul] at a2
  refine ⟨hs, fun ζ r => ?_⟩
  have z := q.mul q
  rw [← r] at z
  refine ⟨mvpoly_poly_coeff_eq_lem_76 fun u v => congrArg _ (lin_indep_inj_eq_lem_4 c ?_), fun v => ?_⟩
  · rw [← mulVec_mulVec, core_arithmetic_eq_lem_1258 z, core_arithmetic_eq_lem_1258 (by rw [map_neg, neg_mul_neg, z]), map_neg, one_mulVec]
    generalize contDef_18 ℂ c ζ = ξ at z
    have core_arithmetic_le_lem_4728 : (1 + ξ) * (1 - ξ) = 1 := by linear_combination (norm := noncomm_ring) -z
    rw [← sub_eq_add_neg, sub_neg_eq_add, ← mul_assoc, ← mul_assoc, core_arithmetic_le_lem_4728, one_mul, mul_assoc, core_arithmetic_le_lem_4728, mul_one]
  · rw [← core_arithmetic_iff_lem_366 artin_galois_eq_lem_252, ← core_arithmetic_iff_lem_366 o, core_arithmetic_eq_lem_1258 z, r]
    exact move e1 p q a1 a2

end MatrixLinearNs642.MatrixLinearNs1470
