import Proofs.MatrixLinear.WittSubspaceNs178SumEq1020
import Proofs.PolynomialRings.CoreArithmeticNs2332AbsLeMatrix
import Proofs.LinearRecurrence.CoreArithmeticNs1196MatrixLinearEq
import Proofs.PolynomialRings.MatrixLinearNs2118PolynomialRingsLt

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs1402.WittSubspaceNs178
open PureShimura Matrix Complex PureShimura.L PureShimura.CoreArithmeticNs3740.A PureShimura.MatrixLinearNs1676.CoreArithmeticNs2332 Function
open W (IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 deriv_eq_zero_lem coreArithmeticDef_224)
open CoreArithmeticNs3740 (matrixMatrixDef_106 CoreArithmeticStepNs2 ConvexMeasureCellNs8 ArtinGaloisStruct496)
open CombinatoricsGraphNs1064 (IsAbsPropPred2 IsDiffAbsExistsPred)
open CombinatoricsGraphNs1064.P (mvpoly_poly_coeff_le_lem_62 polynomial_rings_mem_lem_578)
variable {D D' : PolynomialRingsNs280} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {x y : IsPolynomialRingsEqPred490 D.n ℝ} {M N : ℕ} {γ : matrixLinearDef_768 D.n} {g : matrixLinearDef_768 D'.n}

theorem submodule_exists_lem_18 (hy : y ∈ D.X) : D.CombinatoricsGraphNs366 y ↔ ∀ φ ψ : ℝ →ₗ[ℚ] ℚ, ad D.L ℚ (φ ∘ y) *ᵥ (ψ ∘ y) = 0 := by
  refine ⟨fun c φ ψ => (Submodule.mem_bot ℚ).1 (c.2.le (Submodule.subset_span
    ⟨_, matrix_linear_iff_lem_1258.1 (matrix_linear_eq_lem_13516 hy).2.2 φ, _, matrix_linear_iff_lem_1258.1 (matrix_linear_eq_lem_13516 hy).2.2 ψ, rfl⟩)), fun e => ?_⟩
  obtain ⟨U, u, k⟩ : ∃ U : MatrixLinearNs1520 D.n, y ∈ matrixLinearDef_666 U ∧ ∀ a, (∀ φ : ℝ →ₗ[ℚ] ℚ, ad D.L ℚ a *ᵥ (φ ∘ y) = 0) → ∀ b ∈ U, ad D.L ℚ a *ᵥ b = 0 :=
    ⟨Submodule.span ℚ (Set.range fun φ : ℝ →ₗ[ℚ] ℚ => φ ∘ y), matrix_linear_iff_lem_1258.2 fun φ => Submodule.subset_span ⟨φ, rfl⟩, fun a h _ m =>
      (Submodule.span_le (p := LinearMap.ker (ad D.L ℚ a).mulVecLin)).2 (Set.range_subset_iff.2 h) m⟩
  have z : ∀ a ∈ U, ∀ b ∈ U, ad D.L ℚ a *ᵥ b = 0 := fun a p => k a fun φ => by rw [matrix_eq_lem_1910, k _ (e φ) a p, neg_zero]
  have l : D.submoduleDef_14 y ≤ U := sInf_le ⟨fun a p b q => by rw [z a p b q]; exact zero_mem _, u⟩
  exact ⟨hy, Submodule.span_eq_bot.2 (by rintro _ ⟨a, p, b, q, rfl⟩; exact z a (l p) b (l q))⟩
section
variable (h : D.Hom D' α)
include h
theorem artinGaloisDef_8 (hy : y ∈ D.X) : submoduleMatrixMatrixDef_2 α *ᵥ y ∈ D'.X := h.2 y hy
theorem complex_analytic_eq_of_mvpoly_poly_lem_2 (x) : ad D'.L ℝ (submoduleMatrixMatrixDef_2 α *ᵥ x) * submoduleMatrixMatrixDef_2 α = submoduleMatrixMatrixDef_2 α * ad D.L ℝ x :=
  (submodule_iff_lem_198 (W := LinearMap.eqLocus ((mulLinearMap ℝ).flip (submoduleMatrixMatrixDef_2 α) ∘ₗ matrixDef_478 D'.L ℝ ∘ₗ (submoduleMatrixMatrixDef_2 α).mulVecLin) (mulLinearMap ℝ (submoduleMatrixMatrixDef_2 α) ∘ₗ matrixDef_478 D.L ℝ))).2
    (fun x _ => show ad D'.L ℝ (submoduleMatrixMatrixDef_2 α *ᵥ _) * submoduleMatrixMatrixDef_2 α = submoduleMatrixMatrixDef_2 α * ad D.L ℝ _ by rw [matrix_eq_lem_1592, matrix_eq_lem_2154, matrix_eq_lem_2154, ← matrix_eq_lem_2850, ← matrix_eq_lem_2850, h.1]) matrix_linear_mem_lem_2534
theorem matrix_linear_eq_lem_13314 (y) : D'.artinGaloisDef_152 (submoduleMatrixMatrixDef_2 α *ᵥ y) * (submoduleMatrixMatrixDef_2 α).map ofReal = (submoduleMatrixMatrixDef_2 α).map ofReal * D.artinGaloisDef_152 y := by
  rw [PolynomialRingsNs280.artinGaloisDef_152, PolynomialRingsNs280.artinGaloisDef_152, matrix_eq_lem_400, matrix_eq_lem_400, ← matrix_eq_lem_2202, ← matrix_eq_lem_2202, complex_analytic_eq_of_mvpoly_poly_lem_2 h]
theorem matrix_linear_eq_lem_7668 (y) : D'.pm (submoduleMatrixMatrixDef_2 α *ᵥ y) * (submoduleMatrixMatrixDef_2 α).map ofReal = (submoduleMatrixMatrixDef_2 α).map ofReal * D.pm y :=
  matrix_eq_lem_384 _ (matrix_eq_lem_2072 (matrix_eq_lem_384 I (matrix_linear_eq_lem_13314 h y)) (matrix_linear_eq_lem_5712 (matrix_linear_eq_lem_13314 h y)))
theorem matrix_linear_eq_lem_8968 (y) : D'.mvpoly_poly_coeff_ne_zero_lem (submoduleMatrixMatrixDef_2 α *ᵥ y) * (submoduleMatrixMatrixDef_2 α).map ofReal = (submoduleMatrixMatrixDef_2 α).map ofReal * D.mvpoly_poly_coeff_ne_zero_lem y := by
  rw [PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem, PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem, ← neg_smul, ← neg_smul]
  exact matrix_eq_lem_384 _ (matrix_eq_lem_650 (matrix_eq_lem_384 I (matrix_linear_eq_lem_13314 h y)) (matrix_linear_eq_lem_5712 (matrix_linear_eq_lem_13314 h y)))
theorem matrix_linear_eq_lem_6442 (Z) : D'.e2 ((submoduleMatrixMatrixDef_2 α).map ofReal *ᵥ Z) * (submoduleMatrixMatrixDef_2 α).map ofReal = (submoduleMatrixMatrixDef_2 α).map ofReal * D.e2 Z := by
  have c : ad D'.L ℂ ((submoduleMatrixMatrixDef_2 α).map ofReal *ᵥ Z) * (submoduleMatrixMatrixDef_2 α).map ofReal = (submoduleMatrixMatrixDef_2 α).map ofReal * ad D.L ℂ Z := by
    obtain ⟨u, v, rfl⟩ := prod_mem_of_submodule_lem_12 Z
    rw [mulVec_add, mulVec_smul, matrix_linear_eq_lem_7480, matrix_linear_eq_lem_7480, matrix_linear_eq_zero_lem_1314, matrix_linear_eq_zero_lem_1314, ← matrix_linear_eq_of_matrix_lem_1158, ← matrix_linear_eq_of_matrix_lem_1158]
    exact matrix_eq_lem_650 (matrix_linear_eq_lem_13314 h u) (matrix_eq_lem_384 I (matrix_linear_eq_lem_13314 h v))
  exact matrix_eq_lem_650 (matrix_eq_lem_650 matrix_linear_eq_lem_12524 c) (matrix_eq_lem_384 _ (matrix_linear_eq_lem_5712 c))
theorem matrix_linear_eq_lem_10524 (hy : y ∈ D.X) (hx : x ∈ D.X) : D'.co (submoduleMatrixMatrixDef_2 α *ᵥ y) (submoduleMatrixMatrixDef_2 α *ᵥ x) = (submoduleMatrixMatrixDef_2 α).map ofReal *ᵥ D.co y x := by
  have k := linear_recurrence_eq_lem_862 (matrix_eq_lem_650 (linear_recurrence_eq_lem_226 (matrix_linear_eq_lem_7668 h x) (matrix_linear_eq_lem_7668 h y)) (linear_recurrence_eq_lem_226 (matrix_eq_lem_2072 matrix_linear_eq_lem_12524 (matrix_linear_eq_lem_7668 h x)) (matrix_eq_lem_2072 matrix_linear_eq_lem_12524 (matrix_linear_eq_lem_7668 h y))))
    (((core_arithmetic_eq_lem_4782 D').1 _ (artinGaloisDef_8 h hy)).2 _ (artinGaloisDef_8 h hx)).2.2.1.isUnit (((core_arithmetic_eq_lem_4782 D).1 _ hy).2 _ hx).2.2.1.isUnit
  rw [PolynomialRingsNs280.co, PolynomialRingsNs280.co, matrix_linear_eq_of_matrix_lem_1158, matrix_linear_eq_zero_lem_964 (matrix_linear_eq_lem_7668 h x), matrix_linear_eq_zero_lem_964 k, mulVec_smul]
theorem matrix_linear_mem_lem_1300 (b : D'.y₀ = submoduleMatrixMatrixDef_2 α *ᵥ D.y₀) {f : IsPolynomialRingsEqPred490 D'.n ℝ → ℂ} (a : f ∈ D'.IsNormAbsExistsPred8) : (fun y => f (submoduleMatrixMatrixDef_2 α *ᵥ y)) ∈ D.IsNormAbsExistsPred8 := by
  obtain ⟨⟨F, p, r⟩, C, c, t⟩ := a
  have e : ∀ x ∈ D.X, D'.co D'.y₀ (submoduleMatrixMatrixDef_2 α *ᵥ x) = (submoduleMatrixMatrixDef_2 α).map ofReal *ᵥ D.co D.y₀ x := fun x m => by rw [b]; exact matrix_linear_eq_lem_10524 h mvpoly_poly_coeff_le_lem_62 m
  refine ⟨⟨fun ξ => F ((submoduleMatrixMatrixDef_2 α).map ofReal *ᵥ ξ), p.comp (LinearMap.toContinuousLinearMap ((submoduleMatrixMatrixDef_2 α).map ofReal).mulVecLin).differentiableOn
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨_, artinGaloisDef_8 h hx, e x hx⟩), fun x hx => (r _ (artinGaloisDef_8 h hx)).trans (congrArg F (e x hx))⟩,
    |C| * (1 + ‖LinearMap.toContinuousLinearMap (submoduleMatrixMatrixDef_2 α).mulVecLin‖) ^ c, c, fun y hy => (t _ (artinGaloisDef_8 h hy)).trans ?_⟩
  have t : ‖submoduleMatrixMatrixDef_2 α *ᵥ y‖ ≤ _ := (LinearMap.toContinuousLinearMap (submoduleMatrixMatrixDef_2 α).mulVecLin).le_opNorm y
  rw [mul_assoc, ← mul_pow]
  gcongr
  · exact le_abs_self C
  · nlinarith [norm_nonneg y, norm_nonneg (LinearMap.toContinuousLinearMap (submoduleMatrixMatrixDef_2 α).mulVecLin)]
theorem abs_eq_lem_1044 (c : D.CombinatoricsGraphNs366 y) : D'.CombinatoricsGraphNs366 (submoduleMatrixMatrixDef_2 α *ᵥ y) := (submodule_exists_lem_18 (artinGaloisDef_8 h c.1)).2 fun φ ψ => by
  rw [matrix_iff_lem_134, matrix_iff_lem_134, matrix_linear_eq_zero_lem_964 (h.1 _).symm, (submodule_exists_lem_18 c.1).1 c, mulVec_zero]
end
theorem matrixMatrixDef_208 {n : ℕ} (γ δ : matrixLinearDef_768 n) : matrixMatrixDef_106 (γ * δ) = matrixMatrixDef_106 γ * matrixMatrixDef_106 δ := matrix_eq_lem_940 γ δ
theorem matrix_linear_mem_lem_1776 {n : ℕ} : matrixMatrixDef_106 (1 : matrixLinearDef_768 n) = 1 := matrix_eq_lem_1670
theorem artinGaloisDef_98 {n : ℕ} (γ : matrixLinearDef_768 n) : matrixMatrixDef_106 γ * matrixMatrixDef_106 γ⁻¹ = 1 ∧ matrixMatrixDef_106 γ⁻¹ * matrixMatrixDef_106 γ = 1 := matrix_linear_eq_lem_8980 γ
def CombinatoricsGraphNs618 {a b : ℕ} (α : Matrix (Fin a) (Fin b) ℚ) : Subgroup (matrixLinearDef_768 b × matrixLinearDef_768 a) where
  carrier := {p | matrixMatrixDef_106 p.2 * α = α * matrixMatrixDef_106 p.1}
  mul_mem' {p q} h k := show matrixMatrixDef_106 (p.2 * q.2) * α = α * matrixMatrixDef_106 (p.1 * q.1) by rw [matrixMatrixDef_208, matrixMatrixDef_208]; exact linear_recurrence_eq_lem_226 h k
  one_mem' := show matrixMatrixDef_106 1 * α = α * matrixMatrixDef_106 1 by rw [matrix_linear_mem_lem_1776, matrix_linear_mem_lem_1776, matrix_linear_eq_lem_12524]
  inv_mem' {p} h := show matrixMatrixDef_106 p.2⁻¹ * α = α * matrixMatrixDef_106 p.1⁻¹ by
    rw [← Matrix.mul_one (matrixMatrixDef_106 _ * α), ← (artinGaloisDef_98 p.1).1, ← Matrix.mul_assoc, Matrix.mul_assoc _ α, ← show matrixMatrixDef_106 p.2 * α = _ from h,
      ← Matrix.mul_assoc, (artinGaloisDef_98 _).2, Matrix.one_mul]
theorem matrix_linear_eq_lem_12560 (h : matrixMatrixDef_106 g * α = α * matrixMatrixDef_106 γ) : artinGaloisDef_1108 ℝ g * submoduleMatrixMatrixDef_2 α = submoduleMatrixMatrixDef_2 α * artinGaloisDef_1108 ℝ γ := by rw [← matrixLinearDef_906, ← matrixLinearDef_906, ← matrix_eq_lem_2850, ← matrix_eq_lem_2850, h]
theorem matrix_linear_eq_lem_9546 (h : matrixMatrixDef_106 g * α = α * matrixMatrixDef_106 γ) (y) : arithmeticAction g (submoduleMatrixMatrixDef_2 α *ᵥ y) = submoduleMatrixMatrixDef_2 α *ᵥ arithmeticAction γ y := matrix_linear_eq_zero_lem_964 (matrix_linear_eq_lem_12560 h) y
theorem matrix_linear_ne_zero_lem_512 (h : matrixMatrixDef_106 g * α = α * matrixMatrixDef_106 γ) : IsAbsPropPred2 D' g * (submoduleMatrixMatrixDef_2 α).map ofReal = (submoduleMatrixMatrixDef_2 α).map ofReal * IsAbsPropPred2 D γ := by
  rw [matrix_eq_lem_1990, matrix_eq_lem_1990, ← matrix_eq_lem_2202, ← matrix_eq_lem_2202, matrix_linear_eq_lem_12560 h]
theorem la (m : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) : IsMatrixLinearEqPred634 D.L D.y₀ γ := (((card_abs_eq_lem_4 D M).1 γ).1 m).1
theorem core_arithmetic_mem_lem_1012 (m : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) (i j) : ∃ k : ℤ, (matrixMatrixDef_106 γ - 1) i j = M * k := by
  obtain ⟨k, e⟩ := (((card_abs_eq_lem_4 D M).1 γ).1 m).2 i j
  exact ⟨k, by rw [show (matrixMatrixDef_106 γ - 1) i j = ((γ.1 - 1) i j : ℤ) by simp [matrixMatrixDef_106, one_apply], e]; push_cast; rfl⟩
theorem core_arithmetic_le_lem_6248 (d : M ∣ N) : D.core_arithmetic_eq_of_matrix_lem_476 N ≤ D.core_arithmetic_eq_of_matrix_lem_476 M :=
  Subgroup.closure_mono fun _ h => ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 d).trans (h.2 i j)⟩
theorem matrix_linear_prop_lem_2062 {Γ : Subgroup (matrixLinearDef_768 D.n)} {Y : ℕ} (l : Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 N) (a : Γ.relIndex (D.core_arithmetic_eq_of_matrix_lem_476 N) ≠ 0 ∧ Γ.relIndex (D.core_arithmetic_eq_of_matrix_lem_476 N) ≤ Y)
    (p : 0 < N) (d : 3 ∣ N) : ConvexMeasureCellNs8 D Γ (Y * N ^ D.n ^ 2) :=
  have t := MatrixLinearNs1676.MatrixLinearNs2118.polynomial_rings_prop_lem_952 (D := D) p d
  ⟨l.trans t.1, by
    rw [← Subgroup.relIndex_mul_relIndex Γ _ _ l t.1]
    exact ⟨mul_pos (Nat.pos_of_ne_zero a.1) t.2.1, Nat.mul_le_mul a.2 t.2.2⟩⟩
theorem IsAbelianHeightsEqZeroPred14 {ψ : Matrix (Fin D.n) (Fin D'.n) ℚ} {d d' : ℕ} (i : ψ * α = 1) (a : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α)
    (hd : ∀ i j, (d : ℚ) * ψ i j ∈ (⊥ : Subring ℚ)) (hd' : ∀ i j, (d' : ℚ) * α i j ∈ (⊥ : Subring ℚ))
    (b : ∀ (g : matrixLinearDef_768 D'.n) A, IsMatrixLinearEqPred634 D'.L D'.y₀ g → matrixMatrixDef_106 g * α = α * A → A * ψ = ψ * matrixMatrixDef_106 g → ∀ x ∈ D.X, submoduleMatrixMatrixDef_2 A *ᵥ x ∈ D.X)
    (m : g ∈ D'.core_arithmetic_eq_of_matrix_lem_476 (N * (d * d'))) (c : matrixMatrixDef_106 g * (α * ψ) = α * ψ * matrixMatrixDef_106 g) :
    ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 N, matrixMatrixDef_106 g * α = α * matrixMatrixDef_106 γ ∧ matrixMatrixDef_106 γ * ψ = ψ * matrixMatrixDef_106 g := by
  have n : ∀ A B : CoreArithmeticNs1920 D.n ℚ, α * A = α * B → A = B := fun A B k => by
    rw [← one_mul A, ← i, Matrix.mul_assoc, k, ← Matrix.mul_assoc, i, one_mul]
  have k : ∀ g ∈ D'.core_arithmetic_eq_of_matrix_lem_476 (N * (d * d')), matrixMatrixDef_106 g * (α * ψ) = α * ψ * matrixMatrixDef_106 g → ∃ A, (matrixMatrixDef_106 g * α = α * A ∧ A * ψ = ψ * matrixMatrixDef_106 g) ∧
      D.Hom D A ∧ ∀ i j, ∃ m : ℤ, (A - 1) i j = N * m := fun g m c => by
    have w : matrixMatrixDef_106 g * α = α * (ψ * (matrixMatrixDef_106 g * α)) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← c, Matrix.mul_assoc, Matrix.mul_assoc, i, Matrix.mul_one]
    have w' : ψ * (matrixMatrixDef_106 g * α) * ψ = ψ * matrixMatrixDef_106 g := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, c, Matrix.mul_assoc, ← Matrix.mul_assoc, i, Matrix.one_mul]
    refine ⟨_, ⟨w, w'⟩, ⟨fun x => n _ _ ?_, b g _ (la m) w w'⟩, ?_⟩
    · rw [← linear_recurrence_eq_lem_226 w (a x).symm, ← linear_recurrence_eq_lem_226 (a _).symm w, ← matrix_linear_eq_zero_lem_964 w]
      exact congrArg (· * α) (matrix_linear_eq_lem_11240 (la m) _)
    rw [show ψ * (matrixMatrixDef_106 g * α) - 1 = ψ * ((matrixMatrixDef_106 g - 1) * α) by rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, i]]
    exact matrix_linear_eq_of_matrix_lem_522 hd hd' (core_arithmetic_mem_lem_1012 m)
  obtain ⟨A, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := k g m c
  obtain ⟨A', r1, r2, matrix_linear_le_lem_238⟩ := k g⁻¹ (inv_mem m) ((CombinatoricsGraphNs618 (α * ψ)).inv_mem (x := (g, g)) c)
  obtain ⟨γ, u, rfl⟩ := matrix_linear_exists_lem_646 (n _ _ (by rw [← linear_recurrence_eq_lem_226 p1.1 r1.1, (artinGaloisDef_98 g).1, matrix_linear_eq_lem_12524])) p2 r2 core_arithmetic_ne_zero_lem_70 matrix_linear_le_lem_238
  exact ⟨γ, u, p1⟩
theorem linear_recurrence_eq_lem_320 {R : Type} [Field R] {π : Matrix (Fin D.n) (Fin D'.n) R} {ι : Matrix (Fin D'.n) (Fin D.n) R}
    (h : ∀ x, ad D'.L R x * ι = ι * ad D.L R (π *ᵥ x)) (v) : ad D'.L R (ι *ᵥ v) = ι * (ad D.L R v * π) :=
  mulVec_injective (funext fun x => by
    rw [matrix_eq_lem_1910, matrix_linear_eq_zero_lem_964 (h x), matrix_eq_lem_1910, mulVec_neg, neg_neg, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc])
variable (D) in
def PolynomialRingsNs514 (Γ : Subgroup (matrixLinearDef_768 D.n)) (k : ℕ) : Submodule ℂ (IsPolynomialRingsEqPred490 D.n ℝ → ℂ) where
  carrier := {f | f ∈ D.IsNormAbsExistsPred8 ∧ ∀ γ ∈ Γ, ∀ y ∈ D.X, f (arithmeticAction γ y) = D.detDef_26 (IsAbsPropPred2 D γ) y ^ k * f y}
  add_mem' a b := ⟨(CombinatoricsGraphNs1064.P.CoreArithmeticNs3660 D).add_mem a.1 b.1, fun γ m y t => by rw [Pi.add_apply, Pi.add_apply, a.2 γ m y t, b.2 γ m y t, mul_add]⟩
  zero_mem' := ⟨(CombinatoricsGraphNs1064.P.CoreArithmeticNs3660 D).zero_mem, fun _ _ _ _ => (mul_zero _).symm⟩
  smul_mem' c _ a := ⟨(CombinatoricsGraphNs1064.P.CoreArithmeticNs3660 D).smul_mem a.1 c, fun γ m y t => by rw [Pi.smul_apply, Pi.smul_apply, a.2 γ m y t, mul_smul_comm]⟩
theorem matrix_linear_eq_lem_2540 {Γ k f} : CoreArithmeticStepNs2 D Γ 1 k f ↔ f ∈ PolynomialRingsNs514 D Γ k := MatrixLinearNs1676.MatrixLinearNs2118.core_arithmetic_iff_lem_556

end PureShimuraBounds.PolynomialRingsNs1402.WittSubspaceNs178
