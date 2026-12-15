import Proofs.MatrixLinear.MatrixLinearNs1342CoreArithmeticNs2402
import Proofs.CoreArithmetic.MMatrixSumEq
import Proofs.PolynomialRings.MMatrixLinearEq

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura.MatrixLinearNs1342.S
open Matrix Complex PureShimura.L PureShimura.LT.M
open W (coreArithmeticDef_224 artin_galois_iff_lem_86 IsMvpolyPolyExistsPred54 CoreArithmeticNs4008)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166 matrix_linear_eq_lem_5424 ConvexMeasureCellNs6)
open LT.A (LinearRecurrenceNs94 CoreArithmeticNs226)
open Top.U (polynomialRingsDef_1212 mvpolyPolyMvpolyDef_106)
variable {D : PolynomialRingsNs280} {J : IsPolynomialRingsEqPred490 D.n ℝ} {E : CoreArithmeticNs2402} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : LinearRecurrenceNs94 → ι → ℤ}
  {𝔪 : Submodule ℂ (CombinatoricsGraphNs978 ι)} {ρ : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] CombinatoricsGraphNs978 ι} {m : ℕ} {β : Matrix ι (Fin m) ℂ} {ϱ : Fin D.n → CoreArithmeticNs1920 m ℚ} {ψ a : CoreArithmeticNs1920 m ℚ}
  {z : CoreArithmeticNs1920 m ℝ} {n : LinearRecurrenceNs94 → ℤ} {K : ArtinGaloisNs206 E} {γ : Matrix (Fin m) ι ℂ} {α δ : ℂ} {X : LinearRecurrenceNs94 → CombinatoricsGraphNs978 ι} {c : CoreArithmeticNs1920 m ℂ}

section
variable (u v : CoreArithmeticNs1920 m ℚ) (u' v' : CoreArithmeticNs1920 m ℝ)
theorem matrix_eq_lem_2202 : polynomial_rings_eq_of_matrix_lem_166 (u * v) = polynomial_rings_eq_of_matrix_lem_166 u * polynomial_rings_eq_of_matrix_lem_166 v := Matrix.map_mul (f := Rat.castHom ℂ)
theorem matrix_eq_lem_1718 : polynomial_rings_eq_of_matrix_lem_166 (u + v) = polynomial_rings_eq_of_matrix_lem_166 u + polynomial_rings_eq_of_matrix_lem_166 v := Matrix.map_add _ Rat.cast_add _ _
theorem matrix_eq_zero_lem_162 : polynomial_rings_eq_of_matrix_lem_166 (u - v) = polynomial_rings_eq_of_matrix_lem_166 u - polynomial_rings_eq_of_matrix_lem_166 v := Matrix.map_sub _ Rat.cast_sub _ _
theorem matrix_eq_zero_lem_206 : polynomial_rings_eq_of_matrix_lem_166 (0 : CoreArithmeticNs1920 m ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
theorem inj_eq_lem_114 : polynomial_rings_eq_of_matrix_lem_166 uᵀ = (polynomial_rings_eq_of_matrix_lem_166 u)ᵀ := rfl
theorem matrix_eq_lem_1524 : Function.Injective (polynomial_rings_eq_of_matrix_lem_166 : CoreArithmeticNs1920 m ℚ → _) := map_injective Rat.cast_injective
def matrixMatrixDef_14 : CoreArithmeticNs1920 m ℝ →+* CoreArithmeticNs1920 m ℂ := ofRealHom.mapMatrix
theorem matrix_lt_lem_48 : Function.Injective (matrixMatrixDef_14 : CoreArithmeticNs1920 m ℝ → _) := map_injective ofReal_injective
theorem matrix_eq_lem_2388 : matrixMatrixDef_14 (artin_galois_iff_lem_86 u) = polynomial_rings_eq_of_matrix_lem_166 u := Matrix.ext fun _ _ => ofReal_ratCast _
theorem matrix_linear_prop_lem_642 : matrixMatrixDef_14 u'ᵀ = (matrixMatrixDef_14 u')ᵀ := rfl
theorem sum_eq_lem_1222 : (matrixMatrixDef_14 u').trace = u'.trace := (ofReal_sum _ _).symm
end
theorem matrix_sum_eq_lem_20 (x : IsPolynomialRingsEqPred490 D.n ℚ) : polynomial_rings_eq_of_matrix_lem_166 (∑ k, x k • ϱ k) = matrix_linear_eq_lem_5424 ϱ (polynomialRingsDef_1212 ℂ x) := by ext; simp [polynomial_rings_eq_of_matrix_lem_166, matrix_linear_eq_lem_5424, polynomialRingsDef_1212, Matrix.sum_apply]
theorem tensor_liouville_eq_of_sum_lem_2 (x : IsPolynomialRingsEqPred490 D.n ℝ) : matrixMatrixDef_14 (∑ k, x k • artin_galois_iff_lem_86 (ϱ k)) = matrix_linear_eq_lem_5424 ϱ (mvpoly_poly_eq_lem_10 x) := by ext; simp [matrixMatrixDef_14, polynomial_rings_eq_of_matrix_lem_166, artin_galois_iff_lem_86, matrix_linear_eq_lem_5424, mvpoly_poly_eq_lem_10, Matrix.sum_apply]
theorem matrix_linear_eq_lem_13078 (i) : matrix_linear_eq_lem_5424 ϱ (Pi.single i 1) = polynomial_rings_eq_of_matrix_lem_166 (ϱ i) := by simp [matrix_linear_eq_lem_5424, Pi.single_apply]
theorem linear_recurrence_eq_zero_lem_18 {k : ℕ} (i : Fin k) : polynomialRingsDef_1212 ℂ (Pi.single i 1) = Pi.single i 1 := funext fun j => by simp [polynomialRingsDef_1212, Pi.single_apply, apply_ite]
theorem matrix_eq_lem_1570 {k : ℕ} (σ : LinearRecurrenceNs94) (x : IsPolynomialRingsEqPred490 k ℚ) : σ ∘ polynomialRingsDef_1212 ℂ x = polynomialRingsDef_1212 ℂ x := funext fun _ => map_ratCast σ _
theorem matrix_eq_lem_1194 {k l : ℕ} (σ : LinearRecurrenceNs94) (t : Matrix (Fin k) (Fin l) ℚ) (x) : σ ∘ (polynomial_rings_eq_of_matrix_lem_166 t *ᵥ x) = polynomial_rings_eq_of_matrix_lem_166 t *ᵥ σ ∘ x := Top.U.sumDef_8 σ x
theorem matrix_eq_lem_782 {k l : ℕ} (t : Matrix (Fin k) (Fin l) ℚ) (x) : polynomial_rings_eq_of_matrix_lem_166 t *ᵥ polynomialRingsDef_1212 ℂ x = polynomialRingsDef_1212 ℂ (t *ᵥ x) := Top.U.matrix_linear_eq_of_matrix_lem_294 t x
theorem artin_galois_eq_lem_4794 {k l : ℕ} (t : Matrix (Fin k) (Fin l) ℚ) (x) : mvpoly_poly_eq_lem_10 (coreArithmeticDef_224 t x) = polynomial_rings_eq_of_matrix_lem_166 t *ᵥ mvpoly_poly_eq_lem_10 x :=
  funext fun i => by simp [mvpoly_poly_eq_lem_10, coreArithmeticDef_224, polynomial_rings_eq_of_matrix_lem_166, mulVec, dotProduct]
def mvpoly_poly_eq_lem_12 (σ : LinearRecurrenceNs94) : CombinatoricsGraphNs978 ι ≃+* CombinatoricsGraphNs978 ι := σ.mapMatrix
theorem matrix_linear_eq_lem_1956 (σ : LinearRecurrenceNs94) (Y : CombinatoricsGraphNs978 ι) : Y.map σ = mvpoly_poly_eq_lem_12 σ Y := rfl
theorem matrix_linear_eq_zero_lem_1204 (σ : LinearRecurrenceNs94) (w : ℂ) (Y : CombinatoricsGraphNs978 ι) : mvpoly_poly_eq_lem_12 σ (w • Y) = σ w • mvpoly_poly_eq_lem_12 σ Y := Matrix.ext fun _ _ => map_mul σ _ _
theorem matrix_linear_eq_lem_10090 (σ : LinearRecurrenceNs94) (Y : CombinatoricsGraphNs978 ι) : mvpoly_poly_eq_lem_12 σ (mvpoly_poly_eq_lem_12 σ.symm Y) = Y := (mvpoly_poly_eq_lem_12 σ).apply_symm_apply Y
theorem matrix_linear_eq_lem_11648 (σ : LinearRecurrenceNs94) (Y : CombinatoricsGraphNs978 ι) : mvpoly_poly_eq_lem_12 σ.symm (mvpoly_poly_eq_lem_12 σ Y) = Y := (mvpoly_poly_eq_lem_12 σ).symm_apply_apply Y
theorem matrix_linear_eq_lem_10352 (σ : LinearRecurrenceNs94) (d : ι → ℂ) : mvpoly_poly_eq_lem_12 σ (diagonal d) = diagonal fun p => σ (d p) := diagonal_map (map_zero σ)
theorem matrix_linear_eq_lem_11794 (σ : LinearRecurrenceNs94) (U : Finset ι) : mvpoly_poly_eq_lem_12 σ (idealSumDef U) = idealSumDef U := by simp [idealSumDef, matrix_linear_eq_lem_10352, apply_ite σ]
theorem matrix_linear_eq_lem_11530 (σ : LinearRecurrenceNs94) (d : ι → ℤ) : mvpoly_poly_eq_lem_12 σ (matrix_linear_le_lem_12 d) = matrix_linear_le_lem_12 d := by simp [matrix_linear_le_lem_12, matrix_linear_eq_lem_10352]
theorem matrix_linear_eq_lem_13362 (σ : LinearRecurrenceNs94) (Y : CombinatoricsGraphNs978 ι) : (mvpoly_poly_eq_lem_12 σ Y).trace = σ Y.trace := (map_sum σ _ _).symm
theorem matrix_eq_lem_1158 (w : ℂ) : (w • (1 : CombinatoricsGraphNs978 ι)).map star = star w • 1 := Matrix.ext fun p q => by
  rw [map_apply, Matrix.smul_apply, Matrix.smul_apply, star_smul, one_apply, apply_ite star, star_one, star_zero]
theorem matrix_linear_lt_lem_364 (U : Finset ι) : idealSumDef U * idealSumDef U = idealSumDef U := by
  rw [idealSumDef, diagonal_mul_diagonal]; congr; funext p; split_ifs <;> simp
theorem matrix_linear_eq_lem_10446 (U : Finset ι) : absMeasurableDef U = 1 - (idealSumDef U + idealSumDef U) := by
  rw [absMeasurableDef, idealSumDef, ← diagonal_one, diagonal_add, diagonal_sub]; congr; funext p; split_ifs <;> simp
theorem matrix_linear_iff_lem_1228 (U : Finset ι) : absMeasurableDef U * absMeasurableDef U = 1 := by
  rw [absMeasurableDef, diagonal_mul_diagonal, ← diagonal_one]; congr; funext p; split_ifs <;> simp
theorem artin_galois_iff_lem_782 {U : Finset ι} {Y : CombinatoricsGraphNs978 ι} : Y * absMeasurableDef U = absMeasurableDef U * Y ↔ Y * idealSumDef U = idealSumDef U * Y := by
  rw [matrix_linear_eq_lem_10446, mul_sub, sub_mul, mul_one, one_mul, sub_right_inj, mul_add, add_mul, ← two_smul ℂ, ← two_smul ℂ,
    smul_right_inj two_ne_zero]
theorem matrix_linear_eq_lem_584 (U : Finset ι) : IsMatrixMemPred10 E (idealSumDef U) := fun p q => by
  rw [idealSumDef, diagonal_apply]; split_ifs; exacts [one_mem _, zero_mem _, zero_mem _]
theorem matrix_linear_eq_lem_6776 {U : Finset ι} {e : CoreArithmeticNs1920 m ℚ} (r : ArtinGaloisNs3170 β (idealSumDef U) e) : Q β (fun _ => idealSumDef U) (polynomial_rings_eq_of_matrix_lem_166 e) := (Q.linear_recurrence_le_lem r).congr fun σ => matrix_linear_eq_lem_11794 σ U
variable (ρ) in
def mvpoly_poly_coeff_ne_zero_lem (σ : LinearRecurrenceNs94) (x : IsPolynomialRingsEqPred490 D.n ℂ) : CombinatoricsGraphNs978 ι := mvpoly_poly_eq_lem_12 σ (ρ (σ.symm ∘ x))
theorem sum_eq_lem_2266 (σ : LinearRecurrenceNs94) (x) : mvpoly_poly_coeff_ne_zero_lem ρ σ x = ∑ k, x k • (ρ (Pi.single k 1)).map σ := by
  simp only [mvpoly_poly_coeff_ne_zero_lem, ← matrix_linear_eq_lem_1956, mvpoly_poly_eq_lem_1212 ρ σ (_ ∘ _), Function.comp_apply, RingEquiv.apply_symm_apply]
theorem matrix_linear_eq_lem_6880 (r : ∀ k, ArtinGaloisNs3170 β (ρ (Pi.single k 1)) (ϱ k)) (x) : Q β (fun σ => mvpoly_poly_coeff_ne_zero_lem ρ σ x) (matrix_linear_eq_lem_5424 ϱ x) :=
  (Q.core_arithmetic_prop_lem_8 (fun k => Q.linear_recurrence_le_lem (r k)) x).congr fun σ => (sum_eq_lem_2266 σ x).symm
section
variable (R : ArtinGaloisNs912 D J E h ν 𝔪 ρ)
include R
theorem matrix_eq_zero_lem_92 (σ x y) : mvpoly_poly_coeff_ne_zero_lem ρ σ (ad D.L ℂ x *ᵥ y) = mvpoly_poly_coeff_ne_zero_lem ρ σ x * mvpoly_poly_coeff_ne_zero_lem ρ σ y - mvpoly_poly_coeff_ne_zero_lem ρ σ y * mvpoly_poly_coeff_ne_zero_lem ρ σ x := by
  simp only [mvpoly_poly_coeff_ne_zero_lem, matrix_eq_lem_270, R.lie, map_sub, map_mul]
theorem matrix_linear_eq_lem_13036 {x y} (e : ∀ σ, mvpoly_poly_coeff_ne_zero_lem ρ σ x = mvpoly_poly_coeff_ne_zero_lem ρ σ y) : x = y := sub_eq_zero.1 (R.inj _ fun σ => by
  rw [show σ ∘ (x - y) = σ ∘ x - σ ∘ y from funext fun _ => map_sub σ _ _, map_sub]
  exact sub_eq_zero.2 ((mvpoly_poly_eq_lem_12 σ.symm).injective (e σ.symm)))
theorem matrix_linear_eq_lem_13594 {x y} (e : ρ (polynomialRingsDef_1212 ℂ x) = ρ (polynomialRingsDef_1212 ℂ y)) : x = y := funext fun k => Rat.cast_injective (α := ℂ)
  (congrFun (matrix_linear_eq_lem_13036 R (x := polynomialRingsDef_1212 ℂ x) (y := polynomialRingsDef_1212 ℂ y) fun σ => by rw [mvpoly_poly_coeff_ne_zero_lem, mvpoly_poly_coeff_ne_zero_lem, matrix_eq_lem_1570, matrix_eq_lem_1570, e]) k)
theorem matrix_linear_eq_zero_lem_792 (δ : ℂ) (σ x) : (mvpoly_poly_coeff_ne_zero_lem ρ (IsPolynomialRingsExistsPred102 σ) x)ᵀ * (diagonal fun p => σ (δ * h p)) + (diagonal fun p => σ (δ * h p)) * mvpoly_poly_coeff_ne_zero_lem ρ σ x = 0 := by
  ext p q
  have a := fun k => congrArg σ (congrFun₂ (R.mvpolyPolySumDef_28 (Pi.single k 1)) p q)
  simp only [Pi.star_single, star_one, Matrix.add_apply, mul_diagonal, diagonal_mul, conjTranspose_apply, map_add, map_mul,
    (R.mem.2.1.2.2 σ _ (R.artinGaloisDef_934 _ _ _)).2, Matrix.zero_apply, map_zero] at a
  simp only [sum_eq_lem_2266, Matrix.add_apply, mul_diagonal, diagonal_mul, transpose_apply, Matrix.sum_apply, Matrix.smul_apply, map_apply,
    smul_eq_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, map_mul, show ∀ w, IsPolynomialRingsExistsPred102 σ w = star (σ w) from fun _ => rfl]
  exact Finset.sum_eq_zero fun k _ => by linear_combination x k * σ δ * a k
theorem submodule_exists_lem_18 {σ : LinearRecurrenceNs94} {C : CombinatoricsGraphNs978 ι} : CoreArithmeticNs782 𝔪 (mvpoly_poly_eq_lem_12 σ.symm C) ↔ ∀ x, C * mvpoly_poly_coeff_ne_zero_lem ρ σ x = mvpoly_poly_coeff_ne_zero_lem ρ σ x * C := by
  refine ⟨fun k x => by simpa only [map_mul, matrix_linear_eq_lem_10090] using! congrArg (mvpoly_poly_eq_lem_12 σ) (k _ (R.ran _)), fun k Y y => ?_⟩
  obtain ⟨x, rfl, -⟩ := R.lift Y y
  simpa only [mvpoly_poly_coeff_ne_zero_lem, matrix_linear_eq_zero_lem_384, map_mul, matrix_linear_eq_lem_11648] using congrArg (mvpoly_poly_eq_lem_12 σ.symm) (k (σ ∘ x))
theorem matrix_linear_eq_lem_13222 : Nonempty ι := not_isEmpty_iff.1 fun _ => R.mem.2.2.1.ne.elim fun _ k => k.2 fun _ _ => Subsingleton.elim _ _
end

variable (J h ν 𝔪 ρ β ϱ ψ a z n K γ α δ) in
structure WittSubspaceNs754 : Prop where
  finrankDef_12 : MatrixLinearNs1644 J E h ν 𝔪 ρ β ϱ ψ a z n
  f : LT.M.MatrixLinearNs718 β γ K
  matrix_linear_prop_lem_860 : Q β (fun σ => σ α • 1) (polynomial_rings_eq_of_matrix_lem_166 a)
  mvpolyPolyIdealDef_138 : polynomial_rings_eq_of_matrix_lem_166 ψ = MatrixLinearNs1734 β (fun σ => diagonal fun p => σ (δ * h p)) K
  al : α ∈ E ∧ star α = -α
  pr : ∀ σ τ : LinearRecurrenceNs94, σ α = τ α → ∀ x ∈ E, σ x = τ x
  sd : ∀ (σ : LinearRecurrenceNs94) p, star (σ (δ * h p)) = -σ (δ * h p)
  IsConvexMeasureEqPred148 : ∀ p, δ * h p ∈ E
  sg : ∀ (σ : LinearRecurrenceNs94) p, 0 < (I * σ (δ * h p)).re * (-1) ^ (n σ + ν σ p)
theorem mvpolyPolyDef_32 (M : MatrixLinearNs1644 J E h ν 𝔪 ρ β ϱ ψ a z n) : ∃ (K : ArtinGaloisNs206 E), ∃ γ α δ, WittSubspaceNs754 J h ν 𝔪 ρ β ϱ ψ a z n K γ α δ := by
  obtain ⟨K, γ, α, δ, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402, val_fld_2500, val_fld_2352, h_eq_hyp_6982, coreArithmeticDef_306, c1, c2, matrix_linear_eq_lem_12938⟩ := M.fr
  have s := M.separable_eq_lem_16.1.mem.2.1.2.2
  have k := M.separable_eq_lem_16.1.mem.2.2.2
  refine ⟨K, γ, α, δ, M, ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩, (Q.linear_recurrence_le_lem val_fld_2500).congr fun σ => (matrix_linear_eq_zero_lem_1204 σ _ _).trans (by rw [map_one]),
    core_arithmetic_le_lem_4402.trans (Finset.sum_congr rfl fun t _ => ?_), ⟨val_fld_2352, coreArithmeticDef_306⟩, c2, fun σ p => by
      rw [← (s σ _ (mul_mem h_eq_hyp_6982 (k p).1)).2, star_mul', c1, (k p).2.1, neg_mul, map_neg], fun p => mul_mem h_eq_hyp_6982 (k p).1, matrix_linear_eq_lem_12938⟩
  rw [Matrix.map_mul, Matrix.map_mul, diagonal_map (map_zero _),
    show βᴴ.map (K.s t) = (β.map (K.s t))ᴴ from Matrix.ext fun p q => (s _ _ (mvpoly_poly_eq_lem_1986 q p)).2]
  rfl
namespace WittSubspaceNs754
variable (k : WittSubspaceNs754 J h ν 𝔪 ρ β ϱ ψ a z n K γ α δ)
include k
theorem submoduleMatrixMatrixDef_2 (x) : Q β (fun σ => mvpoly_poly_coeff_ne_zero_lem ρ σ x) (matrix_linear_eq_lem_5424 ϱ x) := matrix_linear_eq_lem_6880 k.finrankDef_12.rho x
theorem matrix_linear_exists_lem_1350 : Q β (fun σ => I • matrix_linear_le_lem_12 fun p => 2 * n σ + 1 - 2 * ν σ p) (matrixMatrixDef_14 (matrixDetDef_42 ϱ z J)) := fun σ => (k.finrankDef_12.ideal_prime_exists_lem_20 σ).2
theorem matrixLinearDef_906 : ∃ w : LinearRecurrenceNs94 → ℝ, Q β (fun σ => (I * w σ) • 1) (matrixMatrixDef_14 z) := by
  choose w e using fun σ => (k.finrankDef_12.ideal_prime_exists_lem_20 σ).1
  exact ⟨w, fun σ => (e σ).trans (by rw [Matrix.smul_mul, Matrix.one_mul])⟩
theorem matrix_linear_eq_of_mvpoly_poly_lem_4 {w : LinearRecurrenceNs94 → ℂ} {b : CoreArithmeticNs1920 m ℂ} (u : Q β (fun σ => w σ • 1) b) (v : Q β X c) : b * c = c * b :=
  k.f.ext (u.mul v) (v.mul u) fun σ => by simp
theorem convex_measure_eq_zero_lem_18 (σ : LinearRecurrenceNs94) (p) : σ (δ * h p) ≠ 0 := fun e => by simpa [e] using k.sg σ p
theorem sum_eq_lem_6 (x y) : matrix_linear_eq_lem_5424 ϱ (ad D.L ℂ x *ᵥ y) = matrix_linear_eq_lem_5424 ϱ x * matrix_linear_eq_lem_5424 ϱ y - matrix_linear_eq_lem_5424 ϱ y * matrix_linear_eq_lem_5424 ϱ x :=
  k.f.ext (k.submoduleMatrixMatrixDef_2 _) (((k.submoduleMatrixMatrixDef_2 x).mul (k.submoduleMatrixMatrixDef_2 y)).core_arithmetic_prop_lem_12 ((k.submoduleMatrixMatrixDef_2 y).mul (k.submoduleMatrixMatrixDef_2 x))) fun σ => matrix_eq_zero_lem_92 k.finrankDef_12.separable_eq_lem_16.1 σ x y
theorem mvpolyPolySumDef_28 (x) : (matrix_linear_eq_lem_5424 ϱ x)ᵀ * polynomial_rings_eq_of_matrix_lem_166 ψ + polynomial_rings_eq_of_matrix_lem_166 ψ * matrix_linear_eq_lem_5424 ϱ x = 0 := by
  rw [k.mvpolyPolyIdealDef_138]; exact artin_galois_eq_zero_lem_628 (k.submoduleMatrixMatrixDef_2 x) fun σ => matrix_linear_eq_zero_lem_792 k.finrankDef_12.separable_eq_lem_16.1 δ σ x
theorem matrix_linear_prop_of_prime_lem_26 (e : c * polynomial_rings_eq_of_matrix_lem_166 a = polynomial_rings_eq_of_matrix_lem_166 a * c) : ∃ X, Q β X c := ⟨_, k.f.polynomialRingsDef_124 k.pr k.matrix_linear_prop_lem_860 e⟩
theorem matrix_linear_eq_lem_7046 (u : Q β X c) (e : ∀ x, c * matrix_linear_eq_lem_5424 ϱ x = matrix_linear_eq_lem_5424 ϱ x * c) (σ) : ∃ w : ℂ, X σ = w • 1 := by
  obtain ⟨w, q⟩ := k.finrankDef_12.separable_eq_lem_16.2 _ ((submodule_exists_lem_18 k.finrankDef_12.separable_eq_lem_16.1).2 fun x => k.f.inj (u.mul (k.submoduleMatrixMatrixDef_2 x)) ((k.submoduleMatrixMatrixDef_2 x).mul u) (e x) σ)
  exact ⟨σ w, by rw [← matrix_linear_eq_lem_10090 σ (X σ), q, matrix_linear_eq_zero_lem_1204, map_one]⟩
theorem matrix_linear_eq_lem_12274 {U : Finset ι} {e : CoreArithmeticNs1920 m ℚ} (r : ArtinGaloisNs3170 β (idealSumDef U) e) : e * e = e ∧ eᵀ * ψ = ψ * e ∧ a * e = e * a := by
  have q := matrix_linear_eq_lem_6776 r
  refine ⟨matrix_eq_lem_1524 ((matrix_eq_lem_2202 _ _).trans (k.f.ext (q.mul q) q fun _ => matrix_linear_lt_lem_364 U)), matrix_eq_lem_1524 ?_, matrix_eq_lem_1524 (by
    rw [matrix_eq_lem_2202, matrix_eq_lem_2202, k.matrix_linear_eq_of_mvpoly_poly_lem_4 k.matrix_linear_prop_lem_860 q])⟩
  rw [matrix_eq_lem_2202, matrix_eq_lem_2202, inj_eq_lem_114, k.mvpolyPolyIdealDef_138, ← mul_one (_ * MatrixLinearNs1734 _ _ _), matrix_eq_lem_1290 .mvpoly_poly_eq_lem q, ← one_mul (MatrixLinearNs1734 β (fun σ => diagonal _) K),
    ← transpose_one (n := Fin m), matrix_eq_lem_1290 q .mvpoly_poly_eq_lem]
  simp [idealSumDef, mul_comm]
end WittSubspaceNs754
end PureShimura.MatrixLinearNs1342.S
