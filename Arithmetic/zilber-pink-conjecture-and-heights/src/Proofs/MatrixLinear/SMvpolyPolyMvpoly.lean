import Proofs.ComplexAnalytic.MixedShimuraNormMatrixDet
import Proofs.ArtinGalois.AArtinGaloisIff

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura.S
open Matrix PureShimura PureShimura.L
variable {n : ℕ} {D : SchemesCurvesNs262 n} {L : MatrixMatrixSumStruct n} {R R' : Type} [Field R] [CharZero R] [Field R'] [CharZero R'] {a b c : Type}

def mvpolyPolyMvpolyDef_106 (R : Type) [Field R] (A : Matrix a b ℚ) : Matrix a b R := A.map (Rat.cast : ℚ → R)
theorem matrix_eq_lem_2100 [Fintype b] (A : Matrix a b ℚ) (B : Matrix b c ℚ) : mvpolyPolyMvpolyDef_106 R (A * B) = mvpolyPolyMvpolyDef_106 R A * mvpolyPolyMvpolyDef_106 R B :=
  Matrix.map_mul (f := Rat.castHom R)
theorem matrix_eq_lem_1778 [DecidableEq a] : mvpolyPolyMvpolyDef_106 R (1 : Matrix a a ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem matrix_linear_eq_of_matrix_lem_182 (A : Matrix a b ℚ) : mvpolyPolyMvpolyDef_106 ℚ A = A := rfl
theorem matrix_eq_lem_1438 (x : IsPolynomialRingsEqPred490 n ℚ) : matrix_det_eq_lem_2 ℚ x = x := rfl
theorem matrix_eq_lem_1014 (f : R →+* R') (A : Matrix a b ℚ) : (mvpolyPolyMvpolyDef_106 R A).map f = mvpolyPolyMvpolyDef_106 R' A := Matrix.ext fun _ _ => map_ratCast f _
theorem matrix_eq_lem_1664 (f : R →+* R') (x : IsPolynomialRingsEqPred490 n ℚ) : f ∘ matrix_det_eq_lem_2 R x = matrix_det_eq_lem_2 R' x := funext fun _ => map_ratCast f _
theorem matrix_linear_eq_of_matrix_lem_546 (A : Matrix a (Fin n) ℚ) (x : IsPolynomialRingsEqPred490 n ℚ) : mvpolyPolyMvpolyDef_106 R A *ᵥ matrix_det_eq_lem_2 R x = fun i => ((A *ᵥ x) i : R) :=
  funext fun i => ((Rat.castHom R).map_mulVec A x i).symm
theorem matrix_sum_eq_lem_132 (f : R →+* R') (x : IsPolynomialRingsEqPred490 n R) : (ad L R x).map f = ad L R' (f ∘ x) := by ext; simp [ad, Matrix.sum_apply]
theorem matrix_eq_lem_2404 : mvpolyPolyMvpolyDef_106 R (matrix_linear_mem_lem_2370 L ℚ) = matrix_linear_mem_lem_2370 L R := by ext; simp [mvpolyPolyMvpolyDef_106, matrix_linear_mem_lem_2370]
theorem matrix_eq_zero_lem_182 {M N : Matrix a b R} (h : ∀ φ : R →ₗ[ℚ] ℚ, M.map φ = N.map φ) : M = N := Matrix.ext fun i j =>
  sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => by
    rw [map_sub, sub_eq_zero]; exact congrFun (congrFun (h φ) i) j)
theorem matrix_eq_zero_lem_294 {x : a → R} (h : ∀ φ : R →ₗ[ℚ] ℚ, φ ∘ x = 0) : x = 0 := funext fun i =>
  (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => congrFun (h φ) i
section
variable (φ : R →ₗ[ℚ] ℚ)
theorem matrix_linear_eq_zero_lem_1356 [Fintype b] (A : Matrix a b ℚ) (y : b → R) : φ ∘ (mvpolyPolyMvpolyDef_106 R A *ᵥ y) = A *ᵥ (φ ∘ y) :=
  funext fun i => by simp [mvpolyPolyMvpolyDef_106, mulVec, dotProduct, ← Rat.smul_def]
theorem matrix_eq_lem_744 [Fintype b] (A : Matrix a b ℚ) (M : Matrix b c R) : (mvpolyPolyMvpolyDef_106 R A * M).map φ = A * M.map φ := by
  ext; simp [mvpolyPolyMvpolyDef_106, mul_apply, ← Rat.smul_def]
theorem matrix_eq_lem_1770 [Fintype b] (M : Matrix a b R) (A : Matrix b c ℚ) : (M * mvpolyPolyMvpolyDef_106 R A).map φ = M.map φ * A := by
  ext; simp [mvpolyPolyMvpolyDef_106, mul_apply, mul_comm (M _ _), ← Rat.smul_def, mul_comm (φ _)]
theorem submodule_mem_lem_92 (x : IsPolynomialRingsEqPred490 n R) : (ad L R x).map φ = ad L ℚ (φ ∘ x) := by
  ext; simp [ad, Matrix.sum_apply, mul_comm (x _), ← zsmul_eq_mul, mul_comm (φ _)]
theorem matrix_linear_eq_of_matrix_lem_24 (t : R) (A : Matrix a b ℚ) : (t • mvpolyPolyMvpolyDef_106 R A).map φ = φ t • A := by
  ext; simp [mvpolyPolyMvpolyDef_106, mul_comm t, ← Rat.smul_def, mul_comm (φ _)]
theorem matrix_linear_eq_lem_10848 (x : IsPolynomialRingsEqPred490 n R) (u : IsPolynomialRingsEqPred490 n ℚ) : φ (x ⬝ᵥ matrix_det_eq_lem_2 R u) = (φ ∘ x) ⬝ᵥ u := by
  simp [dotProduct, matrix_det_eq_lem_2, mul_comm (x _), ← Rat.smul_def, mul_comm (φ _)]
end

section
variable (D R)
def W : CoreArithmeticNs1920 n R := ad D.L R (matrix_det_eq_lem_2 R D.w)
def CoreArithmeticNs20 : CoreArithmeticNs1920 n R := (2 : R)⁻¹ • ((W D R - 1) * (W D R - 2))
def PolynomialRingsNs244 : CoreArithmeticNs1920 n R := W D R * (2 - W D R)
def BinaryPolynomial : CoreArithmeticNs1920 n R := (2 : R)⁻¹ • (W D R * (W D R - 1))
def G (k : ℕ) : Submodule R (IsPolynomialRingsEqPred490 n R) where
  carrier := matrixLinearDef_1292 D.L D.w R k
  add_mem' := fun h h' => (mulVec_add _ _ _).trans ((congrArg₂ (· + ·) h h').trans (smul_add _ _ _).symm)
  zero_mem' := (mulVec_zero _).trans (smul_zero _).symm
  smul_mem' := fun t _ h => (mulVec_smul _ _ _).trans ((congrArg (t • ·) h).trans (smul_comm _ _ _))
def absDef_436 (x : IsPolynomialRingsEqPred490 n R) : R := x ⬝ᵥ matrix_det_eq_lem_2 R ((D.w ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ D.w)⁻¹ • matrix_linear_mem_lem_2370 D.L ℚ *ᵥ D.w)
end
theorem submodule_iff_lem_66 {k : ℕ} {x : IsPolynomialRingsEqPred490 n R} : x ∈ G D R k ↔ W D R *ᵥ x = (k : R) • x := Iff.rfl
section
variable (f : R →+* R')
theorem matrix_eq_lem_550 : f.mapMatrix (W D R) = W D R' := (matrix_sum_eq_lem_132 f _).trans (by rw [matrix_eq_lem_1664, W])
theorem matrix_eq_lem_2142 (M : CoreArithmeticNs1920 n R) : f.mapMatrix ((2 : R)⁻¹ • M) = (2 : R')⁻¹ • f.mapMatrix M := by ext; simp [map_ofNat]
theorem matrix_eq_lem_1134 : (CoreArithmeticNs20 D R).map f = CoreArithmeticNs20 D R' :=
  show f.mapMatrix _ = _ by simp only [CoreArithmeticNs20, matrix_eq_lem_2142, map_mul, map_sub, map_one, map_ofNat, matrix_eq_lem_550]
theorem matrix_eq_lem_1480 : (PolynomialRingsNs244 D R).map f = PolynomialRingsNs244 D R' := show f.mapMatrix _ = _ by simp only [PolynomialRingsNs244, map_mul, map_sub, map_ofNat, matrix_eq_lem_550]
theorem matrix_mem_lem_158 : (BinaryPolynomial D R).map f = BinaryPolynomial D R' :=
  show f.mapMatrix _ = _ by simp only [BinaryPolynomial, matrix_eq_lem_2142, map_mul, map_sub, map_one, matrix_eq_lem_550]
theorem matrix_linear_mem_lem_1398 {k : ℕ} {x : IsPolynomialRingsEqPred490 n R} (h : x ∈ G D R k) : f ∘ x ∈ G D R' k := funext fun i => by
  have := congrArg f (congrFun (submodule_iff_lem_66.1 h) i)
  rw [f.map_mulVec] at this
  exact (congrArg (fun M : CoreArithmeticNs1920 n R' => (M *ᵥ f ∘ x) i) (matrix_eq_lem_550 f)).symm.trans (this.trans (by simp))
theorem matrix_linear_eq_lem_4172 (x : IsPolynomialRingsEqPred490 n R) : f (absDef_436 D R x) = absDef_436 D R' (f ∘ x) := by rw [absDef_436, f.map_dotProduct, matrix_eq_lem_1664, absDef_436]
end
theorem matrix_linear_eq_lem_5262 : mvpolyPolyMvpolyDef_106 R (CoreArithmeticNs20 D ℚ) = CoreArithmeticNs20 D R := matrix_eq_lem_1134 (Rat.castHom R)
theorem matrix_linear_eq_lem_3710 : mvpolyPolyMvpolyDef_106 R (PolynomialRingsNs244 D ℚ) = PolynomialRingsNs244 D R := matrix_eq_lem_1480 (Rat.castHom R)
theorem matrix_linear_eq_zero_lem_510 : mvpolyPolyMvpolyDef_106 R (BinaryPolynomial D ℚ) = BinaryPolynomial D R := matrix_mem_lem_158 (Rat.castHom R)
theorem deg_ne_lem : W D R * (W D R - 1) * (W D R - 2) = 0 := by
  simpa only [map_mul, map_sub, map_one, map_ofNat, map_zero, matrix_eq_lem_550] using
    congrArg (Rat.castHom R).mapMatrix (show W D ℚ * (W D ℚ - 1) * (W D ℚ - 2) = 0 from D.deg)
theorem matrix_linear_eq_lem_8542 (x : IsPolynomialRingsEqPred490 n R) : (2 : CoreArithmeticNs1920 n R) *ᵥ x = (2 : R) • x := by rw [← one_add_one_eq_two, add_mulVec, one_mulVec, two_smul]
theorem matrix_linear_ne_zero_lem_66 : CoreArithmeticNs20 D R + PolynomialRingsNs244 D R + BinaryPolynomial D R = 1 := by
  refine smul_right_injective _ (two_ne_zero : (2 : R) ≠ 0) ?_
  simp only [CoreArithmeticNs20, PolynomialRingsNs244, BinaryPolynomial, smul_add, smul_inv_smul₀ (two_ne_zero : (2 : R) ≠ 0)]
  simp only [two_smul]
  noncomm_ring
theorem matrix_linear_exists_lem_22 (x : IsPolynomialRingsEqPred490 n R) : CoreArithmeticNs20 D R *ᵥ x + PolynomialRingsNs244 D R *ᵥ x + BinaryPolynomial D R *ᵥ x = x := by rw [← add_mulVec, ← add_mulVec, matrix_linear_ne_zero_lem_66, one_mulVec]
theorem matrix_abs_lt_lem_2 (x : IsPolynomialRingsEqPred490 n R) : CoreArithmeticNs20 D R *ᵥ x ∈ G D R 0 := by
  rw [submodule_iff_lem_66, mulVec_mulVec, CoreArithmeticNs20, mul_smul_comm, ← mul_assoc, deg_ne_lem]; simp
theorem prod_eq_lem_6 (x : IsPolynomialRingsEqPred490 n R) : PolynomialRingsNs244 D R *ᵥ x ∈ G D R 1 := by
  rw [submodule_iff_lem_66, mulVec_mulVec, show W D R * PolynomialRingsNs244 D R = PolynomialRingsNs244 D R by
    rw [PolynomialRingsNs244]; linear_combination (norm := noncomm_ring) -deg_ne_lem (D := D) (R := R), Nat.cast_one, one_smul]
theorem log_sum_prod_exists_lem (x : IsPolynomialRingsEqPred490 n R) : BinaryPolynomial D R *ᵥ x ∈ G D R 2 := by
  rw [submodule_iff_lem_66, mulVec_mulVec, BinaryPolynomial, mul_smul_comm, show W D R * (W D R * (W D R - 1)) = 2 * (W D R * (W D R - 1)) by
    linear_combination (norm := noncomm_ring) deg_ne_lem (D := D) (R := R), ← mul_smul_comm, ← mulVec_mulVec, matrix_linear_eq_lem_8542, Nat.cast_ofNat]
variable {x y z : IsPolynomialRingsEqPred490 n R} {j k : ℕ}
theorem matrix_linear_eq_lem_7080 (h : x ∈ G D R k) : CoreArithmeticNs20 D R *ᵥ x = (2⁻¹ * ((k - 1) * (k - 2)) : R) • x ∧ PolynomialRingsNs244 D R *ᵥ x = (k * (2 - k) : R) • x ∧
    BinaryPolynomial D R *ᵥ x = (2⁻¹ * (k * (k - 1)) : R) • x := by
  simp only [CoreArithmeticNs20, PolynomialRingsNs244, BinaryPolynomial, smul_mulVec, ← mulVec_mulVec, sub_mulVec, matrix_linear_eq_lem_8542, one_mulVec, mulVec_sub, mulVec_smul, submodule_iff_lem_66.1 h]
  refine ⟨?_, ?_, ?_⟩ <;> module
theorem matrix_linear_eq_zero_lem_1528 (h : x ∈ G D R 0) : CoreArithmeticNs20 D R *ᵥ x = x ∧ PolynomialRingsNs244 D R *ᵥ x = 0 ∧ BinaryPolynomial D R *ᵥ x = 0 := by simpa using matrix_linear_eq_lem_7080 h
theorem matrix_linear_eq_zero_lem_806 (h : x ∈ G D R 1) : CoreArithmeticNs20 D R *ᵥ x = 0 ∧ PolynomialRingsNs244 D R *ᵥ x = x ∧ BinaryPolynomial D R *ᵥ x = 0 := by
  have := matrix_linear_eq_lem_7080 h; norm_num at this; exact this
theorem polynomial_rings_exists_lem_626 (h : x ∈ G D R 2) : CoreArithmeticNs20 D R *ᵥ x = 0 ∧ PolynomialRingsNs244 D R *ᵥ x = 0 ∧ BinaryPolynomial D R *ᵥ x = x := by
  have := matrix_linear_eq_lem_7080 h; norm_num at this; exact this
theorem matrix_linear_eq_zero_lem_640 (h : x ∈ G D R j) (h' : y ∈ G D R k) : ad D.L R x *ᵥ y ∈ G D R (j + k) := by
  rw [submodule_iff_lem_66] at *
  rw [W, matrix_linear_eq_lem_128, ← W, h, h', matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_smul, Nat.cast_add, add_smul]
theorem polynomial_rings_prop_lem_12 (h : x ∈ G D R (k + 3)) : x = 0 := by
  have := congrArg (· *ᵥ x) (deg_ne_lem (D := D) (R := R))
  simp only [← mulVec_mulVec, sub_mulVec, matrix_linear_eq_lem_8542, one_mulVec, mulVec_sub, mulVec_smul, submodule_iff_lem_66.1 h, zero_mulVec] at this
  have e : (((k + 3) * (k + 2) * (k + 1) : ℕ) : R) • x = 0 := by rw [← this]; push_cast; module
  exact (smul_eq_zero.1 e).resolve_left (Nat.cast_ne_zero.2 (by positivity))
theorem matrix_linear_eq_zero_lem_1566 (h : x ∈ G D R 1) (h' : y ∈ G D R 2) : ad D.L R x *ᵥ y = 0 := have := matrix_linear_eq_zero_lem_640 h h'; polynomial_rings_prop_lem_12 (k := 0) this
theorem matrix_linear_eq_zero_lem_260 (h : x ∈ G D R 2) (h' : y ∈ G D R 1) : ad D.L R x *ᵥ y = 0 := have := matrix_linear_eq_zero_lem_640 h h'; polynomial_rings_prop_lem_12 (k := 0) this
theorem matrix_linear_eq_zero_lem_1064 (h : x ∈ G D R 2) (h' : y ∈ G D R 2) : ad D.L R x *ᵥ y = 0 := have := matrix_linear_eq_zero_lem_640 h h'; polynomial_rings_prop_lem_12 (k := 1) this
theorem polynomial_rings_lt_lem_158 : matrix_det_eq_lem_2 R D.w ∈ G D R 0 := by rw [submodule_iff_lem_66, W, matrix_linear_eq_zero_lem_986]; simp
theorem matrix_linear_mem_lem_626 (h : x ∈ G D R k) : ad D.L R x *ᵥ matrix_det_eq_lem_2 R D.w = -((k : R) • x) := by rw [matrix_eq_lem_1910, ← W, submodule_iff_lem_66.1 h]
theorem matrix_linear_eq_of_mvpoly_poly_lem_8 (h0 : x ∈ G D R 0) (h1 : y ∈ G D R 1) (h2 : z ∈ G D R 2) :
    CoreArithmeticNs20 D R *ᵥ (x + y + z) = x ∧ PolynomialRingsNs244 D R *ᵥ (x + y + z) = y ∧ BinaryPolynomial D R *ᵥ (x + y + z) = z := by
  simp [mulVec_add, matrix_linear_eq_zero_lem_1528 h0, matrix_linear_eq_zero_lem_806 h1, polynomial_rings_exists_lem_626 h2]
theorem matrix_linear_exists_lem_284 (x y : IsPolynomialRingsEqPred490 n R) : CoreArithmeticNs20 D R *ᵥ ad D.L R x *ᵥ y = ad D.L R (CoreArithmeticNs20 D R *ᵥ x) *ᵥ CoreArithmeticNs20 D R *ᵥ y ∧
    PolynomialRingsNs244 D R *ᵥ ad D.L R x *ᵥ y = ad D.L R (CoreArithmeticNs20 D R *ᵥ x) *ᵥ PolynomialRingsNs244 D R *ᵥ y + ad D.L R (PolynomialRingsNs244 D R *ᵥ x) *ᵥ CoreArithmeticNs20 D R *ᵥ y ∧
    BinaryPolynomial D R *ᵥ ad D.L R x *ᵥ y = ad D.L R (CoreArithmeticNs20 D R *ᵥ x) *ᵥ BinaryPolynomial D R *ᵥ y + ad D.L R (PolynomialRingsNs244 D R *ᵥ x) *ᵥ PolynomialRingsNs244 D R *ᵥ y +
      ad D.L R (BinaryPolynomial D R *ᵥ x) *ᵥ CoreArithmeticNs20 D R *ᵥ y := by
  have := matrix_linear_eq_of_mvpoly_poly_lem_8 (matrix_linear_eq_zero_lem_640 (matrix_abs_lt_lem_2 (D := D) x) (matrix_abs_lt_lem_2 y)) (add_mem (matrix_linear_eq_zero_lem_640 (matrix_abs_lt_lem_2 x) (prod_eq_lem_6 y)) (matrix_linear_eq_zero_lem_640 (prod_eq_lem_6 x) (matrix_abs_lt_lem_2 y)))
    (add_mem (add_mem (matrix_linear_eq_zero_lem_640 (matrix_abs_lt_lem_2 x) (log_sum_prod_exists_lem y)) (matrix_linear_eq_zero_lem_640 (prod_eq_lem_6 x) (prod_eq_lem_6 y))) (matrix_linear_eq_zero_lem_640 (log_sum_prod_exists_lem x) (matrix_abs_lt_lem_2 y)))
  refine (?_ : _ = ad D.L R x *ᵥ y) ▸ this
  conv_rhs => rw [← matrix_linear_exists_lem_22 (D := D) x, ← matrix_linear_exists_lem_22 (D := D) y]
  simp only [matrix_linear_eq_lem_7480, add_mulVec, mulVec_add (ad _ _ _), matrix_linear_eq_zero_lem_1566 (prod_eq_lem_6 x) (log_sum_prod_exists_lem y), matrix_linear_eq_zero_lem_260 (log_sum_prod_exists_lem x) (prod_eq_lem_6 y), matrix_linear_eq_zero_lem_1064 (log_sum_prod_exists_lem x) (log_sum_prod_exists_lem y)]
  abel
theorem matrix_eq_lem_776 [Fintype b] [DecidableEq b] {M N : Matrix a b R} (h : ∀ v, M *ᵥ v = N *ᵥ v) : M = N :=
  Matrix.ext fun i j => by simpa using congrFun (h (Pi.single j 1)) i
theorem matrix_linear_eq_lem_8814 : CoreArithmeticNs20 D R * CoreArithmeticNs20 D R = CoreArithmeticNs20 D R := matrix_eq_lem_776 fun v => by rw [← mulVec_mulVec, (matrix_linear_eq_zero_lem_1528 (matrix_abs_lt_lem_2 v)).1]
theorem matrix_linear_eq_lem_8710 (x : IsPolynomialRingsEqPred490 n R) : CoreArithmeticNs20 D R * ad D.L R x = ad D.L R (CoreArithmeticNs20 D R *ᵥ x) * CoreArithmeticNs20 D R :=
  matrix_eq_lem_776 fun v => by rw [← mulVec_mulVec, (matrix_linear_exists_lem_284 x v).1, mulVec_mulVec]
theorem matrix_linear_eq_zero_lem_884 (x : IsPolynomialRingsEqPred490 n R) : CoreArithmeticNs20 D R * ad D.L R x * CoreArithmeticNs20 D R = CoreArithmeticNs20 D R * ad D.L R x := by rw [matrix_linear_eq_lem_8710, mul_assoc, matrix_linear_eq_lem_8814]
theorem core_arithmetic_exists_lem_766 : matrix_linear_mem_lem_2370 D.L R * W D R = 0 := by
  have e : (W D R)ᵀ * matrix_linear_mem_lem_2370 D.L R = -(matrix_linear_mem_lem_2370 D.L R * W D R) := matrix_linear_eq_lem_290 _
  have d := deg_ne_lem (D := D) (R := R)
  have d' := congrArg transpose d
  simp only [transpose_mul, transpose_sub, transpose_one, transpose_ofNat, transpose_zero] at d'
  generalize (W D R)ᵀ = V at *
  generalize W D R = U, matrix_linear_mem_lem_2370 D.L R = K at *
  have h : K * U * (U + 1) * (U + 2) = 0 := by
    linear_combination (norm := noncomm_ring) (V - 2) * (V - 1) * e - (V - 2) * e * U + e * (U + 1) * U - d' * K
  refine smul_right_injective _ (by norm_num : (12 : R) ≠ 0) ?_
  have q : ∀ M : CoreArithmeticNs1920 n R, (12 : R) • M = 12 * M := fun M => by
    rw [← Nat.cast_ofNat (R := R), Nat.cast_smul_eq_nsmul, nsmul_eq_mul, Nat.cast_ofNat]
  simp only [q]
  linear_combination (norm := noncomm_ring) (h - K * d) * (3 - U) + 6 * (K * d)
theorem matrix_linear_eq_zero_lem_654 (x y : IsPolynomialRingsEqPred490 n R) : (ad D.L R x *ᵥ y) ⬝ᵥ matrix_linear_mem_lem_2370 D.L R *ᵥ matrix_det_eq_lem_2 R D.w = 0 := by
  rw [matrix_eq_lem_1636, matrix_eq_lem_1910, ← W, mulVec_neg, mulVec_mulVec, core_arithmetic_exists_lem_766]; simp
theorem inj_card_abs_le_lem (x : IsPolynomialRingsEqPred490 n R) : absDef_436 D R x = (matrix_det_eq_lem_2 R D.w ⬝ᵥ matrix_linear_mem_lem_2370 D.L R *ᵥ matrix_det_eq_lem_2 R D.w)⁻¹ * (x ⬝ᵥ matrix_linear_mem_lem_2370 D.L R *ᵥ matrix_det_eq_lem_2 R D.w) := by
  rw [← matrix_eq_lem_2404, matrix_linear_eq_of_matrix_lem_546]; simp [absDef_436, matrix_det_eq_lem_2, dotProduct, Finset.mul_sum, mul_left_comm]
theorem matrix_linear_eq_zero_lem_242 (x y : IsPolynomialRingsEqPred490 n R) : absDef_436 D R (ad D.L R x *ᵥ y) = 0 := by rw [inj_card_abs_le_lem, matrix_linear_eq_zero_lem_654, mul_zero]
theorem matrix_linear_eq_zero_lem_582 (h : x ∈ G D R (k + 1)) : absDef_436 D R x = 0 := by
  have := matrix_linear_eq_zero_lem_242 (D := D) (matrix_det_eq_lem_2 R D.w) x
  rw [← W, submodule_iff_lem_66.1 h, absDef_436, smul_dotProduct, smul_eq_zero] at this
  exact this.resolve_left (Nat.cast_ne_zero.2 k.succ_ne_zero)
def CombinatoricsGraphNs300 (D : SchemesCurvesNs262 n) : Prop := D.w = 0 ∨ absDef_436 D ℚ D.w = 1
theorem normSumDef_16 {J : IsPolynomialRingsEqPred490 n ℝ} (h : ConvexMeasureNs26 D J) : CombinatoricsGraphNs300 D := by
  by_contra! c
  rw [CombinatoricsGraphNs300, not_or] at c
  have e : matrix_det_eq_lem_2 ℝ D.w ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ matrix_det_eq_lem_2 ℝ D.w = 0 := by
    by_contra e
    exact c.2 ((Rat.castHom ℝ).injective (((matrix_linear_eq_lem_4172 _ _).trans (inj_card_abs_le_lem _)).trans ((inv_mul_cancel₀ e).trans (map_one _).symm)))
  have := (h.2.1 _ polynomial_rings_lt_lem_158).2 (fun z => c.1 (funext fun i => Rat.cast_eq_zero.1 (congrFun z i))) e
  rw [← mulVec_mulVec, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, matrix_linear_mem_lem_626 h.1] at this
  simp [e] at this
theorem IsMvpolyPolyLtPred (h : D.w = 0) (x : IsPolynomialRingsEqPred490 n R) : x ∈ G D R 0 := by
  rw [submodule_iff_lem_66, W, h, show matrix_det_eq_lem_2 R (0 : IsPolynomialRingsEqPred490 n ℚ) = 0 from funext fun _ => Rat.cast_zero, sum_eq_zero_lem_176]; simp
theorem core_arithmetic_eq_of_tendsto_lem (h : CombinatoricsGraphNs300 D) (x : IsPolynomialRingsEqPred490 n R) : (x - absDef_436 D R x • matrix_det_eq_lem_2 R D.w) ⬝ᵥ matrix_linear_mem_lem_2370 D.L R *ᵥ matrix_det_eq_lem_2 R D.w = 0 := by
  obtain h | h := h
  · rw [h, show matrix_det_eq_lem_2 R (0 : IsPolynomialRingsEqPred490 n ℚ) = 0 from funext fun _ => Rat.cast_zero]; simp
  · have e := ((matrix_linear_eq_lem_4172 (Rat.castHom R) _).trans (inj_card_abs_le_lem _)).symm.trans ((congrArg _ h).trans (map_one _))
    rw [sub_dotProduct, smul_dotProduct, inj_card_abs_le_lem, smul_eq_mul]
    change _ * (matrix_det_eq_lem_2 R D.w ⬝ᵥ _) = 1 at e
    linear_combination -(x ⬝ᵥ matrix_linear_mem_lem_2370 D.L R *ᵥ matrix_det_eq_lem_2 R D.w) * e
theorem matrix_linear_eq_lem_8982 (h : CombinatoricsGraphNs300 D) (x : IsPolynomialRingsEqPred490 n R) : ad D.L R x * BinaryPolynomial D R = (2 * absDef_436 D R x) • BinaryPolynomial D R := matrix_eq_zero_lem_182 fun φ => by
  rw [← matrix_linear_eq_zero_lem_510, matrix_eq_lem_1770, matrix_linear_eq_of_matrix_lem_24, submodule_mem_lem_92, two_mul, map_add, absDef_436, matrix_linear_eq_lem_10848, ← two_mul]
  generalize φ ∘ x = u
  refine matrix_eq_lem_776 fun v => ?_
  have := D.cen _ (sub_mem (matrix_abs_lt_lem_2 (D := D) u) ((G D ℚ 0).smul_mem _ polynomial_rings_lt_lem_158)) (core_arithmetic_eq_of_tendsto_lem h (CoreArithmeticNs20 D ℚ *ᵥ u)) _ (log_sum_prod_exists_lem v)
  rw [matrix_linear_eq_lem_7996, matrix_linear_eq_zero_lem_1314, sub_mulVec, smul_mulVec, ← W, submodule_iff_lem_66.1 (log_sum_prod_exists_lem v), sub_eq_zero] at this
  change _ = ((2 * absDef_436 D ℚ u) • _) *ᵥ v
  conv_lhs => rw [← matrix_linear_exists_lem_22 (D := D) u]
  conv_rhs => rw [← matrix_linear_exists_lem_22 (D := D) u]
  rw [← mulVec_mulVec, matrix_linear_eq_lem_7480, matrix_linear_eq_lem_7480, add_mulVec, add_mulVec, this, matrix_linear_eq_zero_lem_1566 (prod_eq_lem_6 u) (log_sum_prod_exists_lem v), matrix_linear_eq_zero_lem_1064 (log_sum_prod_exists_lem u) (log_sum_prod_exists_lem v),
    absDef_436, absDef_436, add_dotProduct, add_dotProduct, ← absDef_436, ← absDef_436, ← absDef_436, matrix_linear_eq_zero_lem_582 (prod_eq_lem_6 u), matrix_linear_eq_zero_lem_582 (log_sum_prod_exists_lem u), smul_mulVec]
  module
theorem matrix_linear_eq_lem_6646 (h : CombinatoricsGraphNs300 D) (x : IsPolynomialRingsEqPred490 n R) (m : y ∈ G D R 2) : ad D.L R x *ᵥ y = (2 * absDef_436 D R x) • y := by
  rw [← (polynomial_rings_exists_lem_626 m).2.2, mulVec_mulVec, matrix_linear_eq_lem_8982 h, smul_mulVec]
end MixedShimura.S
