import Proofs.MatrixLinear.MatrixLinearNs642CoeffAbsEq

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs642.B
open Matrix Complex CoreArithmeticNs192 Finset
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 IsMultiplicativeSpectrumPoint Lie artinGaloisDef_1040 arithmeticAction den IsSubmoduleEqPred8 IsAbsExistsPred6 absDef_314 artinGaloisDef_132 toR combinatoricsGraphDef_32 ConvexMeasureNs1540 finrankDef_12 matrixLinearDef_666 norm_sum_le_lem PolynomialRingsNs660 coefficientNorm ArtinGaloisNs94 ArtinGaloisNs1838 ConvexMeasureNs386 matrixMatrixDef_250 ArtinGaloisNs1668 submoduleAbsDef)
open PureShimura (MatrixMatrixSumStruct ad matrix_linear_mem_lem_2370 matrix_linear_nonempty_lem_12 matrix_linear_prop_of_mvpoly_poly_lem_2 matrixLinearDef_510 MatrixLinearNs718 IsFrame IsMatrixLinearEqPred634 SchemesCurvesGaloisNs)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : MatrixMatrixSumStruct n} {J₀ : Fin n → ℝ}

section
variable {R : Type} [CommRing R]

theorem mvpoly_poly_coeff_eq_lem_76 {κ : Type} [Fintype κ] [DecidableEq κ] {A B : Matrix κ κ R} (h : ∀ u v, u ⬝ᵥ A *ᵥ v = u ⬝ᵥ B *ᵥ v) : A = B := by
  ext i j
  simpa using h (Pi.single i 1) (Pi.single j 1)

theorem matrix_linear_le_of_matrix_lem_2 {κ : Type} [Fintype κ] [DecidableEq κ] (M : Fin n → Matrix κ κ R)
    (h : ∀ i j, M i * M j - M j * M i = ∑ k, (L.c i k j : R) • M k) (x y : Fin n → R) :
    ∑ k, (ad L R x *ᵥ y) k • M k = (∑ i, x i • M i) * (∑ j, y j • M j) - (∑ j, y j • M j) * ∑ i, x i • M i := by
  have e : (∑ i, x i • M i) * (∑ j, y j • M j) - (∑ j, y j • M j) * ∑ i, x i • M i =
      ∑ i, ∑ j, (x i * y j) • (M i * M j - M j * M i) := by
    simp only [sum_mul_sum, smul_sub, sum_sub_distrib, smul_mul_smul_comm]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm (y j)]
  rw [e]
  simp only [h, smul_sum, smul_smul, mulVec, dotProduct, ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul,
    sum_mul, sum_smul]
  refine ((sum_comm.trans (sum_congr rfl fun _ _ => sum_comm)).trans sum_comm).trans ?_
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [mul_right_comm]

variable (L R) in
def matrixDef_478 : (Fin n → R) →ₗ[R] Matrix (Fin n) (Fin n) R := Fintype.linearCombination R fun i => (L.c i).map (Int.cast : ℤ → R)
theorem matrix_linear_eq_lem_13338 (x : Fin n → R) : ad L R x = matrixDef_478 L R x := rfl

theorem matrix_linear_eq_lem_4996 (x y : Fin n → R) : ad L R (ad L R x *ᵥ y) = ad L R x * ad L R y - ad L R y * ad L R x :=
  matrix_linear_le_of_matrix_lem_2 _ (fun i j => by
    have := congrArg (Int.castRingHom R).mapMatrix (L.jac i j)
    rw [map_sub, map_mul, map_mul, map_sum] at this
    exact this.trans (sum_congr rfl fun k _ => (map_zsmul _ _ _).trans (Int.cast_smul_eq_zsmul R _ _).symm)) x y

theorem matrix_eq_lem_1910 (x y : Fin n → R) : ad L R x *ᵥ y = -(ad L R y *ᵥ x) := funext fun k => by
  simp only [mulVec, dotProduct, ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, sum_mul, Pi.neg_apply,
    ← sum_neg_distrib]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [L.alt i j k]; push_cast; ring

theorem matrix_linear_eq_lem_12614 (x y : Fin n → R) : x ⬝ᵥ matrix_linear_mem_lem_2370 L R *ᵥ y = (ad L R x * ad L R y).trace := by
  have e : ∀ i j, matrix_linear_mem_lem_2370 L R i j = ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)).trace := fun i j => by
    simp [matrix_linear_mem_lem_2370, trace, mul_apply]
  rw [ad, ad, sum_mul_sum]
  simp only [smul_mul_smul_comm, trace_sum, trace_smul]
  simp only [mulVec, dotProduct, mul_sum, e, smul_eq_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem matrix_eq_zero_lem_248 : (matrix_linear_mem_lem_2370 L R)ᵀ = matrix_linear_mem_lem_2370 L R := Matrix.ext fun i j => congrArg Int.cast (trace_mul_comm _ _)

theorem matrix_eq_zero_lem_202 (x : Fin n → R) : (ad L R x)ᵀ * matrix_linear_mem_lem_2370 L R + matrix_linear_mem_lem_2370 L R * ad L R x = 0 := mvpoly_poly_coeff_eq_lem_76 fun u v => by
  rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, matrix_linear_eq_lem_12614, matrix_linear_eq_lem_12614,
    matrix_linear_eq_lem_4996, matrix_linear_eq_lem_4996, zero_mulVec, dotProduct_zero, sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc, trace_mul_comm (ad L R x),
    mul_assoc, mul_assoc]
  ring

variable (R) in
abbrev artinGaloisDef_1108 (γ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) R := γ.1.map (Int.cast : ℤ → R)
theorem matrix_eq_lem_940 (γ δ : GL (Fin n) ℤ) : artinGaloisDef_1108 R (γ * δ) = artinGaloisDef_1108 R γ * artinGaloisDef_1108 R δ := Matrix.map_mul (f := Int.castRingHom R)
theorem matrix_eq_lem_1670 : artinGaloisDef_1108 R (1 : GL (Fin n) ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem matrix_linear_eq_lem_8980 (γ : GL (Fin n) ℤ) : artinGaloisDef_1108 R γ * artinGaloisDef_1108 R γ⁻¹ = 1 ∧ artinGaloisDef_1108 R γ⁻¹ * artinGaloisDef_1108 R γ = 1 :=
  ⟨by rw [← matrix_eq_lem_940, mul_inv_cancel, matrix_eq_lem_1670], by rw [← matrix_eq_lem_940, inv_mul_cancel, matrix_eq_lem_1670]⟩

theorem matrix_linear_eq_lem_11240 {γ : GL (Fin n) ℤ} (h : IsMatrixLinearEqPred634 L J₀ γ) (x : Fin n → R) :
    artinGaloisDef_1108 R γ * ad L R x = ad L R (artinGaloisDef_1108 R γ *ᵥ x) * artinGaloisDef_1108 R γ := by
  have mp : ∀ y : Fin n → ℤ, (ad L ℤ y).map (Int.cast : ℤ → R) = ad L R fun i => y i := fun y => by
    ext p q
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_id]
  have e : ∀ i, artinGaloisDef_1108 R γ * matrixDef_478 L R (Pi.single i 1) = matrixDef_478 L R (artinGaloisDef_1108 R γ *ᵥ Pi.single i 1) * artinGaloisDef_1108 R γ := fun i => by
    have := congrArg (Int.castRingHom R).mapMatrix (h.1 (Pi.single i 1))
    rw [map_mul, map_mul] at this
    refine (congrArg _ ((congrArg _ (funext fun k => ?_)).trans (mp _).symm)).trans
      (this.trans (congrArg (· * artinGaloisDef_1108 R γ) ((mp _).trans (congrArg _ (funext fun k => ?_)))))
    · simp [Pi.single_apply]
    · simp
  rw [matrix_linear_eq_lem_13338, matrix_linear_eq_lem_13338, pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]

theorem matrix_linear_eq_lem_7176 {γ : GL (Fin n) ℤ} (h : IsMatrixLinearEqPred634 L J₀ γ) (x : Fin n → R) :
    ad L R (artinGaloisDef_1108 R γ *ᵥ x) = artinGaloisDef_1108 R γ * ad L R x * artinGaloisDef_1108 R γ⁻¹ := by rw [matrix_linear_eq_lem_11240 h, mul_assoc, (matrix_linear_eq_lem_8980 γ).1, mul_one]

theorem det_ne_zero_lem_166 {γ : GL (Fin n) ℤ} (h : IsMatrixLinearEqPred634 L J₀ γ) : (artinGaloisDef_1108 R γ)ᵀ * matrix_linear_mem_lem_2370 L R * artinGaloisDef_1108 R γ = matrix_linear_mem_lem_2370 L R := mvpoly_poly_coeff_eq_lem_76 fun u v => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, matrix_linear_eq_lem_12614, matrix_linear_eq_lem_12614, matrix_linear_eq_lem_7176 h u, mul_assoc,
    matrix_linear_eq_lem_7176 h v, ← mul_assoc (artinGaloisDef_1108 R γ⁻¹), ← mul_assoc (artinGaloisDef_1108 R γ⁻¹), (matrix_linear_eq_lem_8980 γ).2, one_mul, ← mul_assoc, trace_mul_comm,
    ← mul_assoc, ← mul_assoc, (matrix_linear_eq_lem_8980 γ).2, one_mul]
end

variable {R : Type} [Field R] [CharZero R]

theorem det_ne_zero_lem_14 (h : J₀ ∈ matrix_linear_nonempty_lem_12 L) : (matrix_linear_mem_lem_2370 L R).det ≠ 0 := by
  have e : ∀ (S : Type) [CommRing S], (matrix_linear_mem_lem_2370 L S).det = ((matrix_linear_mem_lem_2370 L ℤ).det : ℤ) := fun S _ => (Int.cast_det (matrix_linear_mem_lem_2370 L ℤ)).symm
  have := h.2.det_pos.ne'
  rw [det_neg, det_mul, e] at this
  rw [e]
  exact Int.cast_ne_zero.2 (Int.cast_ne_zero.1 (left_ne_zero_of_mul (right_ne_zero_of_mul this)))

theorem matrix_linear_eq_zero_lem_210 (h : J₀ ∈ matrix_linear_nonempty_lem_12 L) {x : Fin n → R} (e : ad L R x = 0) : x = 0 :=
  eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_14 h) (funext fun i => by
    have := matrix_linear_eq_lem_12614 (L := L) (Pi.single i 1) x
    rwa [e, mul_zero, trace_zero, single_dotProduct, one_mul] at this)

variable (c : CombinatoricsGraphNs30 L J₀ g m)

variable (R) in
def contDef_18 : (Fin n → R) →ₗ[R] AbelianHeightsNs14 g R := Fintype.linearCombination R fun i => (c.ρ i).map (Rat.cast : ℚ → R)
variable (R) in
def submoduleZmodSubmoduleDef : (Fin m → R) →ₗ[R] AbelianHeightsNs14 g R := Fintype.linearCombination R fun i => (c.z i).map (Rat.cast : ℚ → R)
omit [CharZero R] in
theorem complex_analytic_eq_lem_734 (x : Fin n → R) : contDef_18 R c x = ∑ i, x i • (c.ρ i).map (Rat.cast : ℚ → R) := rfl
omit [CharZero R] in
theorem sum_eq_lem_630 (x : Fin m → R) : submoduleZmodSubmoduleDef R c x = ∑ i, x i • (c.z i).map (Rat.cast : ℚ → R) := rfl
theorem abs_exists_lem_170 (x : Fin n → ℝ) : c.matrixLinearDef_28 x = (2 : ℝ) • contDef_18 ℝ c x + submoduleZmodSubmoduleDef ℝ c c.t := rfl

theorem lin_indep_inj_eq_lem_4 : Function.Injective (contDef_18 R c) := by
  have a : LinearIndependent ℚ fun i (p : artinGaloisDef_1040 g × artinGaloisDef_1040 g) => c.ρ i p.1 p.2 := Fintype.linearIndependent_iff.2 fun x h =>
    Fintype.linearIndependent_iff.1 c.ind x (Matrix.ext fun p q => by simpa [Matrix.sum_apply] using congrFun h (p, q))
  refine (injective_iff_map_eq_zero _).2 fun x h => funext (Fintype.linearIndependent_iff.1
    ((linearIndependent_algebraMap_comp_iff (S := R)).2 a) x (funext fun p => ?_))
  simpa [contDef_18, Fintype.linearCombination_apply, Matrix.sum_apply] using congrFun (congrFun h p.1) p.2

theorem matrix_linear_eq_lem_8188 (x y : Fin n → R) : contDef_18 R c (ad L R x *ᵥ y) = contDef_18 R c x * contDef_18 R c y - contDef_18 R c y * contDef_18 R c x :=
  matrix_linear_le_of_matrix_lem_2 _ (fun i j => by
    have := congrArg (Rat.castHom R).mapMatrix (c.lie i j)
    rw [map_sub, map_mul, map_mul, map_sum] at this
    exact this.trans (sum_congr rfl fun k _ => Matrix.ext fun p q => by simp)) x y

theorem matrix_eq_lem_1214 (w : Fin m → R) (x : Fin n → R) : Commute (submoduleZmodSubmoduleDef R c w) (contDef_18 R c x) := by
  rw [sum_eq_lem_630, complex_analytic_eq_lem_734]
  exact Commute.sum_left _ _ _ fun k _ => (Commute.sum_right _ _ _ fun i _ =>
    (Commute.map ((c.cen k).1 i) (Rat.castHom R).mapMatrix).smul_right _).smul_left _
theorem matrix_eq_lem_2148 (w w' : Fin m → R) : Commute (submoduleZmodSubmoduleDef R c w) (submoduleZmodSubmoduleDef R c w') := by
  rw [sum_eq_lem_630, sum_eq_lem_630]
  exact Commute.sum_left _ _ _ fun k _ => (Commute.sum_right _ _ _ fun i _ =>
    (Commute.map ((c.cen k).2 i) (Rat.castHom R).mapMatrix).smul_right _).smul_left _

theorem matrix_linear_eq_lem_2164 (x y : Fin n → R) (w w' : Fin m → R) : (contDef_18 R c x + submoduleZmodSubmoduleDef R c w) * (contDef_18 R c y + submoduleZmodSubmoduleDef R c w') -
    (contDef_18 R c y + submoduleZmodSubmoduleDef R c w') * (contDef_18 R c x + submoduleZmodSubmoduleDef R c w) = contDef_18 R c (ad L R x *ᵥ y) := by
  simp only [matrix_linear_eq_lem_8188, add_mul, mul_add, (matrix_eq_lem_1214 c w y).eq, (matrix_eq_lem_1214 c w' x).eq, (matrix_eq_lem_2148 c w w').eq]
  abel

theorem matrix_linear_eq_lem_11976 (h : J₀ ∈ matrix_linear_nonempty_lem_12 L) {x y : Fin n → R} {A B : AbelianHeightsNs14 g R} (a : ∀ u, Commute A (contDef_18 R c u))
    (b : ∀ u, Commute B (contDef_18 R c u)) (e : contDef_18 R c x + A = contDef_18 R c y + B) : x = y := by
  refine sub_eq_zero.1 (matrix_linear_eq_zero_lem_210 h (mvpoly_poly_coeff_eq_lem_76 fun u v => congrArg _ (lin_indep_inj_eq_lem_4 c ?_)))
  rw [matrix_linear_eq_lem_8188, zero_mulVec, map_zero, map_sub, show contDef_18 R c x - contDef_18 R c y = B - A from sub_eq_sub_iff_add_eq_add.2
    (e.trans (add_comm _ _)), ((b v).sub_left (a v)).eq, sub_self]

theorem matrix_eq_lem_174 (x : Fin n → ℚ) : toR (contDef_18 ℚ c x) = contDef_18 ℝ c fun i => x i := by
  ext p q; simp [toR, contDef_18, Fintype.linearCombination_apply, Matrix.sum_apply]
theorem matrix_eq_lem_2822 (x : Fin m → ℚ) : toR (submoduleZmodSubmoduleDef ℚ c x) = submoduleZmodSubmoduleDef ℝ c fun i => x i := by
  ext p q; simp [toR, submoduleZmodSubmoduleDef, Fintype.linearCombination_apply, Matrix.sum_apply]
theorem matrix_linear_eq_lem_1430 (A B : AbelianHeightsNs14 g ℚ) : toR (A + B) = toR A + toR B := Matrix.map_add _ Rat.cast_add _ _

theorem matrix_linear_iff_lem_690 (A : AbelianHeightsNs14 g ℚ) : A ∈ c.complexAnalyticDef_2 ↔ ∃ x w, A = contDef_18 ℚ c x + submoduleZmodSubmoduleDef ℚ c w := by
  refine ⟨fun h => ?_, ?_⟩
  · let H : Lie g := { (contDef_18 ℚ c).range ⊔ (submoduleZmodSubmoduleDef ℚ c).range with
      lie_mem' := fun {A B} a b => by
        obtain ⟨_, ⟨x, rfl⟩, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 a
        obtain ⟨_, ⟨y, rfl⟩, _, ⟨w', rfl⟩, rfl⟩ := Submodule.mem_sup.1 b
        exact Submodule.mem_sup_left ⟨_, (matrix_linear_eq_lem_2164 c x y w w').symm⟩ }
    have : c.complexAnalyticDef_2 ≤ H := LieSubalgebra.lieSpan_le.2 (by
      rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact Submodule.mem_sup_left ⟨Pi.single i 1, (Fintype.linearCombination_apply_single _ _ _ _).trans (one_smul _ _)⟩
      · exact Submodule.mem_sup_right ⟨Pi.single i 1, (Fintype.linearCombination_apply_single _ _ _ _).trans (one_smul _ _)⟩)
    obtain ⟨_, ⟨x, rfl⟩, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (this h)
    exact ⟨x, w, rfl⟩
  · rintro ⟨x, w, rfl⟩
    rw [complex_analytic_eq_lem_734, sum_eq_lem_630]
    exact add_mem (sum_mem fun i _ => c.complexAnalyticDef_2.smul_mem _ (LieSubalgebra.subset_lieSpan (Or.inl ⟨i, rfl⟩)))
      (sum_mem fun i _ => c.complexAnalyticDef_2.smul_mem _ (LieSubalgebra.subset_lieSpan (Or.inr ⟨i, rfl⟩)))

theorem matrix_linear_iff_lem_1258 (Y : AbelianHeightsNs14 g ℝ) : Y ∈ matrixLinearDef_666 c.complexAnalyticDef_2 ↔ ∃ x w, Y = contDef_18 ℝ c x + submoduleZmodSubmoduleDef ℝ c w := by
  refine ⟨fun h => ?_, ?_⟩
  · have : matrixLinearDef_666 c.complexAnalyticDef_2 ≤ (contDef_18 ℝ c).range ⊔ (submoduleZmodSubmoduleDef ℝ c).range := Submodule.span_le.2 (by
      rintro _ ⟨A, a, rfl⟩
      obtain ⟨x, w, rfl⟩ := (matrix_linear_iff_lem_690 c A).1 a
      exact Submodule.mem_sup.2 ⟨_, ⟨_, (matrix_eq_lem_174 c x).symm⟩, _, ⟨_, (matrix_eq_lem_2822 c w).symm⟩, (matrix_linear_eq_lem_1430 _ _).symm⟩)
    obtain ⟨_, ⟨x, rfl⟩, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (this h)
    exact ⟨x, w, rfl⟩
  · rintro ⟨x, w, rfl⟩
    rw [complex_analytic_eq_lem_734, sum_eq_lem_630]
    exact add_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨_, LieSubalgebra.subset_lieSpan (Or.inl ⟨i, rfl⟩), rfl⟩)) (sum_mem fun i _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨_, LieSubalgebra.subset_lieSpan (Or.inr ⟨i, rfl⟩), rfl⟩))

theorem witt_teichmuller_ideal_mem_lem (x : Fin n → ℝ) : c.matrixLinearDef_28 x ∈ matrixLinearDef_666 c.complexAnalyticDef_2 := (matrix_linear_iff_lem_1258 c _).2 ⟨(2 : ℝ) • x, c.t, by rw [map_smul]; rfl⟩
theorem inj_eq_lem_454 : Function.Injective c.matrixLinearDef_28 := fun x y h =>
  lin_indep_inj_eq_lem_4 c (smul_right_injective _ two_ne_zero (add_right_cancel h))
theorem matrix_linear_eq_lem_6360 (x y : Fin n → ℝ) (w : Fin m → ℝ) : c.matrixLinearDef_28 x * (contDef_18 ℝ c y + submoduleZmodSubmoduleDef ℝ c w) - (contDef_18 ℝ c y + submoduleZmodSubmoduleDef ℝ c w) * c.matrixLinearDef_28 x =
    (2 : ℝ) • contDef_18 ℝ c (ad L ℝ x *ᵥ y) := by
  rw [abs_exists_lem_170, ← map_smul, matrix_linear_eq_lem_2164, matrix_linear_eq_lem_13338, map_smul, smul_mulVec, map_smul, matrix_linear_eq_lem_13338]
theorem matrix_linear_eq_lem_8294 (x y : Fin n → ℝ) : c.matrixLinearDef_28 x * contDef_18 ℝ c y - contDef_18 ℝ c y * c.matrixLinearDef_28 x = (2 : ℝ) • contDef_18 ℝ c (ad L ℝ x *ᵥ y) := by
  simpa using matrix_linear_eq_lem_6360 c x y 0

theorem submodule_iff_lem_164 (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) : MatrixLinearNs2372.IsMatrixMatrixEqZeroPred2 c.complexAnalyticDef_2 := fun A h => by
  obtain ⟨𝔰, h1, -⟩ := (core_arithmetic_le_lem_2090 g).2.1
  exact (h1 A).1 ((LieSubalgebra.lieSpan_le (K := 𝔰)).2 (by
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [(h1 _).2 (c.prop_fld_2142 i), (h1 _).2 (c.artin_galois_eq_lem_7226 i)]) h)

theorem matrix_linear_mem_lem_1350 (l1 : coefficientNorm) : c.ArtinGaloisNs2824 c.τ₀ J₀ :=
  ⟨⟨c.mem, _, witt_teichmuller_ideal_mem_lem c J₀, c.artinGaloisDef_132⟩, ((((l1 g).1 _ c.mem).2.2.2.2 _).1 c.artinGaloisDef_132).symm⟩
theorem matrix_linear_eq_lem_10624 (l1 : coefficientNorm) {τ : ArtinGaloisNs1088 g} {x : Fin n → ℝ} (h : τ ∈ absDef_314 g) (e : artinGaloisDef_132 τ = c.matrixLinearDef_28 x) : c.ArtinGaloisNs2824 τ x :=
  ⟨⟨h, _, witt_teichmuller_ideal_mem_lem c x, (((l1 g).1 _ h).2.2.2.2 _).2 e.symm⟩, e⟩
variable {c}
theorem val_eq_lem_8 (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) {τ : ArtinGaloisNs1088 g} {x : Fin n → ℝ} (h : c.ArtinGaloisNs2824 τ x) : ConvexMeasureNs1540 c.complexAnalyticDef_2 τ := ⟨h.1.1, submodule_iff_lem_164 c core_arithmetic_le_lem_2090, h.2 ▸ witt_teichmuller_ideal_mem_lem c x⟩

theorem matrix_linear_eq_lem_11828 (l1 : coefficientNorm) {τ : ArtinGaloisNs1088 g} {x : Fin n → ℝ} (h : c.ArtinGaloisNs2824 τ x) :
    matrixLinearDef_666 c.complexAnalyticDef_2 ⊓ norm_sum_le_lem τ = (ad L ℝ x).mulVecLin.range.map (contDef_18 ℝ c) := by
  have s := ((l1 g).1 τ h.1.1).1
  have matrix_linear_eq_lem_6810 : ∀ A, A ∈ norm_sum_le_lem τ ↔ artinGaloisDef_132 τ * A + A * artinGaloisDef_132 τ = 0 := fun A => Iff.rfl
  rw [h.2] at s matrix_linear_eq_lem_6810
  refine Submodule.ext fun A => ⟨fun ⟨a, b⟩ => ?_, ?_⟩
  · obtain ⟨y, w, e⟩ := (matrix_linear_iff_lem_1258 c A).1 a
    have e1 := matrix_linear_eq_lem_6360 c x y w
    have e2 := matrix_linear_eq_lem_8294 c x (ad L ℝ x *ᵥ y)
    have b' := eq_neg_of_add_eq_zero_right ((matrix_linear_eq_lem_6810 A).1 b)
    rw [← e, b', sub_neg_eq_add, ← two_smul ℝ] at e1
    rw [← smul_right_injective _ two_ne_zero e1, mul_assoc, b', mul_neg, ← mul_assoc, s, sub_neg_eq_add, ← two_smul ℝ] at e2
    exact ⟨_, ⟨-(ad L ℝ x *ᵥ y), rfl⟩, by
      rw [mulVecLin_apply, mulVec_neg, map_neg, ← smul_right_injective _ two_ne_zero e2, neg_one_mul, neg_neg]⟩
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    refine ⟨(matrix_linear_iff_lem_1258 c _).2 ⟨_, 0, ((congrArg _ (map_zero (submoduleZmodSubmoduleDef ℝ c))).trans (add_zero _)).symm⟩,
      ((norm_sum_le_lem τ).smul_mem_iff (two_ne_zero (α := ℝ))).1 ((matrix_linear_eq_lem_6810 _).2 ?_)⟩
    rw [mulVecLin_apply, ← matrix_linear_eq_lem_8294, mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, s, mul_assoc (contDef_18 ℝ c y), s,
      neg_one_mul, mul_neg_one]
    abel

theorem matrix_linear_eq_of_mvpoly_poly_lem (l1 : coefficientNorm) (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) : IsMvpolyPolySumExistsPred10 := fun g n m L J₀ c h => ⟨val_eq_lem_8 core_arithmetic_le_lem_2090 (matrix_linear_mem_lem_1350 c l1), matrix_linear_mem_lem_1350 c l1, by
  rw [finrankDef_12, matrix_linear_eq_lem_11828 l1 (matrix_linear_mem_lem_1350 c l1), ← (Submodule.equivMapOfInjective _ (lin_indep_inj_eq_lem_4 c) _).finrank_eq]; rfl, det_ne_zero_lem_14 h, matrix_linear_iff_lem_690 c,
  fun R _ _ => ⟨lin_indep_inj_eq_lem_4 c, (injective_iff_map_eq_zero (matrixDef_478 L R)).2 fun _ => matrix_linear_eq_zero_lem_210 h,
    fun x y => ⟨matrix_linear_eq_lem_8188 c x y, matrix_linear_eq_lem_4996 x y, matrix_linear_eq_lem_12614 x y, matrix_eq_zero_lem_202 x⟩⟩⟩

end MatrixLinearNs642.B
