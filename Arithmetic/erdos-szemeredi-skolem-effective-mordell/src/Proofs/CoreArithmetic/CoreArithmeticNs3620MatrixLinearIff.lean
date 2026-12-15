import Proofs.PolynomialRings.PolynomialRingsNs410PolynomialRingsStruct384
import Proofs.LinearRecurrence.LinearRecurrenceNatNs8NatId
import Proofs.SchemesCurves.SchemesCurvesNs36PointsSpecMap
import Proofs.MatrixLinear.KMatrixLinearEqPart3

namespace CoreArithmeticNs3620

open ArtinGaloisNs790 PolynomialRingsNs410 CoreArithmeticNs1168.K Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → Type} [∀ i, Fintype (n i)]
  [∀ i, DecidableEq (n i)]

def matrix_linear_iff_of_submodule_lem_24 (i : ι) : PolynomialRingsStruct384 (Σ i, n i) →ₗ[ℚ] PolynomialRingsStruct384 (n i) :=
  (LinearMap.funLeft ℚ ℚ (Sigma.mk i)).prodMap (LinearMap.funLeft ℚ ℚ (Sigma.mk i))

def core_arithmetic_exists_of_log_surj_lem (a : ∀ i, PolynomialRingsStruct384 (n i)) : PolynomialRingsStruct384 (Σ i, n i) := (fun x => (a x.1).1 x.2, fun x => (a x.1).2 x.2)

def coreArithmeticDef_2194 {R : Type} (x : (Σ i, n i) → R) (i : ι) : n i → R := fun t => x ⟨i, t⟩

def IsSumEqPred20 {R : Type} (a : ((Σ i, n i) → R) × ((Σ i, n i) → R)) (i : ι) : (n i → R) × (n i → R) :=
  (coreArithmeticDef_2194 a.1 i, coreArithmeticDef_2194 a.2 i)

omit [DecidableEq ι] [∀ i, DecidableEq (n i)] in
theorem sum_eq_lem_1668 {R : Type} [CommRing R] (x y : (Σ i, n i) → R) :
    x ⬝ᵥ y = ∑ i, coreArithmeticDef_2194 x i ⬝ᵥ coreArithmeticDef_2194 y i := Fintype.sum_sigma _

omit [∀ i, DecidableEq (n i)] in
theorem core_arithmetic_eq_of_matrix_lem_376 {R : Type} [CommRing R] (A : ∀ i, Matrix (n i) (n i) R) (x : (Σ i, n i) → R) (i) :
    coreArithmeticDef_2194 (blockDiagonal' A *ᵥ x) i = A i *ᵥ coreArithmeticDef_2194 x i := by
  funext t
  change blockDiagonal' A ⟨i, t⟩ ⬝ᵥ x = _
  rw [sum_eq_lem_1668, Finset.sum_eq_single i (fun i' _ c => ?_) (by simp)]
  · exact congrArg (· ⬝ᵥ _) (funext fun s => blockDiagonal'_apply_eq _ _ _ _)
  · exact (congrArg (· ⬝ᵥ _) (funext fun s => blockDiagonal'_apply_ne _ _ _ c.symm)).trans
      (zero_dotProduct _)

section
variable {Ω : ∀ i, Matrix (n i) (n i) ℂ}

omit [∀ i, DecidableEq (n i)] in
theorem core_arithmetic_eq_lem_4628 (a : V (Σ i, n i)) (i) :
    coreArithmeticDef_2194 (convex_measure_exists_lem_240 (blockDiagonal' Ω) a) i = convex_measure_exists_lem_240 (Ω i) (IsSumEqPred20 a i) :=
  congrArg (· + artinGaloisDef_132 (coreArithmeticDef_2194 a.2 i)) (core_arithmetic_eq_of_matrix_lem_376 Ω (artinGaloisDef_132 a.1) i)

omit [∀ i, DecidableEq (n i)] in
theorem core_arithmetic_eq_lem_17372 (h : ∀ i, MatrixLinearNs1282 (Ω i)) : MatrixLinearNs1282 (blockDiagonal' Ω) := by
  have s : (blockDiagonal' Ω).IsSymm := by
    rw [IsSymm, blockDiagonal'_transpose]
    simp only [fun i => (h i).1.eq]
  refine ⟨s, .of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.2 (s.map _)) fun x hx => ?_⟩
  obtain ⟨⟨i, t⟩, hi⟩ := Function.ne_iff.1 hx
  rw [blockDiagonal'_map _ _ Complex.zero_im, star_trivial, sum_eq_lem_1668]
  simp only [core_arithmetic_eq_of_matrix_lem_376]
  exact Finset.sum_pos' (fun i _ => (h i).2.posSemidef.dotProduct_mulVec_nonneg _)
    ⟨i, Finset.mem_univ _, (h i).2.dotProduct_mulVec_pos (Function.ne_iff.2 ⟨t, hi⟩)⟩

end

theorem sum_prod_mem_lem_174 {k κ : Type} [Field k] {m : Type} [Fintype m] [DecidableEq m] {r : ℕ} {E : ℚ → k}
    {θ : PolynomialRingsStruct384 m → k} (h : PolynomialRingsNs1700 r E θ) (s : Finset κ) (t : κ → ℚ) :
    E (∑ i ∈ s, t i) = ∏ i ∈ s, E (t i) := by
  have h0 : E 0 = 1 := by
    have := h.add 0 1
    rw [zero_add, h.one] at this
    linear_combination this
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, h.add, ih]

theorem sum_iff_lem_68 (a b : PolynomialRingsStruct384 (Σ i, n i)) (x : ∀ i, PolynomialRingsStruct384 (n i)) : (∀ i, matrix_linear_iff_of_submodule_lem_24 i (core_arithmetic_exists_of_log_surj_lem x) = x i) ∧
    (core_arithmetic_exists_of_log_surj_lem fun i => matrix_linear_iff_of_submodule_lem_24 i a) = a ∧ IsMatrixSumEqPred2 a b = ∑ i, IsMatrixSumEqPred2 (matrix_linear_iff_of_submodule_lem_24 i a) (matrix_linear_iff_of_submodule_lem_24 i b) ∧
      (a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _ ↔ ∀ i, matrix_linear_iff_of_submodule_lem_24 i a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _) := by
  refine ⟨fun _ => rfl, rfl, ?_, ?_⟩
  · simp only [IsMatrixSumEqPred2, sum_eq_lem_1668, ← Finset.sum_sub_distrib]
    rfl
  · simp only [PolynomialRingsNs410.MatrixLinearNs2444, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ, true_imp_iff,
      Sigma.forall, forall_and]
    rfl

theorem sum_iff_lem_24 (a b : PolynomialRingsStruct384 (Σ i, n i)) : IsMatrixSumEqPred2 a b = ∑ i, IsMatrixSumEqPred2 (matrix_linear_iff_of_submodule_lem_24 i a) (matrix_linear_iff_of_submodule_lem_24 i b) :=
  (sum_iff_lem_68 a b 0).2.2.1

theorem core_arithmetic_iff_lem_370 {a : PolynomialRingsStruct384 (Σ i, n i)} : a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _ ↔ ∀ i, matrix_linear_iff_of_submodule_lem_24 i a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _ :=
  (sum_iff_lem_68 a a 0).2.2.2

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] in
theorem core_arithmetic_eq_lem_24736 {a b : PolynomialRingsStruct384 (Σ i, n i)} (h : ∀ i, matrix_linear_iff_of_submodule_lem_24 i a = matrix_linear_iff_of_submodule_lem_24 i b) : a = b :=
  congrArg core_arithmetic_exists_of_log_surj_lem (funext h)

def coreArithmeticDef_856 (U : ∀ i, PolynomialRingsStruct384 (n i) →ₗ[ℚ] PolynomialRingsStruct384 (n i)) : PolynomialRingsStruct384 (Σ i, n i) →ₗ[ℚ] PolynomialRingsStruct384 (Σ i, n i) where
  toFun a := core_arithmetic_exists_of_log_surj_lem fun i => U i (matrix_linear_iff_of_submodule_lem_24 i a)
  map_add' a b := core_arithmetic_eq_lem_24736 fun i => by rw [map_add]; exact (U i ∘ₗ matrix_linear_iff_of_submodule_lem_24 i).map_add a b
  map_smul' c a := core_arithmetic_eq_lem_24736 fun i => by rw [map_smul]; exact (U i ∘ₗ matrix_linear_iff_of_submodule_lem_24 i).map_smul c a

noncomputable def matrixDef_828 {m : Type} [Fintype m] [DecidableEq m] (Ω : Matrix m m ℂ) :
    PolynomialRingsStruct384 m →+ m → ℂ :=
  AddMonoidHom.mk' (fun a => convex_measure_exists_lem_240 Ω (linear_recurrence_eq_of_computable_lem a)) fun a b => by
    rw [← matrix_linear_eq_lem_7036]
    congr 1
    ext <;> simp [linear_recurrence_eq_of_computable_lem]

end CoreArithmeticNs3620
