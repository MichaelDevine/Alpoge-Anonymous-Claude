import Proofs.WittSubspace.CoreArithmeticNs2522MatrixMatrix44
import Proofs.AbelianHeights.CombinatoricsGraphNs334Sum510

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix

section
variable {ν : Type} [Fintype ν] [DecidableEq ν]

noncomputable def detMatrixDef (Ω : Matrix ν ν ℂ) (A : Option ν → V ν) : ℂ := (of fun i j => mvpoly_poly_ideal_eq_zero_lem_10 Ω (A i) j).det

def CoreArithmeticNs22 (n : ℕ) (a a' : V ν) : Prop := ∃ l, a - a' = core_arithmetic_eq_lem_118 n l

noncomputable def matrixDetAbsDef (i : ν) (Ω : Matrix ν ν ℂ) : Matrix ν ν ℂ := of fun j k =>
  if j = i then (if k = i then -1 else Ω i k) / Ω i i else if k = i then Ω j i / Ω i i
  else Ω j k - Ω j i * Ω i k / Ω i i

inductive CoreArithmeticNs24 : Matrix ν ν ℂ → Matrix ν ν ℂ → Prop
  | translate (Ω : Matrix ν ν ℂ) (S : Matrix ν ν ℤ) (hS : S.IsSymm) : CoreArithmeticNs24 Ω (Ω + S.map (↑))
  | rotate (Ω : Matrix ν ν ℂ) (U : Matrix ν ν ℤ) (hU : IsUnit U.det) : CoreArithmeticNs24 Ω ((U.map (↑))ᵀ * Ω * U.map (↑))
  | invert (Ω : Matrix ν ν ℂ) (i : ν) : CoreArithmeticNs24 Ω (matrixDetAbsDef i Ω)

structure CombinatoricsGraphNs704 (ν : Type) where
  map : V ν ≃ V ν
  phase : V ν → ℂ
  prop_fld_1958 : ∀ n a a', CoreArithmeticNs22 n (map a) (map a') ↔ CoreArithmeticNs22 n a a'
  map_zero : CoreArithmeticNs22 2 (map 0) 0
  matrix_norm_ne_zero_lem : ∀ a, ‖phase a‖ = 1
  combinatorics_graph_eq_lem_258 : ∀ M l, Even M → phase (core_arithmetic_eq_lem_118 M l) ^ (4 * M) = 1

def CombinatoricsGraphNs704.CoreArithmeticNs3616 (γ : CombinatoricsGraphNs704 ν) (Ω Ω' : Matrix ν ν ℂ) : Prop := ∃ c : ℂ, c ≠ 0 ∧
  (∀ a, CoreArithmeticNs1748 Ω a = c * γ.phase a * CoreArithmeticNs1748 Ω' (γ.map a)) ∧ ∀ A, detMatrixDef Ω A ^ 4 =
    (c ^ (Fintype.card ν + 3) * (∏ i, γ.phase (A i)) * detMatrixDef Ω' fun i => γ.map (A i)) ^ 4

def CombinatoricsGraphNs704.CoreArithmeticNs44 (γ : CombinatoricsGraphNs704 ν) : Prop :=
  (∀ Ω, MatrixLinearNs1282 Ω → ∃ Ω', MatrixLinearNs1282 Ω' ∧ γ.CoreArithmeticNs3616 Ω Ω') ∧ ∀ Ω', MatrixLinearNs1282 Ω' → ∃ Ω, MatrixLinearNs1282 Ω ∧ γ.CoreArithmeticNs3616 Ω Ω'

def MatrixLinearNs242 (ε : ℝ) (Ω : Matrix ν ν ℂ) : Prop := ∀ x : ν → ℝ, ε * (x ⬝ᵥ x) ≤ x ⬝ᵥ Ω.map Complex.im *ᵥ x

noncomputable def matrixSumDef (M : ℕ) (ξ : Sym2 ν → ℂ) : Matrix ν ν ℂ :=
  of fun i j => M ^ 2 * (ξ s(i, j) + if i = j then 2 * ξ s(i, i) + ∑ k, ξ s(i, k) else 0)

structure CombinatoricsGraphNs850 (N R : ℕ) (F : Set (Matrix ν ν ℂ)) : Prop where
  absDef_314 : ∀ Ω ∈ F, MatrixLinearNs1282 Ω
  reduce : ∀ Ω, MatrixLinearNs1282 Ω → ∃ Ω' ∈ F, Relation.ReflTransGen CoreArithmeticNs24 Ω Ω'
  val_fld_1818 : ∀ Ω ∈ F, MatrixLinearNs242 (2 / R) Ω
  compact : ∀ r : ℝ, ∃ K, IsCompact K ∧ (∀ Ω ∈ K, MatrixLinearNs1282 Ω) ∧ ∀ Ω ∈ F, Ω.trace.im ≤ r → Ω ∈ K
  null : ∀ Ω ∈ F, ∃ b : MatrixLinearNs1568 ν N, 1 / 2 ≤ ‖CoreArithmeticNs1748 Ω (IsConvexMeasureExistsPred2 b)‖
  decay : ∃ c C s t : ℝ, 0 < c ∧ 4 ^ Fintype.card ν * s < t ∧ ∀ Ω ∈ F,
    (∀ a, ∃ I : Option ν → MatrixLinearNs1568 ν N, c * Real.exp (-s * Ω.trace.im) ≤ ‖detMatrixDef Ω fun i => a + IsConvexMeasureExistsPred2 (I i)‖) ∧
      ∃ q, CoreArithmeticNs22 4 q 0 ∧ ∀ a, CoreArithmeticNs22 2 a q → ‖CoreArithmeticNs1748 Ω a‖ ≤ C * Real.exp (-t * Ω.trace.im)
  deriv_eq_zero_fld : ∀ Ω ∈ F, ∀ (c : ℂ) (Z : Matrix ν ν ℂ), Z.IsSymm →
    (∀ b : MatrixLinearNs1568 ν N, HasDerivAt (fun t : ℂ => CoreArithmeticNs1748 (Ω + t • Z) (IsConvexMeasureExistsPred2 b)) (c * CoreArithmeticNs1748 Ω (IsConvexMeasureExistsPred2 b)) 0) → Z = 0

end

def IsMatrixEqPred60 : Prop := ∀ (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ), MatrixLinearNs1282 Ω → ∀ a, mvpoly_poly_ideal_eq_zero_lem_10 Ω a none = CoreArithmeticNs1748 Ω a ∧
  ∀ m j, mvpoly_poly_ideal_eq_zero_lem_10 Ω (a + polynomial_rings_ne_zero_of_matrix_abs_lem m) j = ex (sym a (polynomial_rings_ne_zero_of_matrix_abs_lem m) + (m.1 ⬝ᵥ m.2 : ℤ)) * mvpoly_poly_ideal_eq_zero_lem_10 Ω a j

def IsMatrixExistsPred22 : Prop := ∀ (g : ℕ) (Ω Ω' : Matrix (Fin g) (Fin g) ℂ), MatrixLinearNs1282 Ω → Relation.ReflTransGen CoreArithmeticNs24 Ω Ω' →
  ∃ γ : CombinatoricsGraphNs704 (Fin g), γ.CoreArithmeticNs44 ∧ γ.CoreArithmeticNs3616 Ω Ω'

def IsMatrixExistsPred220 : Prop := ∀ (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ), MatrixLinearNs1282 Ω → ∀ q, ∃ a, CoreArithmeticNs22 2 a q ∧ CoreArithmeticNs1748 Ω a ≠ 0

def MatrixLinearNs112 : Prop := ∃ N R : ℕ → ℕ, Computable N ∧ Computable R ∧
  ∀ g, N g ≠ 0 ∧ 8 ∣ N g ∧ R g ≠ 0 ∧ ∃ F : Set (Matrix (Fin g) (Fin g) ℂ), CombinatoricsGraphNs850 (N g) (R g) F

def IsMatrixNormNeZeroPred : Prop := ∀ (g R : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ), R ≠ 0 → MatrixLinearNs242 (1 / R) Ω →
  ∀ a j, ‖mvpoly_poly_ideal_eq_zero_lem_10 Ω a j‖ ≤ (10 * R) ^ (g + 1)

def IsAbsEqPred42 : Prop := ∀ (g M : ℕ) (b : MatrixLinearNs1568 (Fin g) M) (j : Option (Fin g)),
  CombinatoricsGraphNs334.CombinatoricsGraphNs868 {ξ | MatrixLinearNs1282 (matrixSumDef M ξ)} (2 * g + 2) fun ξ => j.elim 1 (fun _ => (M : ℂ)) * mvpoly_poly_ideal_eq_zero_lem_10 (matrixSumDef M ξ) (IsConvexMeasureExistsPred2 b) j

end CoreArithmeticNs2522
