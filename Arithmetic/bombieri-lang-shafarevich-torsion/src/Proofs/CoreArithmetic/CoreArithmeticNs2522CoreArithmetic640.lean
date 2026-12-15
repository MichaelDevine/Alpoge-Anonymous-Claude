import Proofs.CoreArithmetic.CoreArithmeticNs2522DetMatrix

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix

def coreArithmeticDef_640 (g : ℕ) : ℕ := 4 * 4 ^ g

def coreArithmeticDef_1726 (g : ℕ) : ℕ := (g + 3) * coreArithmeticDef_640 g + 1

abbrev MatrixStruct38 (g N M : ℕ) : Type :=
  MatrixLinearNs1568 (Fin g) M ⊕ MatrixLinearNs1568 (Fin g) M ⊕ (Option (Fin g) → MatrixLinearNs1568 (Fin g) N) × MatrixLinearNs1568 (Fin g) M

variable {g : ℕ}

noncomputable def CombinatoricsGraphNs704.absProdMatrixDef (γ : CombinatoricsGraphNs704 (Fin g)) (Ω : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g)) (j : Option (Fin g)) : ℂ :=
  γ.phase a * mvpoly_poly_ideal_eq_zero_lem_10 Ω (γ.map a) j

noncomputable def mvpolyPolyAbsDef (N M : ℕ) (a : V (Fin g)) (χ : MatrixLinearNs1568 (Fin g) 2 → MatrixLinearNs1568 (Fin g) M)
    (ρ : V (Fin g) → Option (Fin g) → ℂ) : MatrixStruct38 g N M → ℂ
  | .inl b => ρ (IsConvexMeasureExistsPred2 b) none ^ coreArithmeticDef_1726 g
  | .inr (.inl b) => (∏ c, ρ (IsConvexMeasureExistsPred2 (χ c)) none) ^ 4 * ρ (IsConvexMeasureExistsPred2 b) none ^ ((g + 2) * coreArithmeticDef_640 g + 1)
  | .inr (.inr (I, b)) =>
    (M ^ g * (of fun i j => ex (sym (IsConvexMeasureExistsPred2 (I i)) a) * ρ (a + IsConvexMeasureExistsPred2 (I i)) j).det) ^ coreArithmeticDef_640 g * ρ (IsConvexMeasureExistsPred2 b) none

def PolynomialRingsNs452 {M : ℕ} (χ : MatrixLinearNs1568 (Fin g) 2 → MatrixLinearNs1568 (Fin g) M) : Prop :=
  ∀ q : V (Fin g), CoreArithmeticNs22 4 q 0 → ∃ c, CoreArithmeticNs22 2 (IsConvexMeasureExistsPred2 (χ c)) q

def coreArithmeticDef_998 (g M : ℕ) : ℕ := (M ^ (2 * g) * (4 * M)) ^ (2 * M ^ (2 * g))

def coreArithmeticDef_2902 (g : ℕ) : ℕ := coreArithmeticDef_1726 g * ((g + 1).factorial + 10 * (g + 2) ^ 3)

def coreArithmeticDef_1096 (g M R : ℕ) : ℕ := ((g + 1).factorial * (M * (10 * R) ^ (g + 1)) ^ (g + 1)) ^ coreArithmeticDef_1726 g

def coreArithmeticDef_714 (g M R : ℕ) : ℕ := coreArithmeticDef_998 g M + coreArithmeticDef_2902 g + 2 ^ coreArithmeticDef_1726 g * coreArithmeticDef_1096 g M R +
  M ^ 2 * (2 * g + 2) * R + M ^ (2 * g * (g + 2)) + (g + 1) ^ 2

end CoreArithmeticNs2522
