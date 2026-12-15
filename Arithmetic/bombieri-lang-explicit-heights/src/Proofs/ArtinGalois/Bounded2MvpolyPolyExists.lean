module
public import Proofs.PolynomialRings.PairMatrixLinear4

@[expose] public section

namespace Arithmetic2.V.Bounded2

open AbcStatement MvPolynomial

def IsMvpolyPolyExistsPred154 : Prop :=
  ∀ (P : Pair) (A : Subalgebra ℚ P.K), A.FG →
    ∃ g : MvPolynomial (Fin (P.M + 1)) ℚ, aeval P.x g ≠ 0 ∧ A ≤ P.matrixLinearDef_4 g

def IsMvpolyPolyNeZeroPred42 : Prop :=
  ∀ (P : Pair) (g h : MvPolynomial (Fin (P.M + 1)) ℚ), aeval P.x (g * h) ≠ 0 → P.matrixLinearDef_4 g ≤ P.matrixLinearDef_4 (g * h)

def IsMvpolyPolyEqPred16 : Prop :=
  ∀ (P : Pair) (g : MvPolynomial (Fin (P.M + 1)) ℚ) (F : Type) [Field F] [CharZero F] (φ ψ : P.matrixLinearDef_4 g →ₐ[ℚ] F),
    (∀ i, φ ⟨P.x i, P.mvpoly_poly_mem_lem_84 g i⟩ = ψ ⟨P.x i, P.mvpoly_poly_mem_lem_84 g i⟩) → φ = ψ

def IsArtinGaloisLePred170 : Prop :=
  ∀ (P : Pair) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) (U V : P.PolynomialRingsNs1768 f), U.A ≤ V.A →
    ∀ (d : ℕ) (ε : ℝ) (err : ℝ → ℝ), P.LogHeightDiscrFinrankStruct20 m k U d ε err → P.LogHeightDiscrFinrankStruct20 m k V d ε err

def IsArtinGaloisEqPred1714 : Prop :=
  ∀ (P : Pair) (r : Fin P.n → P.K), AlgebraicIndependent ℚ r →
    Algebra.IsAlgebraic (IntermediateField.adjoin ℚ (Set.range r)) P.K

def IsMvpolyPolyTotDegExistsPred26 : Prop :=
  ∀ (P : Pair) {N : ℕ} (f : Fin (N + 1) → P.K), f 0 ≠ 0 →
    Algebra.IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun i : Fin N => f i.succ / f 0)) P.K →
    ∃ (g : MvPolynomial (Fin (P.M + 1)) ℚ) (D : ℕ) (a : Fin (P.M + 1) → Fin (D + 1) → MvPolynomial (Fin N) ℚ),
      aeval P.x g ≠ 0 ∧ (∀ i, f i ∈ P.matrixLinearDef_4 g) ∧ (f 0)⁻¹ ∈ P.matrixLinearDef_4 g ∧
      (∀ i e, (a i e).totalDegree ≤ D) ∧
      (∀ i, (aeval (fun j : Fin N => f j.succ / f 0) (a i (Fin.last D)))⁻¹ ∈ P.matrixLinearDef_4 g) ∧
      (∀ i, aeval (fun j : Fin N => f j.succ / f 0) (a i (Fin.last D)) ≠ 0) ∧
      ∀ i, ∑ e : Fin (D + 1), aeval (fun j : Fin N => f j.succ / f 0) (a i e) * P.x i ^ (e : ℕ) = 0

end Arithmetic2.V.Bounded2
