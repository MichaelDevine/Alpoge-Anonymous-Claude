module
public import Proofs.MatrixLinear.RothMvpolyPoly1302

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

def mvpolyPolyPrimeDef_30 (R : ℕ) (i : Fin 3) : PolynomialRingsStruct234 R := Sum.inl (Fin.castSucc (Fin.castSucc i))

def mvpolyPolyDef_790 (p : ℕ) [Fact p.Prime] (n R : ℕ) (F : MvPolynomial (Fin 2) ℤ) :
    CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Option (Fin 3) => n) →ₐ[MatrixLinearNs370.AlgClosureLoc6 p] CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : PolynomialRingsStruct234 R => n) :=
  aeval fun v => Option.elim v.1.1 ((mvpolyPolyDef_1302 p n R F (Sum.inl 0)).coeff v.1.2)
    fun i => X (⟨(mvpolyPolyPrimeDef_30 R i, v.1.2), v.2⟩ : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct234 R => n))

def polynomialRingsDef_650 (d : ℕ) : Option (Fin 3) → ℝ := fun l => if l = some 2 ∨ l = none then (d : ℝ) else 1

def polynomialRingsDef_978 : Option (Fin 3) → ℝ := fun l => if l = none then 1 else 0

def polynomialRingsDef_300 : Option (Fin 3) → ℝ := fun l => if l = some 2 ∨ l = none then 1 else 0

def IsMvpolyPolyPrimeExistsPred74 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d t R : ℕ) (F : MvPolynomial (Fin 2) ℤ) (A : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)) (E : ℝ),
    F.IsHomogeneous d → A ∈ submoduleAbsDef_16 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 E →
    A ∈ idealWittPrimeDef p (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n) n (wittIdealPrimeDef p n F) t →
    ∃ Q ∈ submoduleAbsDef_16 p (fun _ : Option (Fin 3) => n) (MatrixLinearNs370.AlgClosureLoc6 p) (polynomialRingsDef_650 d) E ⊓ IsSubmoduleAbsLePred4 p (fun _ : Option (Fin 3) => n) (MatrixLinearNs370.AlgClosureLoc6 p) polynomialRingsDef_300 t,
      mvpolyPolyDef_790 p n R F Q = primeDef_244 p n R A

def IsMvpolyPolyPrimeLePred14 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d k R : ℕ) (F : MvPolynomial (Fin 2) ℤ) (Q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Option (Fin 3) => n)) (E : ℝ),
    1 ≤ d → F.IsHomogeneous d → E ≤ k →
    Q ∈ submoduleAbsDef_16 p (fun _ : Option (Fin 3) => n) (MatrixLinearNs370.AlgClosureLoc6 p) (polynomialRingsDef_650 d) E ⊓ IsSubmoduleAbsLePred4 p (fun _ : Option (Fin 3) => n) (MatrixLinearNs370.AlgClosureLoc6 p) polynomialRingsDef_978 1 →
    mvpolyPolyDef_790 p n R F Q ∈ submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n k (mvpolyPolyDef_1302 p n R F) * IsSubmoduleAbsLePred p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k

def IsMvpolyPolyPrimeLePred38 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d t R : ℕ) (F : MvPolynomial (Fin 2) ℤ) (Q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Option (Fin 3) => n))
    (E lam s M : ℝ) (τ : PolynomialRingsStruct234 R → ℝ), 1 ≤ d → F.IsHomogeneous d → 0 ≤ lam → M ≤ d * (1 + s) →
    τ (Sum.inl 0) ≤ (1 + s) * lam → τ (Sum.inl 1) ≤ (1 + s) * lam → τ (Sum.inl 2) ≤ M * lam →
    Q ∈ submoduleAbsDef_16 p (fun _ : Option (Fin 3) => n) (MatrixLinearNs370.AlgClosureLoc6 p) (polynomialRingsDef_650 d) E ⊓ IsSubmoduleAbsLePred4 p (fun _ : Option (Fin 3) => n) (MatrixLinearNs370.AlgClosureLoc6 p) polynomialRingsDef_300 t ⊓ IsSubmoduleAbsLtPred2 p (fun _ : Option (Fin 3) => n) (MatrixLinearNs370.AlgClosureLoc6 p) polynomialRingsDef_978 1 →
    mvpolyPolyDef_790 p n R F Q ∈ IsSubmoduleAbsLePred p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 E ⊓
        IsSubmoduleAbsLePred p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) τ (lam * ((1 + s) * E - ((t : ℝ) - 1) * ((1 + s) * d - M))) ⊓
        IsSubmoduleAbsLePred4 p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) (matrixLinearDef_618 R) ((t : ℝ) - 1)

end Arithmetic2.Roth
