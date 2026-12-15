import Proofs.ArtinGalois.WittSubspaceFieldNsWittMatrix28

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2

section
variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

def wittDef_22 (g : Fin q) (k : Fin N) (b : Fin (N - 1)) : MatrixLinearStruct120 N q d :=
  .inr (.inr (.inr (.inl (g, k, b))))

def wittDef_100 (M : ℤ) : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p) :=
  Ring.inverse ((M : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) ^ prod_eq_lem_196 N q t)

def wittDef_8 (M : ℤ) (i : Fin d) (g : Fin q) (a : Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) :
    ArtinGaloisNs1088 p (Fin N) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) := fun k =>
    ∑ b, WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs966 N q d × Fin d =>
        coreArithmeticDef_1244 N q t + 1)
      (wittDef_100 p N q t M * a b) * threeSiteGhzOrWittVar p _ (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs966.y' g k b, i)

def wittMatrixDef_18 (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ)
    (i : Fin d) (g : Fin q) (a : Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) :
    ArtinGaloisNs1088 p (Fin N) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) :=
  ArtinGaloisNs1088.map (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin N => coreArithmeticDef_1244 N q t + 1) fun k =>
      threeSiteGhzOrWittVar p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs966.u g k, i) ^ prod_eq_lem_196 N q t *
        wittDef_8 p N q d t M i g a k).toRingHom
    (wittMatrixDef_12 p (MatrixLinearNs370.AlgClosureLoc6 p) (coreArithmeticDef_1244 N q t) N (wittMatrixWittDef_2 p N q d σ B i g))

def wittMatrixDef_2 (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ)
    (i : Fin d) (g : Fin q) (a : Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) :
    ArtinGaloisNs1088 p (Fin N) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearStruct120 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) :=
  fun j => ∑ k, WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ :
      MatrixLinearStruct120 N q d × Fin d => coreArithmeticDef_1244 N q t + 1)
      (wittMatrixWittDef_2 p N q d σ B i g j k * wittDef_100 p N q t M) *
    ∑ b, WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearStruct120 N q d × Fin d =>
        coreArithmeticDef_1244 N q t + 1)
      (a b) * threeSiteGhzOrWittVar p _ (MatrixLinearNs370.AlgClosureLoc6 p) (wittDef_22 N q d g k b, i)

def wittMatrixDef_16 (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R)
    (val_fld_3768 : Fin d → Fin q) (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) :
    ArtinGaloisNs1088 p (Fin N) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) :=
  ArtinGaloisNs1088.map (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : MatrixLinearStruct120 N q d × Fin d => coreArithmeticDef_1244 N q t + 1)
      (wittMatrixDef_28 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (coreArithmeticDef_1244 N q t + 1))).toRingHom
    (wittMatrixDef_2 p N q d t σ B M i g a)
end

end ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs
