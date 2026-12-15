import Proofs.ArtinGalois.WittSubspaceNs696WittMatrix30
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section
variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

def wittDef_76 (g : MatrixLinearStruct60 N q (kappa5 N t)) (k : Fin N) (b : Fin (N - 1)) : MvpolyPolyMatrixStruct60 N q d (kappa5 N t) :=
  .inr (.inr (.inr (.inl (g, k, b))))

def wittDef_98 (M : ℤ) : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p) := Ring.inverse ((M : WittVector p
    (MatrixLinearNs370.AlgClosureLoc6 p)) ^ kappa5 N t)

def wittDef_86 (M : ℤ) (i : Fin d) (g : MatrixLinearStruct60 N q (kappa5 N t)) (a : Fin (N - 1) → WittVector p
    (MatrixLinearNs370.AlgClosureLoc6 p)) :
    ArtinGaloisNs1088 p (Fin (N + 1)) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t +
        1) :=
  Fin.cases (motive := fun _ => WittVector p (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) ×
      Fin d => kappa10 N q t + 1))
    (threeSiteGhzOrWittVar p _ (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs1618.u g, i)) fun k =>
    ∑ b, WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) ×
        Fin d => kappa10 N q t + 1)
      (wittDef_98 p N t M * a b) * threeSiteGhzOrWittVar p _ (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs1618.y' g k b, i)

def wittMatrixDef_4 (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) (B : Fin q → Matrix (Fin N) (Fin
    N) R) (M : ℤ)
    (i : Fin d) (g : MatrixLinearStruct60 N q (kappa5 N t)) (a : Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) :
    ArtinGaloisNs1088 p (Fin N) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) :=
  ArtinGaloisNs1088.map (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin (N + 1) => kappa10 N q t + 1) (wittDef_86 p N q d t M i g
      a)).toRingHom
    (ArtinGaloisNs1088.map (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin N => kappa10 N q t + 1)
        (submoduleDef_178 p (MatrixLinearNs370.AlgClosureLoc6 p) (kappa10 N q t) N fun k => (g.2 k : ℕ))).toRingHom
      (wittMatrixDef_12 p (MatrixLinearNs370.AlgClosureLoc6 p) (kappa10 N q t) N (wittMatrixWittDef_6 p N q d σ B i g.1)))

def wittMatrixDef_32 (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) (B : Fin q → Matrix (Fin N) (Fin
    N) R) (M : ℤ)
    (i : Fin d) (g : MatrixLinearStruct60 N q (kappa5 N t)) (a : Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) :
    ArtinGaloisNs1088 p (Fin N) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MvpolyPolyMatrixStruct60 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) :=
  fun j => ∑ k, WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MvpolyPolyMatrixStruct60 N q d
      (kappa5 N t) × Fin d => kappa10 N q t + 1)
      (wittMatrixWittDef_6 p N q d σ B i g.1 j k * wittDef_98 p N t M) *
    ∑ b, WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MvpolyPolyMatrixStruct60 N q d (kappa5 N t)
        × Fin d => kappa10 N q t + 1)
      (a b) * threeSiteGhzOrWittVar p _ (MatrixLinearNs370.AlgClosureLoc6 p) (wittDef_76 N q d t g k b, i)

def wittMatrixDef_34 (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) (B : Fin q → Matrix (Fin N) (Fin
    N) R)
    (val_fld_3768 : Fin d → Fin q) (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N) (i : Fin d) (g : MatrixLinearStruct60 N q (kappa5 N t))
    (a : Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) :
    ArtinGaloisNs1088 p (Fin N) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) :=
  ArtinGaloisNs1088.map (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : MvpolyPolyMatrixStruct60 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)
      (wittMatrixDef_30 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (kappa10 N q t + 1))).toRingHom
    (wittMatrixDef_32 p N q d t σ B M i g a)
end

end ExplicitBounds.WittSubspaceNs696
