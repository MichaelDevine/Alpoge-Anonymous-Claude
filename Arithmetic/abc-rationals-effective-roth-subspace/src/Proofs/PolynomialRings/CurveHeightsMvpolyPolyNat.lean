import Proofs.PolynomialRings.DDefsArtinGaloisNs1316

noncomputable section
namespace ExplicitBounds.CurveHeights
open Arithmetic2 Arithmetic2.D
open NumberField Polynomial

def IsMvpolyPolyNatDegExistsPred10 (cS : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N m a : ℕ) (F : Type) [Field F] [NumberField F], 2 ≤ N → 3 ≤ a * (N - 1) →
      (m = a * N ∨ m + 1 = a * N) →
    ∀ f : F[X], Squarefree f → f.natDegree = m →
      ∃ (G : (ArtinGaloisNs1316 F)[X]) (α β : F) (lam : ArtinGaloisNs1316 F), Data2 a N G α β lam ∧
        suppCoeffSumDef G + AbcStatement.ht α + AbcStatement.ht β + hP_2 lam ≤ cS N m * (1 + hU_2 f) ∧
        ∀ s t : F, s ^ N = f.eval t → G.eval₂ (MvPolynomial.eval ![1, t]) s = 0

def IsMvpolyPolyExistsPred152 (matrixDef_390 : ℕ → ℕ) : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] [NumberField F], 4 ≤ N → ∀ G : MvPolynomial (Fin 3) F, Smooth2 N G →
    ∃ (G' : (ArtinGaloisNs1316 F)[X]) (α β : F) (lam : ArtinGaloisNs1316 F), Data2 1 N G' α β lam ∧
      suppCoeffSumDef G' + AbcStatement.ht α + AbcStatement.ht β + hP_2 lam ≤ matrixDef_390 N * (1 + hP_2 G) ∧
      ∀ P : Fin 3 → F, P ≠ 0 → MvPolynomial.eval P G = 0 → ∀ i j, P i ≠ 0 →
        AbcStatement.ht (P j / P i) ≤ matrixDef_390 N * (1 + hP_2 G) ∨
        ∃ s t : F, G'.eval₂ (MvPolynomial.eval ![1, t]) s = 0 ∧ AbcStatement.ht (P j / P i) ≤
            matrixDef_390 N * (1 + hP_2 G + AbcStatement.ht t)

end ExplicitBounds.CurveHeights
