import Proofs.PolynomialRings.DDefsArtinGaloisNs1316

noncomputable section
namespace Arithmetic2.PolynomialRingsNs100
open NumberField Polynomial D

def MvpolyPolyDiscrStruct (a N d : ℕ) (A B : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (G : (ArtinGaloisNs1316 F)[X]) (α β : F) (lam : ArtinGaloisNs1316 F), Data2 a N G α β lam →
      ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
        AbcStatement.ht t ≤ A * (1 + suppCoeffSumDef G + AbcStatement.ht α + AbcStatement.ht β + hP_2 lam + Real.log |(discr F : ℝ)|) + B

def IsPolynomialRingsEqPred960 : Prop := ∀ a N d : ℕ,
  MvpolyPolyDiscrStruct a N d ((15 * a * N * d : ℝ) ^ (10 ^ 13 * d ^ 3)) ((15 * a * N * d : ℝ) ^ (10 ^ 38 * d ^ 3))

def IsDiscrFinrankLogLePred2 : Prop := ∀ N m d : ℕ, SuperellipticCondition N m →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ f : F[X], Squarefree f → f.natDegree = m → ∀ s t : F, s ^ N = f.eval t →
      AbcStatement.ht t ≤ (15 * (m + 1) * d : ℝ) ^ (2 * 10 ^ 13 * d ^ 3) * (1 + hU_2 f + Real.log |(discr F : ℝ)|) +
        (15 * (m + 1) * d : ℝ) ^ (10 ^ 38 * d ^ 3)

def IsMvpolyPolyDiscrNeZeroPred : Prop := ∀ N d : ℕ, 4 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ G : MvPolynomial (Fin 3) F, Smooth2 N G → ∀ P : Fin 3 → F, MvPolynomial.eval P G = 0 → ∀ i j, P i ≠ 0 →
      AbcStatement.ht (P j / P i) ≤ (15 * N * d : ℝ) ^ (2 * 10 ^ 13 * d ^ 3) * (1 + hP_2 G + Real.log |(discr F : ℝ)|) +
        (15 * N * d : ℝ) ^ (2 * 10 ^ 38 * d ^ 3)

end Arithmetic2.PolynomialRingsNs100
