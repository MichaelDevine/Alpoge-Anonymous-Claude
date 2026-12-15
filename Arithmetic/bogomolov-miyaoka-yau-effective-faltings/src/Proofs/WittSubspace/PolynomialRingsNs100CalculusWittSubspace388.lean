import Proofs.PolynomialRings.PolynomialRingsNs100MvpolyPolyDiscr
import Proofs.PolynomialRings.DMvpolyPolyNat
import Proofs.PolynomialRings.EAuxiliaryConstant
import Proofs.PolynomialRings.PolynomialRingsNs1992PolynomialRings1092
import Proofs.PolynomialRings.ConstantTuplePolynomialRings244
import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticLog
import Proofs.CoreArithmetic.ConstantFamilyCoreArithmetic800
import Proofs.PolynomialRings.WittSubspaceNs908PolynomialRingsStruct44
import Proofs.WittSubspace.Arithmetic2DiscrLogAbs
import Proofs.PolynomialRings.DPolynomialRingsLe
import Proofs.AbelianHeights.DAbelianHeightsLe
import Proofs.CombinatoricsGraph.CombinatoricsGraphShiftNShiftInfPlaceFinrank
import Proofs.AbelianHeights.DAbelianHeightsLePart2
import Proofs.MatrixLinear.DDerivativeMvpolyPolyDeriv
import Proofs.PolynomialRings.DMvpolyPoly704
import Proofs.WittSubspace.DMvpolyPolyInj
import Proofs.WittSubspace.DLemmasAbelianHeights626

namespace Arithmetic2.PolynomialRingsNs100
open D E

def wittSubspaceDef_388 (r n M : ℕ) : ℕ := ConstantTuple.absDef_420 n (r * M)
def wittSubspaceDef_996 (r c f s : ℕ) : ℕ := r + c + s * f + s * r + 1
def wittSubspaceDef_2 (b n k : ℕ) : ℕ := 2 * k * ConstantFamily.comparisonConstant b n (20 * k ^ 4)
def polynomialRingsDef_538 (m : ℕ) : ℕ := (100 * m ^ 3) ^ 12
def coreArithmeticDef_1508 (b k : ℕ) : ℕ := (2 * k + 2) ^ (7 * b + 13)
def coreArithmeticDef_1018 (a N _d : ℕ) : ℕ := 2 * (N + 1) ^ 2 * (a * N + N + 1)
def wittSubspaceDef_244 : ℕ → ℕ → ℕ → ℕ :=
  wittSubspaceDef_410 (IsAbelianHeightsLePred62 (IsCombinatoricsGraphLePred84 coreArithmeticDef_1018) IsAbelianHeightsLePred40)
    (mvpolyPolyInjDef_10 (matrixLinearDef_1178 coreArithmeticDef_1018) mvpolyPolyDef_704) (abelianHeightsDef_626 coreArithmeticDef_1018)
def wittSubspaceDef_282 (a N d : ℕ) : ℕ := blockSize (polynomialRingsDef_92 a N d)
def normDef (a N d : ℕ) : ℕ := coreArithmeticDef_1508 (24 * d + 28) (WittSubspaceNs908.polynomialRingsDef_150 (wittSubspaceDef_282 a N d))
def wittSubspaceDef_1044 (a N d : ℕ) : ℕ := wittSubspaceDef_2 (24 * d + 28) 2 (normDef a N d)
def IsMvpolyPolyCardLePred12 (a N d : ℕ) : ℕ := (polynomialRingsDef_538 (wittSubspaceDef_1044 a N d) + 1) * normDef a N d
def MatrixLinearNs108 (a N d : ℕ) : ℕ := wittSubspaceDef_244 a N d * ((IsMvpolyPolyCardLePred12 a N d + 1 + 1) * wittSubspaceDef_282 a N d + 1)
def shift (a N d : ℕ) : ℕ := max (max (CoreArithmeticNs3364.IsExpLePred30 2 (wittSubspaceDef_1044 a N d)) (IsMvpolyPolyCardLePred12 a N d))
  ((10 ^ 4 * wittSubspaceDef_282 a N d ^ 8 * (IsMvpolyPolyCardLePred12 a N d + 1)) ^ 2)

end Arithmetic2.PolynomialRingsNs100

noncomputable section
namespace Arithmetic2.PolynomialRingsNs100
open E PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

section Calculus
open MvPolynomial ConstantTuple

def MvpolyPolyCardStruct46 : Prop := ∀ (r n M p : ℕ) [Fact p.Prime], wittSubspaceDef_388 r n M < p →
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (N θ : ℝ) (Q : CoreArithmeticNs16 K fun _ : Fin r => n),
    0 < θ → N ≤ M * θ → Q ∈ IsSubmoduleAbsLePred p _ K 1 N →
    (∀ ω : Fin r → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ wittSubspaceDef_388 r n M) → Q ∈ submoduleDef_36 _ K (wittDef_82 p K ω) 1 θ) → Q = 0

def IsWittSubspaceEqPred1570 : Prop := MvpolyPolyCardStruct46 → PolynomialRingsNs1992.IsMvpolyPolyPrimeLePred4 wittSubspaceDef_388

def IsCardLePred48 : Prop := ∀ (T : WittSubspaceNs848) (b : ℕ), T.MatrixLinearNs126 → (∀ l, T.τ l ≤ 1) → Fintype.card T.ι * T.n ≤ b →
  IsPrimeExistsPred126 T (CoreArithmeticNs3364.IsExpLePred30 T.n (wittSubspaceDef_2 b T.n T.k)) (polynomialRingsDef_538 (wittSubspaceDef_2 b T.n T.k))

structure MatrixLinearNs364 (r b n s k R : ℕ) : Prop where
  matrix_linear_mem_of_mvpoly_poly_lem_134 : 100 * k ^ 3 + 24 ≤ R
  count : polynomialRingsDef_984 k s s / R < (artinGaloisDef_1422 k s / 2) ^ b
  theta : 3 ≤ artinGaloisDef_1422 k s * R
  measurableDef_6 : wittSubspaceDef_388 r n (polynomialRingsDef_390 k s) < R
  log : (k + 1 : ℝ) * Real.log ((matrix_linear_eq_of_cont_lem_18 r n k s + 2) * (k + 1)) + 2 ≤ polynomialRingsDef_244 k / k * R
  IsCombinatoricsGraphIffPred16 : (k + 2) ^ s * ((1 + (wittSubspaceDef_388 r n (polynomialRingsDef_390 k s) + 1) ^ r) + 4) ≤ R

def IsCardLePred98 : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k b R J₀ Q : ℕ), Fintype.card ι ≤ k →
    Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
    wittSubspaceDef_996 (Fintype.card ι) (Fintype.card κ) (Fintype.card φ) s * n ≤ b → MatrixLinearNs364 (Fintype.card ι) b n s k R →
    (∀ T : WittSubspaceNs848, T.MatrixLinearNs126 → (∀ l, T.τ l ≤ 1) → Fintype.card T.ι * T.n ≤ b → T.n = n → T.k = R → IsPrimeExistsPred126 T J₀ Q) →
    IsPrimeCoprimeSumExistsPred ι κ φ n s k (max J₀ ((Q + 1) * R)) ((Q + 1) * R)

def IsWittSubspaceEqPred1096 : Prop := PolynomialRingsNs1992.IsMvpolyPolyPrimeLePred4 wittSubspaceDef_388 → IsCardLePred98

def IsWittSubspaceLePred54 : Prop := ∀ r b k : ℕ, 1000 ≤ k → r ≤ k → 3 * r ≤ b → 1 ≤ b → MatrixLinearNs364 r b 2 1 k (coreArithmeticDef_1508 b k)

def IsCardLePred60 : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q : ℕ), Fintype.card ι ≤ k →
    Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
    IsPrimeCoprimeSumExistsPred (WittSubspaceNs908.PolynomialRingsStruct44 ι φ s) (WittSubspaceNs908.PolynomialRingsStruct392 κ φ s) φ n s (WittSubspaceNs908.polynomialRingsDef_150 k) J₀ Q →
    PolynomialRingsNs32 ι κ φ n s k (max J₀ ((10 ^ 4 * k ^ 8 * (Q + 1)) ^ 2)) (Q + 1)

def IsWittSubspaceEqPred758 : Prop := ∀ a N d : ℕ,
  MvpolyPolyDiscrStruct4 d (Fin 5) (Fin 2) 2 1 (D.polynomialRingsDef_92 a N d) (shift a N d) ((IsMvpolyPolyCardLePred12 a N d + 1 + 1) * wittSubspaceDef_282 a N d)

def IsPolyEqPred6 : Prop := IsCardLePred48 → IsCardLePred98 → IsWittSubspaceLePred54 → IsCardLePred60 → IsCardLePred122 blockSize → IsWittSubspaceEqPred758
end Calculus

section Field
open NumberField Polynomial D
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

def IsMvpolyPolyFinrankExistsPred34 (c : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d J₀ Q : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (ArtinGaloisNs1316 F)[X]) (α β : F) (lam : ArtinGaloisNs1316 F), Data2 a N G α β lam →
  ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    ((c a N d * (Q + 1) : ℕ) : ℝ) * mvpolyPolyDiscrDef G α β lam < AbcStatement.ht t → (J₀ : ℝ) ≤ AbcStatement.ht t →
    ∃ (J : ℝ) (ArtinGaloisNs1534 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F) (h_step_hyp_50668 : ℝ) (M : ℤ),
      (J₀ : ℝ) ≤ J ∧ Q * (1 + Real.log |(discr F : ℝ)|) ≤ J ∧ 0 ≤ h_step_hyp_50668 ∧
      (∀ l, Real.log (max 1 (house (z l : F))) ≤ h_step_hyp_50668 * wt a l * J ∧ h_step_hyp_50668 * wt a l ≤ 1 / 5) ∧
      (∀ i, (rho ArtinGaloisNs1534 m0 i).totalDegree ≤ polynomialRingsDef_92 a N d ∧
        (∀ m, Q * Real.log (max 1 (house (((rho ArtinGaloisNs1534 m0 i).coeff m : 𝓞 F) : F))) ≤ J) ∧
        MvPolynomial.eval z (rho ArtinGaloisNs1534 m0 i) = 0) ∧
      artinGaloisDef (Algebra.norm ℤ (z 0)) ≤ J / 5 ∧
      (d * polynomial_rings_ne_zero_lem_12 a N * h_step_hyp_50668 : ℝ) + 1 / polynomialRingsDef_92 a N d ≤ (polynomial_rings_ne_zero_lem_12 a N + 1 : ℕ) * (artinGaloisDef (Algebra.norm ℤ (z 0)) / J) ∧
      M ≠ 0 ∧ artinGaloisDef M ≤ polynomialRingsDef_92 a N d * J ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (AlgClosureLoc6 p)), ¬ (p : ℤ) ∣ M → polynomialRingsDef_92 a N d < p →
        ∃ (α' β' : AlgClosureLoc6 p) (h_step_hyp_60558 : ArtinGaloisNs1316 (AlgClosureLoc6 p)), PolynomialRingsBoxNs2 a N (ArtinGaloisNs1534.map (MvPolynomial.map σ)) ∧
          DerivIrredStruct a N ((ArtinGaloisNs1534.map (MvPolynomial.map σ)).map (MvPolynomial.map wittPrimeDef_28)) α' β' h_step_hyp_60558 ∧
          MvPolynomial.eval ![0, 1] (tensor_liouville_le_lem_2 ((ArtinGaloisNs1534.map (MvPolynomial.map σ)).map (MvPolynomial.map wittPrimeDef_28))
            (derivative ((ArtinGaloisNs1534.map (MvPolynomial.map σ)).map (MvPolynomial.map wittPrimeDef_28)))) ≠ 0 ∧
          MvPolynomial.eval ![wittPrimeDef_28 (σ (z 0)), wittPrimeDef_28 (σ (z 2))]
            (tensor_liouville_le_lem_2 ((ArtinGaloisNs1534.map (MvPolynomial.map σ)).map (MvPolynomial.map wittPrimeDef_28))
              (derivative ((ArtinGaloisNs1534.map (MvPolynomial.map σ)).map (MvPolynomial.map wittPrimeDef_28)))) ≠ 0 ∧
          wittPrimeDef_28 (σ (z 0)) ≠ 0 ∧ wittPrimeDef_28 (σ m0) ≠ 0 ∧
          ∀ q, MvPolynomial.eval (fun l => σ (z l)) (rho (ArtinGaloisNs1534.map (MvPolynomial.map σ)) (σ m0) q) = 0

def IsWittSubspaceEqPred366 : Prop := IsMvpolyPolyFinrankLePred8 coreArithmeticDef_1018 → IsMvpolyPolyFinrankNeZeroPred4 IsAbelianHeightsLePred40 → IsMvpolyPolyFinrankExistsPred34 wittSubspaceDef_244

def IsWittSubspaceEqPred884 : Prop := IsMvpolyPolyFinrankExistsPred34 wittSubspaceDef_244 → IsWittMvpolyPolyLtPred18 → IsWittMvpolyPolyExistsPred28 → IsWittSubspaceEqPred758 →
  ∀ a N d, MvpolyPolyDiscrStruct a N d (MatrixLinearNs108 a N d) (shift a N d)
end Field

section CoreArithmeticNs2644
def IsCoreArithmeticLePred398 : Prop := ∀ a N d : ℕ, 1 ≤ a → 2 ≤ N → 1 ≤ d → wittSubspaceDef_282 a N d ≤ (15 * a * N * d) ^ 36 ∧
  48 * d + 56 ≤ WittSubspaceNs908.polynomialRingsDef_150 (wittSubspaceDef_282 a N d) ∧ 2 * WittSubspaceNs908.polynomialRingsDef_150 (wittSubspaceDef_282 a N d) + 2 ≤ (15 * a * N * d) ^ 288
def IsWittSubspaceLePred16 : Prop := ∀ b R : ℕ, 52 ≤ b → (2 * b) ^ (7 * b) ≤ R → wittSubspaceDef_2 b 2 R ≤ R ^ (602 * b ^ 2)
def IsWittSubspaceLePred102 : Prop := 200 * coreArithmeticDef_1440 2000 2 ^ 2 ≤ 11 * 10 ^ 25
def IsWittSubspaceLePred132 : Prop := ∀ a N d : ℕ, 1 ≤ a → 2 ≤ N → 1 ≤ d → wittSubspaceDef_244 a N d ≤ (15 * a * N * d) ^ 40
def IsWittSubspaceLePred106 : Prop := ∀ a N d : ℕ, 1 ≤ a → 2 ≤ N → 1 ≤ d →
  MatrixLinearNs108 a N d ≤ (15 * a * N * d) ^ (10 ^ 13 * d ^ 3) ∧ shift a N d ≤ (15 * a * N * d) ^ (10 ^ 38 * d ^ 3)
def IsWittSubspaceEqPred738 : Prop := IsCoreArithmeticLePred398 → IsWittSubspaceLePred16 → IsWittSubspaceLePred102 → IsWittSubspaceLePred132 → IsWittSubspaceLePred106
end CoreArithmeticNs2644

def IsWittSubspaceEqPred704 : Prop :=
  (∀ a N d, MvpolyPolyDiscrStruct a N d (MatrixLinearNs108 a N d) (shift a N d)) → IsWittSubspaceLePred106 → IsPolynomialRingsEqPred960
def IsWittSubspaceEqPred782 : Prop := D.IsMvpolyPolyNatDegExistsPred10 (fun _ m => m + 2) → IsPolynomialRingsEqPred960 → IsDiscrFinrankLogLePred2
def IsWittSubspaceEqPred752 : Prop := D.IsMvpolyPolyExistsPred152 (fun N => 100 * (N + 1) ^ 6) → IsPolynomialRingsEqPred960 → IsMvpolyPolyDiscrNeZeroPred

end Arithmetic2.PolynomialRingsNs100
