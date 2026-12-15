import Proofs.ArtinGalois.ConeSystem
import Proofs.ConvexMeasure.MilnorWoodCoreArithmetic1216
import Proofs.PolynomialRings.MatrixLinearNs110ProdSumProd

noncomputable section

open Module Arithmetic2.V.EffectiveForm

namespace Arithmetic2.MilnorWood.Cone
open MatrixLinearNs110
open Hyperbolic (matrixNormSumDef Dominates)

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ]

structure ConvexMeasureNs12 (K : Type) where
  len : ℕ
  w : Fin 5 → Fin len → K
  m : ℕ

namespace ConvexMeasureNs12
variable (P : ConvexMeasureNs12 K) {R : Subalgebra k K}

def ncard_supp_eq_zero_of_lin_indep_lem (i : Fin 5) (φ : PolynomialRingsNs1702 R) : ℝ := Real.log (matrixNormSumDef (φ.suppCoeffDef (P.w i)))
def ψ : PolynomialRingsNs1702 R → ℝ := (P.m : ℝ)⁻¹ • (P.ncard_supp_eq_zero_of_lin_indep_lem 0 - P.ncard_supp_eq_zero_of_lin_indep_lem 1)
def θ : PolynomialRingsNs1702 R → ℝ := P.ncard_supp_eq_zero_of_lin_indep_lem 2 - P.ncard_supp_eq_zero_of_lin_indep_lem 3

variable (k) in
def IsArtinGaloisExistsPred282 (E : ℕ) : Prop := 0 < P.m ∧ (∀ i, ∃ l, P.w i l ≠ 0) ∧ (∀ l, Dominates k (P.w 2) (P.w 3 l)) ∧
  ∀ (n : ℕ) (ξ : Fin n → K), ∃ T : Finset K, ∀ (D : Fin n → Derivation k K K) (R : Subalgebra k K) (U : MatrixLinearNs626 (PolynomialRingsNs1702 R) n),
    PolynomialRingsStruct86 U ξ D → IsTranscendenceBasis k ξ → (∀ a ∈ T, a ∈ R) → (∀ i l, P.w i l ∈ R ∧ (P.w i l)⁻¹ ∈ R) →
      (∃ A : TowerConstants (PolynomialRingsNs1702 R), A.MatrixLinearStruct6 U P.ψ ∧ A.IsCoreArithmeticIffPred86 U P.θ) ∧ U.ArtinGaloisNs68 P.θ ∧
        ∀ ε > (0 : ℝ), U.EffectiveForm ((E : ℝ) • P.ψ - P.ncard_supp_eq_zero_of_lin_indep_lem 4 + ε • U.α)

end ConvexMeasureNs12

def ValStruct64 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n E j e : ℕ) (P : ConvexMeasureNs12 K)
  (D : Basis (Fin n) K (Derivation k K K)), 0 < n → FiniteDimensional (IntermediateField.adjoin k (Set.range (P.w 4))) K →
  P.IsArtinGaloisExistsPred282 k E → ∃ f ≠ (0 : K), ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → ∃ u : Fin n → K,
    ((∃ l', ∀ l, O.valuation (P.w 2 l) ≤ O.valuation (P.w 3 l')) → ∀ i, O.valuation (u i) = 1) ∧
      ∀ B, 1 ≤ B → (∀ p, O.valuation (P.w 4 p) ≤ B) → ∀ l p, ∃ l', O.valuation (P.w 0 l ^ j * P.w 4 p ^ e * f) ≤
        O.valuation (P.w 1 l') ^ j * B ^ (n + 2) * O.valuation (matrixLinearDef_1496 D u) ^ (j * P.m + e * E + 1)

def System.NcardValStruct (Q : System) : Prop := ∀ (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] (c : ℕ)
  (x : Fin Q.N → K), Q.IsWittSubspacePropPred52 x → gen x = ⊤ → Q.CombinatoricsGraphNs2 (algebraMap K L ∘ x) →
  (Q.forms (algebraMap K L ∘ x)).encard ≤ c → ∃ P : ConvexMeasureNs12 K, P.m ∣ Q.artinGaloisDef_40 c ∧ P.IsArtinGaloisExistsPred282 ℚ Q.E ∧
    insert 0 (Set.range (P.w 4)) = insert 0 (Set.range (Q.pow x)) ∧ ∀ O : ValuationSubring L, (∀ a : ℚ, (a : L) ∈ O) →
      (∀ a, Q.Below (algebraMap K L ∘ x) O a → ∀ l', ∃ l,
        O.valuation (a ^ P.m * algebraMap K L (P.w 1 l')) ≤ O.valuation (algebraMap K L (P.w 0 l))) ∧
      (Q.CoreArithmeticNs3170 (algebraMap K L ∘ x) O → ∃ l', ∀ l,
        O.valuation (algebraMap K L (P.w 2 l)) ≤ O.valuation (algebraMap K L (P.w 3 l')))

def IsArtinGaloisEqPred1878 : Prop := ∀ Q : System, Q.CoreArithmeticNs134 → Q.NcardValStruct → Q.WittSubspaceWeightsNs4

end Arithmetic2.MilnorWood.Cone
