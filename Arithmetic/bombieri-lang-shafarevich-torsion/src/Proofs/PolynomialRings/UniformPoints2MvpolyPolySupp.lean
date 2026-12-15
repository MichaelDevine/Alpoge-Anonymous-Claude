import Proofs.PolynomialRings.UniformPoints2PolynomialRingsNs2010
import Proofs.WittSubspace.ArtinGaloisNs928ArtinGaloisNs2818

set_option autoImplicit false
noncomputable section
namespace UniformPoints2
open MvPolynomial IntermediateField Set
open Filter hiding map
open UniformBounds (MatrixLinearStruct36 ArtinGaloisStruct382 IsMatrixLinearEqPred320 IsMvpolyPolyValNeZeroPred ht)
open SmoothHypersurfaces.EffectiveForm (LinearRecurrenceNatNs8)
open ArtinGaloisNs3042 (polyIdealPrimeDef Over valDef_34)
open PolynomialRingsNs (Place MatrixLinearNs232 deg_ne_lem)
open Fintype (card)
section IsCombinatoricsGraphIffPred16
variable {k K ι ν τ τ' : Type} [Field k] [Field K] [Algebra k K] [Fintype ι]
def mvpolyPolySuppDef_90 (O : ValuationSubring K) (F : MvPolynomial τ K) : O.ValueGroup := F.support.sup fun α => O.valuation (F.coeff α)
def MatrixLinearGenNs (δ : ℕ) (P : MvPolynomial τ (MvPolynomial ι k)) : Prop := (∀ q, (∀ α, q ∣ P.coeff α) → IsUnit q) ∧ (P.support.sup fun α => (P.coeff α).totalDegree) = δ
def mvpolyPolyMvpolyDef_202 (y : ι → K) (P : MvPolynomial τ (MvPolynomial ι k)) : MvPolynomial τ K := map (aeval y : MvPolynomial ι k →ₐ[k] K).toRingHom P
def matrix_linear_eq_of_mvpoly_poly_lem_4 (c : K) (R : MvPolynomial (Option τ) K) : MvPolynomial τ K := aeval (fun o : Option τ => o.elim (C c) X) R
def artin_galois_le_lem_2234 (t : ν → k) (N : MvPolynomial (τ ⊕ ι ⊕ ν) k) : MvPolynomial τ (MvPolynomial ι k) := aeval (Sum.elim X (Sum.elim (C ∘ X) (C ∘ C ∘ t))) N
def MatrixLinearNs1510 (v : Place k K) (α : ν → K) (t : ν → k) : Prop := ∀ j, v.ArtinGaloisNs3068 (α j - algebraMap k K (t j)) 1
def PolynomialRingsNs1332 (X : Set (ν → k)) (x x' : ν → k) : Prop := ∃ (E : Type) (_ : Field E) (_ : Algebra k E) (_ : MatrixLinearNs232 k E) (α : ν → E) (v v' : Place k E), MatrixLinearNs1510 v α x ∧ MatrixLinearNs1510 v' α x' ∧ ∀ w t, MatrixLinearNs1510 w α t → t ∈ X
variable (k) (y : ι → K)
def IsMvpolyPolyEqPred126 (O : ValuationSubring K) : Prop := Over k O ∧ ∀ (τ : Type) δ (P : MvPolynomial τ (MvPolynomial ι k)), MatrixLinearGenNs δ P → mvpolyPolySuppDef_90 O (mvpolyPolyMvpolyDef_202 y P) = ht y O ^ δ
def val_iff_lem_8 (F : MvPolynomial τ K) : MvPolynomial τ (AlgebraicClosure K) := ∏ᶠ s : K →ₐ[adjoin k (range y)] AlgebraicClosure K, map s.toRingHom F
def PolynomialRingsNs64 (δ : ℕ) (F : MvPolynomial τ K) : Prop := ∃ c ≠ (0 : AlgebraicClosure K), ∃ P : MvPolynomial τ (MvPolynomial ι k), MatrixLinearGenNs δ P ∧ val_iff_lem_8 k y F = C c * mvpolyPolyMvpolyDef_202 (algebraMap K _ ∘ y) P
def Le (g : ℕ) (F : MvPolynomial τ K) (G : MvPolynomial τ' K) : Prop := ∃ φ ≠ (0 : K), ∀ O, IsMvpolyPolyEqPred126 k y O → O.valuation φ * mvpolyPolySuppDef_90 O F ≤ mvpolyPolySuppDef_90 O G * ht y O ^ g
def MatrixLinearNs1610 (σ : Type) [Fintype σ] [DecidableEq σ] (O : ValuationSubring K) (b : ι) : Prop := y b ≠ 0 ∧ (∀ l, y l / y b ∈ O) ∧ ∃ (u : σ → K) (i : σ), IsMvpolyPolyValNeZeroPred k O u i ∧ ∀ j ≠ i, u j ∈ range fun l => y l / y b
end IsCombinatoricsGraphIffPred16
def IsPolynomialRingsEqPred1150 (p : ∀ (k K ι τ : Type) [Field k] [Field K] [Algebra k K] [Fintype ι], (ι → K) → Prop) : Prop :=
  IsMatrixLinearEqPred320 fun k K ι _ _ _ _ _ => IsAlgClosed k → Nonempty ι → ∀ (τ : Type) (y : ι → K), IsTranscendenceBasis k y → p k K ι τ y

def MvpolyPolyStruct196 : Prop := ∀ (K τ : Type) [Field K] (O : ValuationSubring K) (F G : MvPolynomial τ K), mvpolyPolySuppDef_90 O (F * G) = mvpolyPolySuppDef_90 O F * mvpolyPolySuppDef_90 O G
def IsMvpolyPolyTotDegExistsPred38 : Prop := MatrixLinearStruct36 fun k K _ _ _ => ∀ (ι : Type) [Fintype ι] [Nonempty ι] (y : ι → K), AlgebraicIndependent k y → ∀ a ∈ adjoin k (range y), a ≠ 0 → ∀ δ δ' : ℕ,
  (∀ O, IsMvpolyPolyEqPred126 k y O → O.valuation a * ht y O ^ δ' ≤ ht y O ^ δ) → ∃ p : MvPolynomial ι k, a = aeval y p ∧ p.totalDegree + δ' ≤ δ
def IsMvpolyPolyCoeffIffPred4 : Prop := IsPolynomialRingsEqPred1150 fun k K _ τ _ _ _ _ y => ∀ F : MvPolynomial τ K, (∀ α, (val_iff_lem_8 k y F).coeff α ∈ adjoin k (range (algebraMap K (AlgebraicClosure K) ∘ y))) ∧ (F ≠ 0 ↔ ∃ δ, PolynomialRingsNs64 k y δ F)
def IsMvpolyPolyNePred4 : Prop := IsPolynomialRingsEqPred1150 fun k K _ τ _ _ _ _ y => (∀ φ ≠ (0 : K), PolynomialRingsNs64 k y 0 (C φ : MvPolynomial τ K)) ∧ ∀ (F : MvPolynomial τ K) δ δ', PolynomialRingsNs64 k y δ F → (∀ G, PolynomialRingsNs64 k y δ' G → PolynomialRingsNs64 k y (δ + δ') (F * G)) ∧
  ∀ (τ' : Type) (G : MvPolynomial τ' K), PolynomialRingsNs64 k y δ' G → Le k y 0 F G → δ ≤ δ' ∧ Le k y (δ' - δ) G F
def IsMvpolyPolyExistsPred266 : Prop := IsPolynomialRingsEqPred1150 fun k K _ τ _ _ _ _ y => ∀ R : MvPolynomial (Option τ) K, (∀ c, matrix_linear_eq_of_mvpoly_poly_lem_4 (algebraMap k K c) R ≠ 0) →
  ∃ (δ : ℕ) (B : MvPolynomial (Option τ) K), PolynomialRingsNs64 k y δ B ∧ (∀ c, Le k y 0 (matrix_linear_eq_of_mvpoly_poly_lem_4 (algebraMap k K c) R) B) ∧ ∀ᶠ c in cofinite, PolynomialRingsNs64 k y δ (matrix_linear_eq_of_mvpoly_poly_lem_4 (algebraMap k K c) R)
def IsMvpolyPolyAbsExistsPred12 : Prop := ArtinGaloisNs928.IsPolynomialRingsEqPred1400 fun k E _ _ _ ψ => ∀ (ν : Type) [Fintype ν], ∀ α ≠ (0 : ν → E), ∃ R : MvPolynomial (Option ν) k, ∀ c : k, ∃ (v : Fin (deg_ne_lem k ψ) → Place k E) (t : Fin (deg_ne_lem k ψ) → ν → k),
  matrix_linear_eq_of_mvpoly_poly_lem_4 c R = ∏ i, ∑ j, C (t i j) * X j ∧ range v = {w | w.ArtinGaloisNs3068 (ψ - algebraMap k E c) 1} ∧ ∀ i, t i ≠ 0 ∧ ∃ e : E, MatrixLinearNs1510 (v i) (e • α) (t i)
def IsMvpolyPolySumExistsPred18 : Prop := IsPolynomialRingsEqPred1150 fun k K _ τ _ _ _ _ y => ∀ (ν : Type) [Fintype ν] (μ : ν → MvPolynomial τ K) (X : Set (ν → k)) δ x x', (∀ t ∈ X, PolynomialRingsNs64 k y δ (∑ j, t j • μ j)) → PolynomialRingsNs1332 X x x' →
  ∃ g, ∀ J, Le k y g ((∑ j, x' j • μ j) ^ J) ((∑ j, x j • μ j) ^ J)

def IsPolynomialRingsExistsPred142 : Prop := MatrixLinearStruct36 fun k K _ _ _ => ∀ (ι : Type) [Fintype ι] (ξ : ι → K), ∃ n ≤ card ι, ∃ y : Fin n → K, AlgebraicIndependent k y ∧ (∀ i, y i ∈ UniformBounds.coreArithmeticDef_62 k ξ) ∧
  (∀ O, Over k O → ht ξ O = ht y O) ∧ ∀ l, IsIntegral (Algebra.adjoin k (range y)) (ξ l)
def IsAbsSumExistsPred20 : Prop := ArtinGaloisStruct382 fun k _ => ∀ (K ι ν : Type) [Field K] [Algebra k K] [Fintype ι] [Fintype ν] (ξ : ν → K) (a : ι → ν → k), let y := fun i => ∑ j, a i j • ξ j; let X := {x : ν → k | polyIdealPrimeDef k ξ ≤ polyIdealPrimeDef k x}
  AlgebraicIndependent k y → (∀ l, IsIntegral (Algebra.adjoin k (range y)) (ξ l)) → ∀ x ∈ X, ∃ s ∈ X, (∀ i, ∑ j, a i j * s j = 0) ∧ (x = s ∨ PolynomialRingsNs1332 X x s)
def IsNcardExistsPred28 : Prop := LinearRecurrenceNatNs8 fun σ B => ArtinGaloisStruct382 fun k _ => ∀ N ≤ σ, ∀ X : Set (Fin N → k), UniformBounds.GeneralPosition.CutOutInWeight σ X → ∃ S : Set (Fin N → k), S.encard ≤ B ∧ ∀ x ∈ X, ∃ s ∈ S, x = s ∨ PolynomialRingsNs1332 X x s
def SumStruct4 : Prop := ArtinGaloisStruct382 fun k _ => ∀ (ι τ : Type) [Fintype ι] δ (P : MvPolynomial τ (MvPolynomial ι k)), MatrixLinearGenNs δ P ↔ (∀ α, (P.coeff α).totalDegree ≤ δ) ∧ ∃ (p q : ι → k) (A : (τ →₀ ℕ) → Polynomial k),
  let r := fun α => aeval (fun i => Polynomial.C (p i) + Polynomial.C (q i) * Polynomial.X) (P.coeff α); (∃ α, (r α).coeff δ ≠ 0) ∧ (∀ α, (A α).natDegree ≤ δ) ∧ ∑ α ∈ P.support, A α * r α = 1
def IsMvpolyPolyTotDegExistsPred32 : Prop := LinearRecurrenceNatNs8 fun σ B => ArtinGaloisStruct382 fun k _ => ∀ (τ ι ν : Type) [Fintype τ] [Fintype ι] [Fintype ν] (N : MvPolynomial (τ ⊕ ι ⊕ ν) k), card τ + card ι + card ν ≤ σ → N.totalDegree ≤ σ → ∀ δ,
  ∃ M ≤ B, ∃ (X : Set (Fin M → k)) (e : ν ↪ Fin M), UniformBounds.GeneralPosition.CutOutInWeight B X ∧ (· ∘ e) '' X = {t | ∃ c ≠ (0 : MvPolynomial ι k), ∃ P : MvPolynomial τ (MvPolynomial ι k), MatrixLinearGenNs δ P ∧ artin_galois_le_lem_2234 t N = C c * P}
def IsMvpolyPolyFinrankExistsPred30 : Prop := IsPolynomialRingsEqPred1150 fun k K ι τ _ _ _ _ y => ∀ (ν : Type) [Fintype ν] (μ : ν → MvPolynomial τ K) (c : ℕ), (∀ j, (μ j).totalDegree ≤ 1 ∧ ∀ O, Over k O → mvpolyPolySuppDef_90 O (μ j) ≤ ht y O ^ c) →
  ∃ N : MvPolynomial (τ ⊕ ι ⊕ ν) k, N.totalDegree ≤ (c + 2) * Module.finrank (adjoin k (range y)) K ∧ ∀ t, val_iff_lem_8 k y (∑ j, t j • μ j) = mvpolyPolyMvpolyDef_202 (algebraMap K _ ∘ y) (artin_galois_le_lem_2234 t N)
def IsPolynomialRingsMemPred18 : Prop := IsMatrixLinearEqPred320 fun k K σ _ _ _ _ _ => ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (x : ι → K) (y : κ → K), 1 ∈ range x → IsTranscendenceBasis k y → (∀ O, Over k O → ht x O = ht y O) →
  ∀ O b, MatrixLinearNs1610 k x σ O b → IsMvpolyPolyEqPred126 k y O
def IsValExistsPred50 : Prop := LinearRecurrenceNatNs8 fun s B => IsMatrixLinearEqPred320 fun k K σ _ _ _ _ _ => IsAlgClosed k → ∀ M ≤ s, ∀ x : Fin M → K, 1 ∈ range x → adjoin k (range x) = ⊤ → MatrixLinearNs100 k s x → ∀ U : Fin (B + 1) → Fin s → K,
  (∀ i, U i ≠ 0 ∧ ∀ l, U i l ∈ UniformBounds.coreArithmeticDef_62 k x ^ s) → ∃ i j, i < j ∧ ∃ g, ∀ J, ∃ φ ≠ (0 : K), ∀ O b, MatrixLinearNs1610 k x σ O b → O.valuation φ * valDef_34 O (U j) ^ J ≤ valDef_34 O (U i) ^ J * ht x O ^ g
def IsPolynomialRingsEqPred194 : Prop := IsPolynomialRingsExistsPred142 → IsMvpolyPolyFinrankExistsPred30 → IsMvpolyPolyTotDegExistsPred32 → IsNcardExistsPred28 → IsMvpolyPolySumExistsPred18 → IsPolynomialRingsMemPred18 → IsValExistsPred50
end UniformPoints2
