import Proofs.CoreArithmetic.GenusSmooth2
import Proofs.CoreArithmetic.PolynomialRingsNs50WittSubspaceNs56
import Proofs.ArtinGalois.ConeConvexMeasureNs12

noncomputable section

open MvPolynomial Arithmetic2.V.EffectiveForm
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Genus
open Cone

variable {g : ℕ}

def CoreArithmeticNs2430.combinatorics_graph_eq_of_finrank_lem {R : Type} [CommRing R] {N : ℕ} (C : CoreArithmeticNs2430 R g) (co : Fin N → ℕ × ℤ) (p : Fin N) : R :=
  C.c (co p).1 (co p).2

def CoreArithmeticNs2430.IsForm {R : Type} [CommRing R] (C : CoreArithmeticNs2430 R g) (S : Finset ℕ) : Prop :=
  C.CoreArithmeticModelNs ∧ C.PolynomialRingsNs34 ∧ C.PolynomialRingsNs74 ∧ C.card_le_of_prime_lem_16 = S

structure ArtinGaloisNs138 (g : ℕ) (S₀ : Finset ℕ) (Q : System) (co : Fin Q.N → ℕ × ℤ) (cell : Fin Q.r → Finset ℕ) : Prop where
  box : Set.range co = matrixLinearDef_1230 g ∧ (∀ p, Q.wt p = (co p).2) ∧ ∀ p, p ∈ Q.matrix_linear_eq_lem_10600 ↔ co p ∈ matrixLinearDef_1268 g
  matrix_linear_le_lem_2140 : Q.W = small g ∧ Q.E = small g * (1 + ∑ i ∈ S₀, i)
  cells : cell Q.base = S₀ ∧ Function.Injective cell ∧ Set.range cell = {S | IsCardLePred18 g S}
  point : ∀ (L : Type) [Field L] [CharZero L] (x : Fin Q.N → L),
    (∀ i, aeval x (Q.eqn i) = 0) ↔ ∃ C : CoreArithmeticNs2430 L g, C.IsForm S₀ ∧ C.combinatorics_graph_eq_of_finrank_lem co = x
  forms : ∀ (L : Type) [Field L] [CharZero L] (C : CoreArithmeticNs2430 L g), C.IsForm S₀ → ∀ z,
    z ∈ Q.forms (C.combinatorics_graph_eq_of_finrank_lem co) ↔ ∃ b D, C.CoreArithmeticNs3540 (cell z.1) b D ∧ D.combinatorics_graph_eq_of_finrank_lem co = z.2
  core_arithmetic_eq_lem_5498 : ∀ (L : Type) [Field L] [CharZero L] (C : CoreArithmeticNs2430 L g) S b, C.IsForm S₀ → Q.CoreArithmeticNs3540 (C.combinatorics_graph_eq_of_finrank_lem co) S b →
    ∀ v : Fin Q.N ⊕ Fin Q.A → L,
      (∀ i, ∑ l, v l * aeval (Sum.elim (C.combinatorics_graph_eq_of_finrank_lem co) b) (pderiv (Sum.inr l) (Q.IsSubmoduleMatrixMatrixIffPred S i)) = 0) → v = 0
  discr : ∀ (R : Type) [CommRing R] (D : CoreArithmeticNs2430 R g) S, IsUnit (small g : R) → D.CoreArithmeticModelNs → D.PolynomialRingsNs74 → D.card_le_of_prime_lem_16 = cell S →
    D.CoreArithmeticNs946 fun l => aeval (D.combinatorics_graph_eq_of_finrank_lem co) (Q.δ S l)

def IsWittSubmoduleMatrixLePred : Prop := ∀ G G', CoreArithmeticNs78 1 G G' → ∀ (g : ℕ) (S₀ : Finset ℕ), 0 < g → IsCardLePred18 g S₀ →
  ∃ Q co cell, ArtinGaloisNs138 g S₀ Q co cell ∧ Q.PolynomialRingsNs10 (G' g)

def IsPolynomialRingsLtPred120 (P : System → Prop) : Prop := ∀ g S₀ Q co cell, 0 < g → ArtinGaloisNs138 g S₀ Q co cell → P Q

def CoreArithmeticClosureNs (Q : System) {R : Type} [CommRing R] (x : Fin Q.N → R) {len : ℕ} (w : Fin 5 → Fin len → R) (m : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (ρ : R →+* L), Q.IsWittSubspacePropPred52 (ρ ∘ x) ∧ (∀ i, ∃ l, ρ (w i l) ≠ 0) ∧
    ∀ O : ValuationSubring L, (∀ l, ∃ l', O.valuation (ρ (w 3 l)) ≤ O.valuation (ρ (w 2 l'))) ∧ (Q.CombinatoricsGraphNs2 (ρ ∘ x) →
      (∀ a, Q.Below (ρ ∘ x) O a ↔ ∀ l', ∃ l, O.valuation (a ^ m * ρ (w 1 l')) ≤ O.valuation (ρ (w 0 l))) ∧
      (Q.CoreArithmeticNs3170 (ρ ∘ x) O ↔ ∃ l', ∀ l, O.valuation (ρ (w 2 l)) ≤ O.valuation (ρ (w 3 l'))))

def IsNcardExistsPred6 : Prop := ∀ (Q : System) (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] (c : ℕ)
  (x : Fin Q.N → K), Q.CoreArithmeticNs134 → Q.IsWittSubspacePropPred52 x → Q.CombinatoricsGraphNs2 (algebraMap K L ∘ x) → (Q.forms (algebraMap K L ∘ x)).encard ≤ c →
    ∃ (R : Subalgebra ℚ K) (x' : Fin Q.N → R) (len : ℕ) (w : Fin 5 → Fin len → R), R.FG ∧ (∀ p, (x' p : K) = x p) ∧
      CoreArithmeticClosureNs Q x' w (Q.artinGaloisDef_40 c) ∧ insert 0 (Set.range fun l => (w 4 l : K)) = insert 0 (Set.range (Q.pow x))

def mvpolyPolyIdealDef {R X : Type} [CommRing R] {len : ℕ} (ρ : X → R →+* ℂ) (w : Fin len → R) (x : X) : ℝ :=
  Real.log (Hyperbolic.matrixNormSumDef fun l => ρ x (w l))

def IsPolynomialRingsLtPred78 : Prop := ∀ g S₀ Q co cell, 0 < g → ArtinGaloisNs138 g S₀ Q co cell → ∀ (R : Type) [CommRing R] [Algebra ℚ R]
  [Algebra.FiniteType ℚ R] (C : CoreArithmeticNs2430 R g) (len m n : ℕ) (w : Fin 5 → Fin len → R) (X : Type) [TopologicalSpace X]
  (U : MatrixLinearNs626 X n) (ρ : X → R →+* ℂ), C.IsForm S₀ → 0 < m → CoreArithmeticClosureNs Q (C.combinatorics_graph_eq_of_finrank_lem co) w m → U.IsMvpolyPolyAbsNeZeroPred2 →
  (∀ a, U.MatrixLinearNs1264 fun x => ρ x a) → IsCoreArithmeticExistsPred28 U (fun x => C.map (ρ x))
    ((m : ℝ)⁻¹ • (mvpolyPolyIdealDef ρ (w 0) - mvpolyPolyIdealDef ρ (w 1))) (mvpolyPolyIdealDef ρ (w 2) - mvpolyPolyIdealDef ρ (w 3))

def CoreArithmeticNs2430.mass_2 (C : CoreArithmeticNs2430 ℂ g) : ℝ := ∑ p ∈ matrixLinearDef_1230 g with 0 < p.2, ‖C.c p.1 p.2‖ ^ (2 * (small g / p.2.toNat))

def IsLogSumExistsPred : Prop := ∀ (g n : ℕ) (S₀ : Finset ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X n) (C : X → CoreArithmeticNs2430 ℂ g)
  (ψ : X → ℝ), 0 < g → U.IsMatrixLinearEqPred1430 → U.ConvexMeasureAlgebraNs ψ → (∀ j w, U.MatrixLinearNs1264 fun x => (C x).c j w) →
  (∀ x ∈ U.Ω, (C x).IsForm S₀ ∧ IsIntegrallyClosed (C x).ring) →
  (∀ σ, U.IsMvpolyPolyCoeffEqZeroPred2 σ → ∃ N e C', IsModel (C ∘ σ) N e C' ∧ IsLogNormAbsEventuallyPred σ ψ (-e / N)) →
    (∀ ε > (0 : ℝ), U.EffectiveForm ((small g * (1 + ∑ i ∈ S₀, i) : ℕ) • ψ - (fun x => Real.log (C x).mass_2) + ε • U.α)) ∧
    (n = 1 → U.Le ψ 0 → U.Le 0 ψ → ∃ D, ∀ x ∈ U.Ω, C x = D)

def IsPolynomialRingsExistsPred390 : Prop := ∀ (g r : ℕ) (ε B : ℝ), 0 < g →
  (∀ S₀, IsCardLePred18 g S₀ → ∃ Q co cell, ArtinGaloisNs138 g S₀ Q co cell ∧ Q.IsSchemesCurvesPropPred96 r ε B) →
    PointHeightAt g r ε (B + r * (2 ^ (4 * g + 4) ^ 2 + 2 * small g))

def IsPolynomialRingsLePred186 : Prop := ∀ s g : ℕ, 0 < g → g ≤ s → PointHeightAt g s (1 / (s + 1)) (ack 19 (s + 5))

end Arithmetic2.MilnorWood.Genus
