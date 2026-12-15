module
public import Proofs.WittSubspace.EffectiveFormTangent2
public import Proofs.WittSubspace.MatrixLinearNs768MvpolyPolyInf

@[expose] public section

noncomputable section
namespace Corollaries.CoreArithmeticNs1128
open NumberField Height MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768

section Defs
variable {Z σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]

def IsMatrixLinearEqZeroPred40 (ρ : ν → MvPolynomial (Z ⊕ σ ⊕ ν) ℤ) (z : Z → F) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) : Prop :=
  (∀ i, aeval (Sum.elim z x) (ρ i) = 0) ∧
    (Matrix.of fun i j => aeval (Sum.elim z x) (pderiv (.inr (.inr j)) (ρ i))).det ≠ 0 ∧
    (∀ s t, v s (.inl t) = if s = t then 1 else 0) ∧
    ∀ s i, ∑ l, v s l * aeval (Sum.elim z x) (pderiv (.inr l) (ρ i)) = 0

def ConvexMeasureNs58 (N : ℕ) (T : Set ((σ ⊕ ν → F) × (σ → σ ⊕ ν → F))) : Prop :=
  ∀ H : MvPolynomial σ F, H ≠ 0 → H.totalDegree ≤ N → ∃ p ∈ T, eval (p.1 ∘ .inl) H ≠ 0

open Classical in
def IsPrimeSpectrumPropPred6 [NumberField F] (z : Z → F) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (E : ℝ) : Prop :=
  ∀ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
    (∀ w, matrixDetDef_4 x v (a w) ≠ 0) → (∀ w, matrixDetDef_4 x v (b w) ≠ 0) →
      ∑ w : InfinitePlace F, w.mult * Real.log (w (matrixDetDef_4 x v (a w))) +
        ∑ᶠ w : FinitePlace F, (Real.log (w (matrixDetDef_4 x v (b w))) -
          if (∀ j, z j ≠ 0 → w (z j) = 1) ∧ ∃ s, w (x (b w s)) ≠ 1 then WittSubspaceNs1084.logNorm w else 0) ≤ E
end Defs

def IsMvpolyPolyCardNeZeroPred2 (N : ℕ → ℕ) (Q : ℕ → ℕ → Prop) (err : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (Z σ ν : Type) [Fintype Z] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (Z ⊕ σ ⊕ ν) ℤ), Fintype.card (Z ⊕ σ ⊕ ν) ≤ g → (∀ i, Bounded2 g (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F], Q g (finrank ℚ F) →
      ∀ (z : Z → F) (T : Set ((σ ⊕ ν → F) × (σ → σ ⊕ ν → F))), (∀ p ∈ T, IsMatrixLinearEqZeroPred40 ρ z p.1 p.2) → ConvexMeasureNs58 (N g) T →
        ∃ p ∈ T, IsPrimeSpectrumPropPred6 z p.1 p.2 ((1 / (g + 1) : ℝ) * (∑ j, logHeight₁ (z j) + ∑ l, logHeight₁ (p.1 l)) +
          err g (finrank ℚ F) (Real.log |(discr F : ℝ)|))

def IsWittSubspaceEqPred96 (G : ℕ → ℕ) : Prop := IsMvpolyPolyCardNeZeroPred2 G (fun _ _ => True) fun g d L => G (g + d) * (1 + L)

def IsWittSubspaceLePred134 (G : ℕ → ℕ) : Prop := IsMvpolyPolyCardNeZeroPred2 G (fun g d => d ≤ g) fun g _ L => L / (g + 1) + G g

def PolynomialRingsNs2096 : Prop := ∀ (g : ℕ) (Z F : Type) [Fintype Z] [DecidableEq Z] [Field F] [CharZero F] (U : Finset Z)
  (H : Z → MvPolynomial Z ℤ) (z : Z → F), (∀ j, Bounded2 g (H j)) → IsMvpolyPolyPropPred238 U H z → Exceptional g (fun j : U => z j) →
    ∃ j ∈ U, ∃ H' : Z → MvPolynomial Z ℤ, (∀ i, Bounded2 (2 ^ g * g) (H' i)) ∧ IsMvpolyPolyPropPred238 (U.erase j) H' z

def IsCardExistsPred2 : Prop := ∀ (e r : ℕ) (U σ ν F : Type) [Fintype U] [Fintype σ] [Field F] (z : U → F)
  (T : Set ((σ ⊕ ν → F) × (σ → σ ⊕ ν → F))), ¬ Exceptional e z →
    ConvexMeasureNs58 (e * (2 ^ (e + 1) + 1) ^ (e + 1) ^ (Fintype.card U + r * Fintype.card σ)) T →
      ∃ p : Fin r → (σ ⊕ ν → F) × (σ → σ ⊕ ν → F), (∀ i, p i ∈ T) ∧
        ¬ Exceptional e (Sum.elim z fun q : Fin r × σ => (p q.1).1 (.inl q.2))

def IsMvpolyPolyExistsPred110 : Prop := ∀ (g r : ℕ) (Z σ ν F : Type) [Fintype Z] [DecidableEq Z] [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] [Field F] (ρ : ν → MvPolynomial (Z ⊕ σ ⊕ ν) ℤ) (U : Finset Z) (H : Z → MvPolynomial Z ℤ)
  (z : Z → F) (x : Fin r → σ ⊕ ν → F) (v : Fin r → σ → σ ⊕ ν → F), (∀ i, Bounded2 g (ρ i)) → (∀ j, Bounded2 g (H j)) →
    IsMvpolyPolyPropPred238 U H z → (∀ i, IsMatrixLinearEqZeroPred40 ρ z (x i) (v i)) →
      ∃ (R : {j // j ∉ U} ⊕ Fin r × ν → MvPolynomial ((U ⊕ Fin r × σ) ⊕ {j // j ∉ U} ⊕ Fin r × ν) ℤ)
        (V : U ⊕ Fin r × σ → (U ⊕ Fin r × σ) ⊕ {j // j ∉ U} ⊕ Fin r × ν → F), (∀ i, Bounded2 g (R i)) ∧
        let X : (U ⊕ Fin r × σ) ⊕ {j // j ∉ U} ⊕ Fin r × ν → F :=
          Sum.elim (Sum.elim (fun j => z j) fun q => x q.1 (.inl q.2)) (Sum.elim (fun j => z j) fun q => x q.1 (.inr q.2))
        Tangent2 R X V ∧ ∀ I : Fin r → σ → σ ⊕ ν, matrixDetDef_4 X V (Sum.elim (fun j => .inl (.inl j)) fun q =>
          (I q.1 q.2).elim (fun s => .inl (.inr (q.1, s))) fun n => .inr (.inr (q.1, n))) =
            (∏ j : U, (z j)⁻¹) * ∏ i, matrixDetDef_4 (x i) (v i) (I i)

def WittSubspaceBoundsNs2 : Prop := IsPolynomialRingsLePred138 → PolynomialRingsNs2096 → IsCardExistsPred2 → IsMvpolyPolyExistsPred110 → ∀ G G' : ℕ → ℕ, CoreArithmeticNs78 1 G G' →
  ((IsMvpolyPolyInfPlaceNeZeroPred4 G fun g d => G (g + d)) → IsWittSubspaceEqPred96 G') ∧ (IsMvpolyPolyInfPlaceLePred G G → IsWittSubspaceLePred134 G')

end Corollaries.CoreArithmeticNs1128
