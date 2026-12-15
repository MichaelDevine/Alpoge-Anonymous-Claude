module
public import Proofs.WittSubspace.MatrixLinearNs768MvpolyPolyInf
public import Proofs.CoreArithmetic.AbcStatementTower

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm
open AbcStatement NumberField Height MvPolynomial Module Arithmetic2.V.EffectiveForm
open Fintype (card)

def contradiction_of_plaquette_and_expander_routing {σ ν : Type} (R : ν → MvPolynomial (Option σ) ℤ) (l : ν) : MvPolynomial (σ ⊕ ν) ℤ :=
  rename (fun o : Option σ => o.elim (.inr l) .inl) (R l)

def IsMvpolyPolyInfPlaceLePred2 (e : ℕ → ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (n β : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (R : ν → MvPolynomial (Option σ) ℤ),
    card σ ≤ n → card ν ≤ 2 ^ β → (∀ l, Bounded2 (2 ^ β) (R l)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), Tangent2 (contradiction_of_plaquette_and_expander_routing R) x v →
      Exceptional (e n β (finrank ℚ F)) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
        (∀ w, matrixDetDef_4 x v (a w) ≠ 0) → (∀ w, matrixDetDef_4 x v (b w) ≠ 0) →
        infPlaceFinPlaceDef_4 (matrixDetDef_4 x v) (fun I s => x (I s)) a b ≤
          (1 / 2 ^ β : ℝ) * ∑ i, logHeight₁ (x (.inl i)) + err n β (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def IsWittSubspaceEqPred44 (E : ℕ → ℕ → ℕ) : Prop :=
  IsMvpolyPolyInfPlaceLePred2 (fun n β d => E (n + d) β) fun n β d L => L + E (n + d) β

def wittSubspaceDef_220 (a β : ℕ) : ℕ := tower 4 (2 ^ (10 ^ 4 * (a + 1) ^ 3) * (β + 1))

def IsWittSubspaceEqPred314 : Prop := IsWittSubspaceEqPred44 wittSubspaceDef_220

def wittSubspaceDef_714 (g : ℕ) : ℕ := tower 5 (10 ^ 8 * (g + 1) ^ 3)

def IsWittSubspaceEqPred1382 : Prop := MatrixLinearNs768.IsMvpolyPolyInfPlaceLePred wittSubspaceDef_714 wittSubspaceDef_714 ∧ MatrixLinearNs768.IsFinPlaceLogHeightDiscrExistsPred2 wittSubspaceDef_714 wittSubspaceDef_714

end Arithmetic2.V.SharpForm
