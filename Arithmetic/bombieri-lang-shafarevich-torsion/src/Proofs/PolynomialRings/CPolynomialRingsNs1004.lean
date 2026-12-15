import Proofs.CoreArithmetic.PolynomialRingsNs1172MatrixLinear486
import Proofs.AbelianHeights.ArtinGaloisNs2890LogHeightFinrank
import Proofs.WittSubspace.ArtinGaloisNs3042WittSubspaceNs70
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs1172.C
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.PolynomialRingsNs86
open PolynomialRingsNs (ArtinGaloisStruct462)
open ArtinGaloisNs3042 (affineHeight)
open Fintype (card)
noncomputable section

abbrev PolynomialRingsNs1004 (γ : Type) : Type 1 := ∀ (Ω : Type) [Field Ω], (γ → Ω) → Prop
abbrev ArtinGaloisNs1316 (γ τ : Type) : Type 1 := ∀ (Ω : Type) [Field Ω], (γ → Ω) → MvPolynomial τ Ω
def IsArtinGaloisEqPred256 {γ : Type} (g : ℕ) (P : PolynomialRingsNs1004 γ) : Prop := ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ)
  (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), card ι ≤ g ∧ (∀ i, Bounded2 g (Y i)) ∧ ∀ (Ω : Type) [Field Ω] (c : γ → Ω), P Ω c ↔ IsMvpolyPolyExistsPred234 Y c
def CoreArithmeticNs226 {γ τ : Type} (g : ℕ) (p : ArtinGaloisNs1316 γ τ) : Prop := ∃ R : MvPolynomial (τ ⊕ γ) ℤ, Bounded2 g R ∧
  ∀ (Ω : Type) [Field Ω] (c : γ → Ω), p Ω c = aeval (Sum.elim X fun j => C (c j)) R
def matrixLinearDef_1116 {Ω : Type} [Field Ω] {N e : ℕ} (c : (Fin (N + 1) → Fin (e + 1)) → Ω) : MvPolynomial (Fin (N + 1)) Ω :=
  ∑ μ, c μ • ArtinGaloisNs2890.mvpolyPolySumDef_62 Ω N e μ

structure PolynomialRingsStruct220 : Prop where
  mono : ∀ {γ τ g g'} {p : ArtinGaloisNs1316 γ τ}, g ≤ g' → CoreArithmeticNs226 g p → CoreArithmeticNs226 g' p
  var : ∀ {γ τ} (t : τ), CoreArithmeticNs226 (γ := γ) 1 fun _ _ _ => X t
  par : ∀ {γ τ} (j : γ), CoreArithmeticNs226 (τ := τ) 1 fun _ _ c => C (c j)
  one : ∀ {γ τ}, CoreArithmeticNs226 (γ := γ) (τ := τ) 0 fun _ _ _ => 1
  sub : ∀ {γ τ g} {p q : ArtinGaloisNs1316 γ τ}, CoreArithmeticNs226 g p → CoreArithmeticNs226 g q → CoreArithmeticNs226 (g + 1) fun Ω _ c => p Ω c - q Ω c
  mul : ∀ {γ τ g g'} {p q : ArtinGaloisNs1316 γ τ}, CoreArithmeticNs226 g p → CoreArithmeticNs226 g' q → CoreArithmeticNs226 (g + g') fun Ω _ c => p Ω c * q Ω c
  pow : ∀ {γ τ g} {p : ArtinGaloisNs1316 γ τ} (k : ℕ), CoreArithmeticNs226 g p → CoreArithmeticNs226 (k * g) fun Ω _ c => p Ω c ^ k
  sum : ∀ {γ τ ι : Type} [Fintype ι] {g} {p : ι → ArtinGaloisNs1316 γ τ}, (∀ i, CoreArithmeticNs226 g (p i)) → CoreArithmeticNs226 (g + card ι) fun Ω _ c => ∑ i, p i Ω c
  det : ∀ {γ τ ι : Type} [Fintype ι] [DecidableEq ι] {g} {p : ι → ι → ArtinGaloisNs1316 γ τ}, (∀ i j, CoreArithmeticNs226 g (p i j)) →
    CoreArithmeticNs226 (card ι * (g + card ι)) fun Ω _ c => (Matrix.of fun i j => p i j Ω c).det
  bind : ∀ {γ τ τ' g g'} {p : ArtinGaloisNs1316 γ τ} {q : τ → ArtinGaloisNs1316 γ τ'}, CoreArithmeticNs226 g p → (∀ t, CoreArithmeticNs226 g' (q t)) →
    CoreArithmeticNs226 (g * (g' + 2)) fun Ω _ c => bind₁ (fun t => q t Ω c) (p Ω c)
  matrixLinearDef_1116 : ∀ {γ N e} (j : (Fin (N + 1) → Fin (e + 1)) → γ), CoreArithmeticNs226 ((e + 2) ^ (N + 2)) fun _ _ c => matrixLinearDef_1116 (c ∘ j)
structure PolynomialRingsNs1028 : Prop where
  mono : ∀ {γ g g'} {P : PolynomialRingsNs1004 γ}, g ≤ g' → IsArtinGaloisEqPred256 g P → IsArtinGaloisEqPred256 g' P
  iff : ∀ {γ g} {P Q : PolynomialRingsNs1004 γ}, (∀ (Ω : Type) [Field Ω] c, P Ω c ↔ Q Ω c) → IsArtinGaloisEqPred256 g P → IsArtinGaloisEqPred256 g Q
  zero : ∀ {γ τ g} {p : ArtinGaloisNs1316 γ τ}, CoreArithmeticNs226 g p → IsArtinGaloisEqPred256 g fun Ω _ c => p Ω c = 0
  ne : ∀ {γ τ : Type} [Fintype τ] {g} {p : ArtinGaloisNs1316 γ τ}, CoreArithmeticNs226 g p → IsArtinGaloisEqPred256 (g + card τ + 2) fun Ω _ c => ∃ x, eval x (p Ω c) ≠ 0
  and : ∀ {γ g g'} {P Q : PolynomialRingsNs1004 γ}, IsArtinGaloisEqPred256 g P → IsArtinGaloisEqPred256 g' Q → IsArtinGaloisEqPred256 (g + g') fun Ω _ c => P Ω c ∧ Q Ω c
  all : ∀ {γ ι : Type} [Fintype ι] {g} {P : ι → PolynomialRingsNs1004 γ}, (∀ i, IsArtinGaloisEqPred256 g (P i)) → IsArtinGaloisEqPred256 (card ι * g) fun Ω _ c => ∀ i, P i Ω c
  ex : ∀ {γ ι : Type} [Fintype ι] {g} {P : PolynomialRingsNs1004 (γ ⊕ ι)}, IsArtinGaloisEqPred256 g P → IsArtinGaloisEqPred256 (g + card ι) fun Ω _ c => ∃ y, P Ω (Sum.elim c y)
  core_arithmetic_eq_lem_22754 : ∀ {γ γ' g} {P : PolynomialRingsNs1004 γ} (j : γ → γ'), IsArtinGaloisEqPred256 g P → IsArtinGaloisEqPred256 g fun Ω _ c => P Ω (c ∘ j)
def CardStruct2 : Prop := ∀ (γ : Type) [Fintype γ] (g : ℕ) (P : PolynomialRingsNs1004 (Option γ)) (c : γ → ArtinGaloisStruct462) (H : ℝ), card γ ≤ g → IsArtinGaloisEqPred256 g P → 1 ≤ H →
  (∀ j, affineHeight ![1, c j] ≤ H) → (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra ArtinGaloisStruct462 Ω] (a : Ω),
    P Ω (fun o => o.elim a fun j => algebraMap ArtinGaloisStruct462 Ω (c j)) → IsAlgebraic ArtinGaloisStruct462 a) →
  ∃ s : Finset ArtinGaloisStruct462, s.card ≤ T 6 g ∧ (∀ a ∈ s, affineHeight ![1, a] ≤ (T 6 g : ℕ) * H) ∧ ∀ a, P ArtinGaloisStruct462 (fun o => o.elim a c) → a ∈ s
def IsFinrankPrimeValExistsPred : Prop := ∀ (γ ι : Type) [Fintype γ] [Fintype ι] (g : ℕ) (P : PolynomialRingsNs1004 (γ ⊕ ι)) (E : PolynomialRingsNs1004 (ι ⊕ ι)) (c : γ → ArtinGaloisStruct462) (H : ℝ),
  card γ + card ι ≤ g → IsArtinGaloisEqPred256 g P → IsArtinGaloisEqPred256 g E → 1 ≤ H → (∀ j, affineHeight ![1, c j] ≤ H) →
  (∀ (Ω : Type) [Field Ω], Equivalence fun x y => E Ω (Sum.elim x y)) →
  (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra ArtinGaloisStruct462 Ω] (x : ι → Ω), P Ω (Sum.elim (algebraMap ArtinGaloisStruct462 Ω ∘ c) x) →
    ∃ y : ι → ArtinGaloisStruct462, E Ω (Sum.elim x (algebraMap ArtinGaloisStruct462 Ω ∘ y))) →
  ∀ x, P ArtinGaloisStruct462 (Sum.elim c x) → ∃ y, E ArtinGaloisStruct462 (Sum.elim x y) ∧ ∀ i, affineHeight ![1, y i] ≤ (T 20 g : ℕ) * H
def FinrankStruct40 : Prop := ∀ (γ ι K : Type) [Fintype γ] [Fintype ι] [Field K] [NumberField K] (g : ℕ) (P : PolynomialRingsNs1004 (γ ⊕ ι)) (c : γ → K)
  (σ : K →+* ArtinGaloisStruct462) (x : ι → ArtinGaloisStruct462), card ι ≤ g → IsArtinGaloisEqPred256 g P → P ArtinGaloisStruct462 (Sum.elim (σ ∘ c) x) → ∃ (E : Type) (_ : Field E)
    (_ : NumberField E) (_ : Algebra K E) (y : ι → E), Module.finrank K E ≤ T 8 g ∧ P E (Sum.elim (algebraMap K E ∘ c) y)

end
end PolynomialRingsNs1172.C
