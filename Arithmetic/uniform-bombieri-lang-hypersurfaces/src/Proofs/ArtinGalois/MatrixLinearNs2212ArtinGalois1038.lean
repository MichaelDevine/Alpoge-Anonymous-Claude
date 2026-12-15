import Proofs.CoreArithmetic.Grp
import Proofs.ArtinGalois.MatrixLinearNs2212PolynomialRingsNs8
import Proofs.PolynomialRings.KArtinGaloisNs2186
import Proofs.ArtinGalois.ArtinGaloisNs1668ArtinGaloisMem
set_option autoImplicit false
set_option linter.unusedVariables false
open MvPolynomial IntermediateField ArtinGaloisNs3042 PolynomialRingsNs ArtinGaloisNs2964 MatrixLinearNs360.EffectiveForm
open ArtinGaloisNs2408 (log_height_finrank_eq_lem)
open Fintype (card)
open scoped ENNReal Classical
noncomputable section
namespace MatrixLinearNs2212

def artinGaloisDef_1038 (K : Type) : PureShimuraBounds.CoreArithmeticNs1748 K := ⟨Unit, fun _ x y => x = y⟩
def IsValNePred4 (K : Type) [Field K] : PureShimuraBounds.CoreArithmeticNs1748 K := ⟨{O : ValuationSubring K // O ≠ ⊤}, fun O x y => O.1.valuation x ≤ O.1.valuation y⟩
def IsMatrixLinearEqPred1128 (P : ∀ (K σ κ : Type) [Field K] [Algebra ArtinGaloisStruct462 K] [Fintype σ] [Fintype κ], ℕ → Prop) : Prop :=
  ∀ (K σ κ : Type) [Field K] [Algebra ArtinGaloisStruct462 K] [Fintype σ] [Fintype κ] g, card σ + card κ ≤ g → P K σ κ g
def MatrixLinearStruct36 (P : ∀ (K σ κ : Type) [Field K] [Algebra ArtinGaloisStruct462 K] [Fintype σ] [Fintype κ], ℕ → Prop) : Prop :=
  IsMatrixLinearEqPred1128 fun K σ κ _ _ _ _ g => IsAlgClosed K → P K σ κ g
def LinearRecurrenceNs128 {σ K K' : Type} [Field K] [Algebra ArtinGaloisStruct462 K] [Field K'] [Algebra ArtinGaloisStruct462 K'] (g : ℕ) (O : ValuationSubring K) (z : σ → K)
    (O' : ValuationSubring K') (z' : σ → K') : Prop :=
  ∀ P Q, PolynomialRingsNs8 g P → PolynomialRingsNs8 g Q → (O.valuation (aeval z P) ≤ O.valuation (aeval z Q) ↔ O'.valuation (aeval z' P) ≤ O'.valuation (aeval z' Q))

def IsMvpolyPolyDerivIffPred2 : Prop := IsMatrixLinearEqPred1128 fun K σ κ _ _ _ _ g => (∀ P : MvPolynomial σ ArtinGaloisStruct462, PolynomialRingsNs8 g P → (∀ e, PolynomialRingsNs8 g (homogeneousComponent e P)) ∧
    (∀ i, PolynomialRingsNs8 (U 1 g) (pderiv i P)) ∧ (∀ f : σ → MvPolynomial κ ArtinGaloisStruct462, (∀ i, PolynomialRingsNs8 g (f i)) → PolynomialRingsNs8 (U 1 g) (bind₁ f P)) ∧
    (∀ f : σ → MvPolynomial σ ArtinGaloisStruct462, (∀ i, PolynomialRingsNs8 g (f i)) → ∀ b ≤ g, PolynomialRingsNs8 (U 1 g) ((bind₁ f)^[b] P)) ∧
    (∀ f : σ → κ, PolynomialRingsNs8 (U 1 g) (rename f P)) ∧ ∀ c : σ → ArtinGaloisStruct462, (∀ i, MatrixLinearNs1586 g (c i)) → MatrixLinearNs1586 (U 1 g) (aeval c P)) ∧
  (∀ f : κ → MvPolynomial σ ArtinGaloisStruct462, (∀ l, PolynomialRingsNs8 g (f l)) → PolynomialRingsNs8 (U 1 g) (∑ l, f l) ∧ PolynomialRingsNs8 (U 1 g) (∏ l, f l)) ∧
  (∀ H : MvPolynomial σ ℤ, Bounded2 g H → PolynomialRingsNs8 (g + 2) (map (algebraMap ℤ ArtinGaloisStruct462) H)) ∧ {P : MvPolynomial σ ArtinGaloisStruct462 | PolynomialRingsNs8 g P}.encard ≤ U 1 g ∧
  {I : Ideal (MvPolynomial σ ArtinGaloisStruct462) | ArtinGaloisNs164 g I}.encard ≤ U 1 g ∧ (∀ z : σ → K, (∃ P ≠ 0, PolynomialRingsNs8 g P ∧ aeval z P = 0) → Exceptional (U 1 g) z) ∧
  ∀ y : κ → K, AlgebraicIndependent ArtinGaloisStruct462 y → {a | MatrixLinearNs466 y g a}.encard ≤ U 1 g ∧ ∀ w : σ → K, (∀ l, MatrixLinearNs466 y g (w l)) →
    (∀ a, PolynomialRingsNs2 g w a → MatrixLinearNs466 y (U 1 g) a) ∧ ∀ δ : Derivation ArtinGaloisStruct462 K K, (∀ t, MatrixLinearNs466 y g (δ (y t))) → ∀ l, MatrixLinearNs466 y (U 1 g) (δ (w l))
def PolynomialRingsNs2020 : Prop := MatrixLinearStruct36 fun K σ _ _ _ _ _ g => PureShimuraBounds.K.MatrixLinearNs502 (artinGaloisDef_1038 K) ∧ PureShimuraBounds.K.MatrixLinearNs502 (IsValNePred4 K) ∧ (Uncountable K → PureShimuraBounds.K.IsNcardAbsExistsPred22 (artinGaloisDef_1038 K)) ∧
  (∀ c : K, PureShimuraBounds.PolynomialRingsNs410 g c → ∃ c', MatrixLinearNs1586 (g + 2) c' ∧ algebraMap ArtinGaloisStruct462 K c' = c) ∧ (∀ c, MatrixLinearNs1586 g c → PureShimuraBounds.PolynomialRingsNs410 (U 1 g) (algebraMap ArtinGaloisStruct462 K c)) ∧
  (∀ S : Set (σ → K), (CoreArithmeticNs2824 g S → PureShimuraBounds.IsArtinGaloisEqPred256 (artinGaloisDef_1038 K) (U 2 g) fun _ z => z ∈ S) ∧ (PureShimuraBounds.IsArtinGaloisEqPred256 (artinGaloisDef_1038 K) g (fun _ z => z ∈ S) → CoreArithmeticNs2824 (U 2 g) S))
def MatrixLinearNs502 : Prop := MatrixLinearStruct36 fun K σ κ _ _ _ _ g => (∀ (L : Type) [Field L] [Algebra ArtinGaloisStruct462 L] (z : σ → L) (z' : σ → K) (w : κ → L), CoreArithmeticNs3798 (U 9 g) z z' →
    ∃ w', CoreArithmeticNs3798 g (Sum.elim z w) (Sum.elim z' w')) ∧ (∀ z : σ → K, ∃ c : σ → ArtinGaloisStruct462, (∀ i, MatrixLinearNs1586 (U 9 g) (c i)) ∧ CoreArithmeticNs3798 g z c) ∧
  (∀ S : Set (σ → ArtinGaloisStruct462), CoreArithmeticNs2824 g S → S.Finite → S.ncard ≤ U 9 g ∧ ∀ c ∈ S, ∀ i, MatrixLinearNs1586 (U 9 g) (c i)) ∧
  ∀ (O O' : ValuationSubring K) (z z' : σ → K) (w : κ → K), O ≠ ⊤ → O' ≠ ⊤ → LinearRecurrenceNs128 (U 9 g) O z O' z' → ∃ w', LinearRecurrenceNs128 g O (Sum.elim z w) O' (Sum.elim z' w')
def IsFinrankExistsPred134 : Prop := ∀ (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : IsAlgClosed K) (_ : Algebra Ω K)
  (_ : IsScalarTower k Ω K), Uncountable K ∧ ∀ (σ : Type) [Finite σ], (∀ p : Ideal (MvPolynomial σ k), p.IsPrime → ∃ z : σ → K, polyIdealPrimeDef k z = p) ∧
    ∀ p : Ideal (MvPolynomial σ Ω), p.IsPrime → ∃ z : σ → K, polyIdealPrimeDef Ω z = p

def IsIdealSubmodulePrimeExistsPred : Prop := MatrixLinearStruct36 fun K σ κ _ _ _ _ g => (∀ (S : Set (κ ⊕ σ → K)) (a : κ → K), Uncountable K → CoreArithmeticNs2824 g S → let I := vanishingIdeal K {x | Sum.elim a x ∈ S}
    I.minimalPrimes.ncard ≤ U 9 g ∧ ∀ q ∈ insert I I.minimalPrimes, ArtinGaloisNs120 (U 9 g) q ∧
      (IsEmpty κ → q = Ideal.span {f ∈ q | ∃ P, PolynomialRingsNs8 (U 15 g) P ∧ map (algebraMap ArtinGaloisStruct462 K) P = f})) ∧
  ∀ V : Submodule ArtinGaloisStruct462 (σ → ArtinGaloisStruct462), CoreArithmeticNs2824 g (V : Set (σ → ArtinGaloisStruct462)) → V = Submodule.span ArtinGaloisStruct462 {c ∈ V | ∀ i, MatrixLinearNs1586 (U 15 g) (c i)}
def IsMatrixLinearEqPred1446 : Prop := IsMatrixLinearEqPred1128 fun K σ _ _ _ _ _ g => ∀ (S : Set (σ → K)) z, CoreArithmeticNs2824 g S → z ∈ S →
  ∃ p : Ideal (MvPolynomial σ ArtinGaloisStruct462), p.IsPrime ∧ ArtinGaloisNs164 (U 20 g) p ∧ p ≤ polyIdealPrimeDef ArtinGaloisStruct462 z ∧ ∀ z', CoreArithmeticNs4008 g p z' → z' ∈ S
def IsMvpolyPolyIdealExistsPred58 : Prop := IsMatrixLinearEqPred1128 fun K σ κ _ _ _ _ g => (∀ (a : σ → K) (b : κ → K), CoreArithmeticNs930 g a → (∀ l, PolynomialRingsNs2 g a (b l)) → CoreArithmeticNs930 (U 35 g) b) ∧
  (∀ I : Ideal (MvPolynomial σ ArtinGaloisStruct462), ArtinGaloisNs164 g I → ∀ p ∈ I.minimalPrimes, ArtinGaloisNs164 (U 25 g) p) ∧
  (∀ p : Ideal (MvPolynomial σ ArtinGaloisStruct462), p.IsPrime → (∃ P ∉ p, PolynomialRingsNs8 (U 2 g) P ∧ ∀ Q ∉ p, PolynomialRingsNs8 g Q → Q ∣ P) ∧
    ∃ P ∉ p, PolynomialRingsNs8 (U 2 g) P ∧ (∃ e, P.IsHomogeneous e) ∧ ∀ Q ∉ p, PolynomialRingsNs8 g Q → (∃ e, Q.IsHomogeneous e) → Q ∣ P) ∧
  (∀ (a : σ → K) (f : κ → σ), ArtinGaloisNs120 g (polyIdealPrimeDef ArtinGaloisStruct462 a) → ArtinGaloisNs120 (U 20 g) (polyIdealPrimeDef ArtinGaloisStruct462 (a ∘ f))) ∧
  ∀ (a : σ → K) (t : K), CoreArithmeticNs930 g a → Transcendental (adjoin ArtinGaloisStruct462 (Set.range a)) t → CoreArithmeticNs930 (g + 1) fun o : Option σ => o.elim t a
def IsArtinGaloisMemPred30 : Prop := IsMatrixLinearEqPred1128 fun K σ κ _ _ _ _ g => ∀ (a : σ → K) (y : κ → K), AlgebraicIndependent ArtinGaloisStruct462 y → ((∀ l, MatrixLinearNs466 y g (a l)) → CoreArithmeticNs930 (U 60 g) a) ∧
  ((∀ l, PolynomialRingsNs64 y g (a l)) → ArtinGaloisNs120 (U 40 g) (polyIdealPrimeDef ArtinGaloisStruct462 a)) ∧ (CoreArithmeticNs930 g a → Set.range y ⊆ Set.range a → ∀ l, a l ∈ tac_step_34 (Set.range y) → MatrixLinearNs466 y (U 40 g) (a l))
def SumStruct4 : Prop := IsMatrixLinearEqPred1128 fun K σ _ _ _ _ _ g => ∀ a : σ → K, (CoreArithmeticNs930 g a → ∀ c : σ → ArtinGaloisStruct462, ∑ i, c i • a i = 0 →
    c ∈ Submodule.span ArtinGaloisStruct462 {c' : σ → ArtinGaloisStruct462 | ∑ i, c' i • a i = 0 ∧ ∀ i, MatrixLinearNs1586 (U 30 g) (c' i)}) ∧
  ∀ P : MvPolynomial σ ArtinGaloisStruct462, P.totalDegree ≤ g → CoreArithmeticNs930 g (fun o : Option σ => o.elim (aeval a P) a) →
    ∃ P', PolynomialRingsNs8 (U 70 g) P' ∧ P'.support ⊆ P.support ∧ aeval a P' = aeval a P
def IsInfPlaceExistsPred6 : Prop := IsMatrixLinearEqPred1128 fun K σ κ _ _ _ _ g => ∀ (a : σ → K) (b : κ → K), CoreArithmeticNs930 g (Sum.elim a b) →
  (∀ O : ValuationSubring K, Over ArtinGaloisStruct462 O → valDef_34 O a ≤ valDef_34 O b) → ∃ N : ℕ, 0 < N ∧ N ≤ U 90 g ∧ ∀ (α : σ → ArtinGaloisStruct462) (β : κ → ArtinGaloisStruct462),
    polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim a b) ≤ polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim α β) → (∀ v : NumberField.InfinitePlace ArtinGaloisStruct462, ⨆ i, v (α i) ≤ N * ⨆ i, v (β i)) ∧
      (∀ q : WittSubspaceNs26, q.v N * valDef_34 q.1 α ≤ valDef_34 q.1 β) ∧ (α ≠ 0 → affineHeight α ≤ affineHeight β + U 91 g)
def IsAbelianHeightsEqPred394 : Prop := (∀ g (a : ArtinGaloisStruct462), (minpoly ℚ a).natDegree ≤ g → log_height_finrank_eq_lem a ≤ g → MatrixLinearNs1586 (U 1 g) a) ∧
  ArtinGaloisNs2964.ArtinGaloisNs2186 fun Ω _ _ _ _ G M => ∀ g, U 1 g ≤ G → (∀ t, M.val (M.y t) ∈ ArtinGaloisNs220 g) → ∃ E : WittSubspaceNs70, Module.finrank ℚ E.F ≤ U 2 g ∧ ∀ a, MatrixLinearNs466 M.y g a →
    M.val a ∈ E.F ∧ M.ht a ≤ U 1 g * (∑ t, M.ht (M.y t) + 1)
end MatrixLinearNs2212
