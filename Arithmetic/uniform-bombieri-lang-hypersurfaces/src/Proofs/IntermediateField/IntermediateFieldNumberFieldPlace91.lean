import Proofs.General.AuxModule88
import Proofs.IntermediateField.IntermediateFieldMvpolyIdeal29
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly15
import Proofs.IntermediateField.IntermediateFieldValuationMvpolyMem
set_option autoImplicit false
set_option linter.unusedVariables false
open MvPolynomial IntermediateField aux_sym_10583 AuxNs AuxNs6474 aux_sym_1217.aux_sym_7037
open AuxNs5292 (aux_decl_69)
open Fintype (card)
open scoped ENNReal Classical
noncomputable section
namespace AuxNs5378

def auxDef_8884 (K : Type) : aux_sym_4729.aux_sym_4578 K := ⟨Unit, fun _ x y => x = y⟩
def auxDef_8367 (K : Type) [Field K] : aux_sym_4729.aux_sym_4578 K := ⟨{O : ValuationSubring K // O ≠ ⊤}, fun O x y => O.1.valuation x ≤ O.1.valuation y⟩
def auxDef_8161 (P : ∀ (K σ κ : Type) [Field K] [Algebra aux_sym_7787 K] [Fintype σ] [Fintype κ], ℕ → Prop) : Prop :=
  ∀ (K σ κ : Type) [Field K] [Algebra aux_sym_7787 K] [Fintype σ] [Fintype κ] g, card σ + card κ ≤ g → P K σ κ g
def auxDef_959 (P : ∀ (K σ κ : Type) [Field K] [Algebra aux_sym_7787 K] [Fintype σ] [Fintype κ], ℕ → Prop) : Prop :=
  auxDef_8161 fun K σ κ _ _ _ _ g => IsAlgClosed K → P K σ κ g
def aux_sym_8288 {σ K K' : Type} [Field K] [Algebra aux_sym_7787 K] [Field K'] [Algebra aux_sym_7787 K'] (g : ℕ) (O : ValuationSubring K) (z : σ → K)
    (O' : ValuationSubring K') (z' : σ → K') : Prop :=
  ∀ P Q, AuxNs30 g P → AuxNs30 g Q → (O.valuation (aeval z P) ≤ O.valuation (aeval z Q) ↔ O'.valuation (aeval z' P) ≤ O'.valuation (aeval z' Q))

def auxDef_4762 : Prop := auxDef_8161 fun K σ κ _ _ _ _ g => (∀ P : MvPolynomial σ aux_sym_7787, AuxNs30 g P → (∀ e, AuxNs30 g (homogeneousComponent e P)) ∧
    (∀ i, AuxNs30 (U 1 g) (pderiv i P)) ∧ (∀ f : σ → MvPolynomial κ aux_sym_7787, (∀ i, AuxNs30 g (f i)) → AuxNs30 (U 1 g) (bind₁ f P)) ∧
    (∀ f : σ → MvPolynomial σ aux_sym_7787, (∀ i, AuxNs30 g (f i)) → ∀ b ≤ g, AuxNs30 (U 1 g) ((bind₁ f)^[b] P)) ∧
    (∀ f : σ → κ, AuxNs30 (U 1 g) (rename f P)) ∧ ∀ c : σ → aux_sym_7787, (∀ i, AuxStruct196 g (c i)) → AuxStruct196 (U 1 g) (aeval c P)) ∧
  (∀ f : κ → MvPolynomial σ aux_sym_7787, (∀ l, AuxNs30 g (f l)) → AuxNs30 (U 1 g) (∑ l, f l) ∧ AuxNs30 (U 1 g) (∏ l, f l)) ∧
  (∀ H : MvPolynomial σ ℤ, aux_sym_388 g H → AuxNs30 (g + 2) (map (algebraMap ℤ aux_sym_7787) H)) ∧ {P : MvPolynomial σ aux_sym_7787 | AuxNs30 g P}.encard ≤ U 1 g ∧
  {I : Ideal (MvPolynomial σ aux_sym_7787) | AuxNs620 g I}.encard ≤ U 1 g ∧ (∀ z : σ → K, (∃ P ≠ 0, AuxNs30 g P ∧ aeval z P = 0) → aux_sym_6190 (U 1 g) z) ∧
  ∀ y : κ → K, AlgebraicIndependent aux_sym_7787 y → {a | aux_sym_1601 y g a}.encard ≤ U 1 g ∧ ∀ w : σ → K, (∀ l, aux_sym_1601 y g (w l)) →
    (∀ a, AuxNs7 g w a → aux_sym_1601 y (U 1 g) a) ∧ ∀ δ : Derivation aux_sym_7787 K K, (∀ t, aux_sym_1601 y g (δ (y t))) → ∀ l, aux_sym_1601 y (U 1 g) (δ (w l))
def aux_sym_9636 : Prop := auxDef_959 fun K σ _ _ _ _ _ g => aux_sym_4729.K.aux_sym_1728 (auxDef_8884 K) ∧ aux_sym_4729.K.aux_sym_1728 (auxDef_8367 K) ∧ (Uncountable K → aux_sym_4729.K.auxDef_6781 (auxDef_8884 K)) ∧
  (∀ c : K, aux_sym_4729.aux_sym_1701 g c → ∃ c', AuxStruct196 (g + 2) c' ∧ algebraMap aux_sym_7787 K c' = c) ∧ (∀ c, AuxStruct196 g c → aux_sym_4729.aux_sym_1701 (U 1 g) (algebraMap aux_sym_7787 K c)) ∧
  (∀ S : Set (σ → K), (aux_sym_7622 g S → aux_sym_4729.auxDef_1846 (auxDef_8884 K) (U 2 g) fun _ z => z ∈ S) ∧ (aux_sym_4729.auxDef_1846 (auxDef_8884 K) g (fun _ z => z ∈ S) → aux_sym_7622 (U 2 g) S))
def aux_sym_1728 : Prop := auxDef_959 fun K σ κ _ _ _ _ g => (∀ (L : Type) [Field L] [Algebra aux_sym_7787 L] (z : σ → L) (z' : σ → K) (w : κ → L), aux_sym_10453 (U 9 g) z z' →
    ∃ w', aux_sym_10453 g (Sum.elim z w) (Sum.elim z' w')) ∧ (∀ z : σ → K, ∃ c : σ → aux_sym_7787, (∀ i, AuxStruct196 (U 9 g) (c i)) ∧ aux_sym_10453 g z c) ∧
  (∀ S : Set (σ → aux_sym_7787), aux_sym_7622 g S → S.Finite → S.ncard ≤ U 9 g ∧ ∀ c ∈ S, ∀ i, AuxStruct196 (U 9 g) (c i)) ∧
  ∀ (O O' : ValuationSubring K) (z z' : σ → K) (w : κ → K), O ≠ ⊤ → O' ≠ ⊤ → aux_sym_8288 (U 9 g) O z O' z' → ∃ w', aux_sym_8288 g O (Sum.elim z w) O' (Sum.elim z' w')
def auxDef_10264 : Prop := ∀ (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : IsAlgClosed K) (_ : Algebra Ω K)
  (_ : IsScalarTower k Ω K), Uncountable K ∧ ∀ (σ : Type) [Finite σ], (∀ p : Ideal (MvPolynomial σ k), p.IsPrime → ∃ z : σ → K, aux_sym_407 k z = p) ∧
    ∀ p : Ideal (MvPolynomial σ Ω), p.IsPrime → ∃ z : σ → K, aux_sym_407 Ω z = p

def submoduleIdealAlgHomDef_2 : Prop := auxDef_959 fun K σ κ _ _ _ _ g => (∀ (S : Set (κ ⊕ σ → K)) (a : κ → K), Uncountable K → aux_sym_7622 g S → let I := vanishingIdeal K {x | Sum.elim a x ∈ S}
    I.minimalPrimes.ncard ≤ U 9 g ∧ ∀ q ∈ insert I I.minimalPrimes, AuxNs547 (U 9 g) q ∧
      (IsEmpty κ → q = Ideal.span {f ∈ q | ∃ P, AuxNs30 (U 15 g) P ∧ map (algebraMap aux_sym_7787 K) P = f})) ∧
  ∀ V : Submodule aux_sym_7787 (σ → aux_sym_7787), aux_sym_7622 g (V : Set (σ → aux_sym_7787)) → V = Submodule.span aux_sym_7787 {c ∈ V | ∀ i, AuxStruct196 (U 15 g) (c i)}
def auxDef_10406 : Prop := auxDef_8161 fun K σ _ _ _ _ _ g => ∀ (S : Set (σ → K)) z, aux_sym_7622 g S → z ∈ S →
  ∃ p : Ideal (MvPolynomial σ aux_sym_7787), p.IsPrime ∧ AuxNs620 (U 20 g) p ∧ p ≤ aux_sym_407 aux_sym_7787 z ∧ ∀ z', aux_sym_11009 g p z' → z' ∈ S
def mvpolyIdealOptionDef : Prop := auxDef_8161 fun K σ κ _ _ _ _ g => (∀ (a : σ → K) (b : κ → K), AuxNs1704 g a → (∀ l, AuxNs7 g a (b l)) → AuxNs1704 (U 35 g) b) ∧
  (∀ I : Ideal (MvPolynomial σ aux_sym_7787), AuxNs620 g I → ∀ p ∈ I.minimalPrimes, AuxNs620 (U 25 g) p) ∧
  (∀ p : Ideal (MvPolynomial σ aux_sym_7787), p.IsPrime → (∃ P ∉ p, AuxNs30 (U 2 g) P ∧ ∀ Q ∉ p, AuxNs30 g Q → Q ∣ P) ∧
    ∃ P ∉ p, AuxNs30 (U 2 g) P ∧ (∃ e, P.IsHomogeneous e) ∧ ∀ Q ∉ p, AuxNs30 g Q → (∃ e, Q.IsHomogeneous e) → Q ∣ P) ∧
  (∀ (a : σ → K) (f : κ → σ), AuxNs547 g (aux_sym_407 aux_sym_7787 a) → AuxNs547 (U 20 g) (aux_sym_407 aux_sym_7787 (a ∘ f))) ∧
  ∀ (a : σ → K) (t : K), AuxNs1704 g a → Transcendental (adjoin aux_sym_7787 (Set.range a)) t → AuxNs1704 (g + 1) fun o : Option σ => o.elim t a
def auxDef_7507 : Prop := auxDef_8161 fun K σ κ _ _ _ _ g => ∀ (a : σ → K) (y : κ → K), AlgebraicIndependent aux_sym_7787 y → ((∀ l, aux_sym_1601 y g (a l)) → AuxNs1704 (U 60 g) a) ∧
  ((∀ l, aux_sym_235 y g (a l)) → AuxNs547 (U 40 g) (aux_sym_407 aux_sym_7787 a)) ∧ (AuxNs1704 g a → Set.range y ⊆ Set.range a → ∀ l, a l ∈ aux_sym_9845 (Set.range y) → aux_sym_1601 y (U 40 g) (a l))
def aux_sym_556 : Prop := auxDef_8161 fun K σ _ _ _ _ _ g => ∀ a : σ → K, (AuxNs1704 g a → ∀ c : σ → aux_sym_7787, ∑ i, c i • a i = 0 →
    c ∈ Submodule.span aux_sym_7787 {c' : σ → aux_sym_7787 | ∑ i, c' i • a i = 0 ∧ ∀ i, AuxStruct196 (U 30 g) (c' i)}) ∧
  ∀ P : MvPolynomial σ aux_sym_7787, P.totalDegree ≤ g → AuxNs1704 g (fun o : Option σ => o.elim (aeval a P) a) →
    ∃ P', AuxNs30 (U 70 g) P' ∧ P'.support ⊆ P.support ∧ aeval a P' = aeval a P
def auxDef_8225 : Prop := auxDef_8161 fun K σ κ _ _ _ _ g => ∀ (a : σ → K) (b : κ → K), AuxNs1704 g (Sum.elim a b) →
  (∀ O : ValuationSubring K, Over aux_sym_7787 O → aux_sym_9734 O a ≤ aux_sym_9734 O b) → ∃ N : ℕ, 0 < N ∧ N ≤ U 90 g ∧ ∀ (α : σ → aux_sym_7787) (β : κ → aux_sym_7787),
    aux_sym_407 aux_sym_7787 (Sum.elim a b) ≤ aux_sym_407 aux_sym_7787 (Sum.elim α β) → (∀ v : NumberField.InfinitePlace aux_sym_7787, ⨆ i, v (α i) ≤ N * ⨆ i, v (β i)) ∧
      (∀ q : aux_sym_122, q.v N * aux_sym_9734 q.1 α ≤ aux_sym_9734 q.1 β) ∧ (α ≠ 0 → aux_decl_372 α ≤ aux_decl_372 β + U 91 g)
def auxDef_4796 : Prop := (∀ g (a : aux_sym_7787), (minpoly ℚ a).natDegree ≤ g → aux_decl_69 a ≤ g → AuxStruct196 (U 1 g) a) ∧
  AuxNs6474.aux_sym_7508 fun Ω _ _ _ _ G M => ∀ g, U 1 g ≤ G → (∀ t, M.val (M.y t) ∈ aux_sym_789 g) → ∃ E : aux_sym_349, Module.finrank ℚ E.F ≤ U 2 g ∧ ∀ a, aux_sym_1601 M.y g a →
    M.val a ∈ E.F ∧ M.ht a ≤ U 1 g * (∑ t, M.ht (M.y t) + 1)
end AuxNs5378
