import Proofs.MvPolynomial.MvpolyMatrixDetDefs9
import Proofs.IntermediateField.IntermediateFieldValuationDerivation37

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs96

open Module AuxNs6291 IntermediateField Filter
open scoped Classical

set_option linter.unusedVariables false

section One

variable {k K : Type} [Field k] [Field K] [Algebra k K] (X : Frame k K) {s : ℕ} (b : Fin s → k)

def aux_sym_5526 (c : k) (ψ : aux_sym_9762 k K → k) : k := ∑ᶠ (y : aux_sym_9762 k K) (_ : y.aux_decl_218 1 (X.x - algebraMap k K c)), ψ y

def aux_sym_7090 (L : ℕ) : Set (aux_sym_9762 k K) := {P | P.aux_decl_218 0 X.x ∧ P.val X.x ∉ Set.range b ∧
  ∃ (i j : Fin s) (l : ℕ), l ≤ L ∧ P.val X.x = b i + l * (b j - b i)}

def AuxNs124 : Prop := ∀ i, (∃ n : ℕ, b i = n) ∨ ∃ y : aux_sym_9762 k K, y.aux_decl_218 0 X.x ∧ X.K y ≠ 0 ∧ y.val X.x = b i

def AuxNs146 (w : ℕ) {r : ℕ} (f : Fin r → K) : Prop :=
  LinearIndependent k f ∧ Submodule.span k (.range f) = X.R w 0

def aux_sym_7527 (z : Fin 2 → K) (J : ℕ × ℕ × ℕ) (φ : K) : k :=
  aux_sym_5526 X J.1 fun y => y.val φ * y.val (z 0) ^ J.2.1 * y.val (z 1) ^ J.2.2

end One

section auxDef_4963

variable {I : Type} (U : Ultrafilter I) {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀] [Algebra k₀ F₀]
  [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] (φ : I → k₀ → k) (Φ : ∀ i, F₀ → F i)

structure AuxNs6770 : Prop where
  const : AuxNs5148 (U : Filter I) (B := fun _ => k) φ
  hom : AuxNs5148 (U : Filter I) Φ
  comm : ∀ c, ∀ᶠ i in U, Φ i (algebraMap k₀ F₀ c) = algebraMap k (F i) (φ i c)
  gen : ∃ z : Finset F₀, ∀ᶠ i in U, adjoin k (Φ i '' z) = ⊤

def eventuallyDef_16 (Q : ∀ i, aux_sym_9762 k (F i)) (P : aux_sym_9762 k₀ F₀) : Prop := ∀ f, f ∈ P.R ↔ ∀ᶠ i in U, Φ i f ∈ (Q i).R

def aux_sym_311 (Q : ∀ i, aux_sym_9762 k (F i)) : Prop := ∀ f, ∀ᶠ i in U, Φ i f ∈ (Q i).R

structure aux_sym_2941 (sp : ∀ i, aux_sym_9762 k₀ F₀ → aux_sym_9762 k (F i)) : Prop where
  ord : ∀ P f, ∀ᶠ i in U, (sp i P).aux_sym_61 (Φ i f) = P.aux_sym_61 f
  ge : ∀ P n f, ∀ᶠ i in U, (sp i P).aux_decl_218 n (Φ i f) ↔ P.aux_decl_218 n f
  val : ∀ P f, ∀ᶠ i in U, (sp i P).val (Φ i f) = φ i (P.val f)
  inj : ∀ P P', P ≠ P' → ∀ᶠ i in U, sp i P ≠ sp i P'
  all : ∀ Q : ∀ i, aux_sym_9762 k (F i), aux_sym_311 U Φ Q ∨ ∃ P, ∀ᶠ i in U, Q i = sp i P
  aux_sym_1139 : ∀ f, ∀ᶠ i in U, ∀ Q : aux_sym_9762 k (F i), Q.aux_sym_61 (Φ i f) ≠ 0 → ∃ P, P.aux_sym_61 f ≠ 0 ∧ Q = sp i P

end auxDef_4963

def auxDef_1403 (p : ∀ (I : Type) (_ : Ultrafilter I) (k₀ F₀ k : Type) (F : I → Type) [Field k₀] [Field F₀] [Algebra k₀ F₀]
    [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] (_ : I → k₀ → k), (∀ i, F₀ → F i) → Prop) : Prop :=
  ∀ (I : Type) (U : Ultrafilter I) (k₀ F₀ k : Type) (F : I → Type) [Field k₀] [Field F₀] [Algebra k₀ F₀] [Field k]
    [∀ i, Field (F i)] [∀ i, Algebra k (F i)] [AuxNs699 k₀ F₀] [∀ i, AuxNs699 k (F i)] (φ : I → k₀ → k)
    (Φ : ∀ i, F₀ → F i), AuxNs6770 U φ Φ → p I U k₀ F₀ k F φ Φ

def eventuallyDef_20 (p : ∀ (I : Type) (_ : Ultrafilter I) (k₀ F₀ k : Type) (F : I → Type) [Field k₀] [Field F₀] [Algebra k₀ F₀]
    [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] (_ : I → k₀ → k) (_ : ∀ i, F₀ → F i) (_ : Frame k₀ F₀)
    (_ : ∀ i, Frame k (F i)), (∀ i, aux_sym_9762 k₀ F₀ → aux_sym_9762 k (F i)) → Prop) : Prop :=
  auxDef_1403 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ (X₀ : Frame k₀ F₀) (X : ∀ i, Frame k (F i))
    (sp : ∀ i, aux_sym_9762 k₀ F₀ → aux_sym_9762 k (F i)), (∀ᶠ i in U, (X i).x = Φ i X₀.x) → aux_sym_2941 U φ Φ sp →
      p I U k₀ F₀ k F φ Φ X₀ X sp

def derivationDef_3 : Prop := auxDef_1403 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ (X₀ : Frame k₀ F₀)
  (D : ∀ i, Derivation k (F i) (F i)) (f : F₀), ∀ᶠ i in U, D i (Φ i f) = Φ i (X₀.D f) * D i (Φ i X₀.x)

def AuxNs100 : Prop := auxDef_1403 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ X₀ : Frame k₀ F₀,
  ∃ X : ∀ i, Frame k (F i), ∀ᶠ i in U, (X i).x = Φ i X₀.x

def Indep : Prop := auxDef_1403 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ (r : ℕ) (f : Fin r → F₀), LinearIndependent k₀ f →
  ∀ᶠ i in U, LinearIndependent k fun j => Φ i (f j)

def eventuallyDef_19 : Prop := auxDef_1403 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ Q : ∀ i, aux_sym_9762 k (F i),
  (aux_sym_311 U Φ Q ∨ ∃ P : aux_sym_9762 k₀ F₀, eventuallyDef_16 U Φ Q P) ∧ ∀ P : aux_sym_9762 k₀ F₀, eventuallyDef_16 U Φ Q P → ∀ f, ∀ᶠ i in U,
    0 < (Q i).aux_sym_61 (Φ i P.aux_sym_350) ∧ (Q i).aux_sym_61 (Φ i f) = P.aux_sym_61 f * (Q i).aux_sym_61 (Φ i P.aux_sym_350) ∧
      (Q i).val (Φ i f) = φ i (P.val f)

def AuxNs1695 : Prop := auxDef_1403 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ (x : F₀) (n : ℕ) (e : Fin n → F₀),
  Submodule.span k₀⟮x⟯ (.range e) = ⊤ → ∀ᶠ i in U, Submodule.span k⟮Φ i x⟯ (.range fun j => Φ i (e j)) = ⊤

def AuxNs273 : Prop := auxDef_1403 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ x : F₀, (∀ c, x ≠ algebraMap k₀ F₀ c) →
  ∀ᶠ i in U, (∀ c, Φ i x ≠ algebraMap k (F i) c) ∧ finrank k⟮Φ i x⟯ (F i) = finrank k₀⟮x⟯ F₀

def eventuallyDef_2 : Prop := auxDef_1403 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ P : aux_sym_9762 k₀ F₀, ∃ Q : ∀ i, aux_sym_9762 k (F i),
  eventuallyDef_16 U Φ Q P ∧ (∀ᶠ i in U, (Q i).aux_sym_61 (Φ i P.aux_sym_350) = 1) ∧ ∀ Q', eventuallyDef_16 U Φ Q' P → ∀ᶠ i in U, Q' i = Q i

def AuxNs2209 : Prop := auxDef_1403 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∃ sp, aux_sym_2941 U φ Φ sp

def AuxNs2701 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [AuxNs699 k K] (X : Frame k K) (Q : aux_sym_9762 k K)
  (n : ℕ) (e : Fin n → K) (a : Fin n → Fin n → k⟮X.x⟯), Q.aux_decl_218 0 X.x → Submodule.span k⟮X.x⟯ (.range e) = ⊤ →
  (∀ j, Q.aux_decl_218 0 (e j) ∧ X.D (e j) = ∑ l, a j l • e l ∧ ∀ l, Q.aux_decl_218 0 (a j l : K)) → X.K Q = 0

def AuxNs171 : Prop := eventuallyDef_20 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ X₀ X sp =>
  (∀ P, ∀ᶠ i in U, (X i).K (sp i P) = X₀.K P) ∧
  (∀ᶠ i in U, ∀ Q, (X i).K Q ≠ 0 → ∃ P, X₀.K P ≠ 0 ∧ Q = sp i P) ∧ ∀ᶠ i in U, aux_sym_2928 k (F i) = aux_sym_2928 k₀ F₀

def AuxNs6677 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [AuxNs699 k K] (X : Frame k K) (w : ℕ),
  2 ≤ aux_sym_2928 k K → Module.Finite k (X.R w 0) ∧ (w = 1 → finrank k (X.R w 0) = aux_sym_2928 k K) ∧
    (2 ≤ w → finrank k (X.R w 0) = dim (aux_sym_2928 k K) w)

def AuxNs5246 : Prop := eventuallyDef_20 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ X₀ X sp => ∀ w : ℕ,
  (∀ q ∈ X₀.R w 0, ∀ᶠ i in U, Φ i q ∈ (X i).R w 0) ∧ (2 ≤ aux_sym_2928 k₀ F₀ → 0 < w → ∀ (r : ℕ) (f : Fin r → F₀),
    AuxNs146 X₀ w f → ∀ᶠ i in U, AuxNs146 (X i) w fun j => Φ i (f j))

def eventuallyDef_17 : Prop := eventuallyDef_20 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ X₀ X sp => ∀ (s : ℕ) (b : Fin s → k₀),
  (∀ᶠ i in U, AuxNs364 (X i) (fun j => φ i (b j)) ↔ AuxNs364 X₀ b) ∧
    (AuxNs124 X₀ b → ∀ᶠ i in U, AuxNs124 (X i) fun j => φ i (b j))

def auxDef_5037 : Prop := eventuallyDef_20 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ X₀ X sp =>
  (∀ (c : k₀) (h_step_36782 : aux_sym_9762 k₀ F₀ → k₀) (ψ : ∀ i, aux_sym_9762 k (F i) → k), (∀ P, ∀ᶠ i in U, ψ i (sp i P) = φ i (h_step_36782 P)) →
    ∀ᶠ i in U, aux_sym_5526 (X i) (φ i c) (ψ i) = φ i (aux_sym_5526 X₀ c h_step_36782)) ∧
  (∀ z J f, ∀ᶠ i in U, aux_sym_7527 (X i) (fun j => Φ i (z j)) J (Φ i f) = φ i (aux_sym_7527 X₀ z J f)) ∧
  ∀ (s : ℕ) (b : Fin s → k₀) (L : ℕ), (aux_sym_7090 X₀ b L).Finite ∧
    ∀ᶠ i in U, aux_sym_7090 (X i) (fun j => φ i (b j)) L = sp i '' aux_sym_7090 X₀ b L

def AuxNs1888 : Prop := eventuallyDef_20 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ X₀ X sp => ∀ (s : ℕ) (b u : Fin s → k₀), AuxNs364 X₀ b →
  ∀ η ∈ X₀.R 2 0, ∀ᶠ i in U, aux_sym_352 (X i) (fun j => φ i (b j)) (fun j => φ i (u j)) (Φ i η) = φ i (aux_sym_352 X₀ b u η)

def AuxNs468 : Prop := ∀ (I : Type) (U : Ultrafilter I) (B : I → Type) [∀ i, Field (B i)],
  ∃ (A : Type) (_ : Field A) (π : (∀ i, B i) →+* A), Function.Surjective π ∧ (∀ a, π a = 0 ↔ ∀ᶠ i in U, a i = 0) ∧
    ((∀ i, IsAlgClosed (B i)) → IsAlgClosed A) ∧ ((∀ i, CharZero (B i)) → CharZero A)

def Exists : Prop := ∀ (I : Type) (U : Ultrafilter I) (k : Type) (F : I → Type) [Field k] [∀ i, Field (F i)]
  [∀ i, Algebra k (F i)] [∀ i, AuxNs699 k (F i)] (z : ∀ i, Fin 2 → F i) (G : I → MvPolynomial (Fin 2) k) (n : ℕ)
  (κ : Type) [Finite κ] (a : κ → I → k),
  (∀ i, adjoin k (Set.range (z i)) = ⊤ ∧ G i ≠ 0 ∧ MvPolynomial.aeval (z i) (G i) = 0 ∧ (G i).totalDegree ≤ n) →
  (∀ m : Fin 2 →₀ ℕ, m 0 ≤ n → m 1 ≤ n → ∃ t, ∀ i, (G i).coeff m = a t i) →
  ∃ (k₀ F₀ : Type) (_ : Field k₀) (_ : Field F₀) (_ : Algebra k₀ F₀) (_ : AuxNs699 k₀ F₀) (_ : CharZero k₀)
    (φ : I → k₀ → k) (Φ : ∀ i, F₀ → F i) (z₀ : Fin 2 → F₀) (a₀ : κ → k₀), AuxNs6770 U φ Φ ∧
    adjoin k₀ (Set.range z₀) = ⊤ ∧ (∀ᶠ i in U, (∀ j, Φ i (z₀ j) = z i j) ∧ ∀ t, φ i (a₀ t) = a t i) ∧
    Algebra.IsAlgebraic (adjoin ℚ (Set.range a₀)) k₀

def AuxNs289 : Prop := ∀ (k₀ F₀ : Type) [Field k₀] [Field F₀] [Algebra k₀ F₀] [AuxNs699 k₀ F₀],
  (∀ (k : Type) [Field k] [IsAlgClosed k] (i : k₀ →+* k), ∃ (F : Type) (_ : Field F) (_ : Algebra k F)
    (_ : AuxNs699 k F) (j : F₀ →+* F), AuxNs6770 (pure () : Ultrafilter Unit) (F := fun _ => F) (fun _ => i) fun _ => j) ∧
  ∀ (i : k₀ →+* k₀) (j : F₀ ≃+* F₀), (∀ c, j (algebraMap k₀ F₀ c) = algebraMap k₀ F₀ (i c)) →
    AuxNs6770 (pure () : Ultrafilter Unit) (F := fun _ => F₀) (fun _ => i) fun _ => j

def auxDef_7993 : Prop := AuxNs2638 → derivationDef_3
def AuxNs2438 : Prop := AuxNs2638 → derivationDef_3 → AuxNs100
def auxDef_11919 : Prop := AuxNs2638 → derivationDef_3 → AuxNs100 → Indep
def auxDef_13424 : Prop := AuxNs2638 → eventuallyDef_19
def auxDef_12225 : Prop := AuxNs1695
def auxDef_5283 : Prop := AuxNs2638 → AuxNs100 → Indep → eventuallyDef_19 → AuxNs1695 → AuxNs273
def auxDef_360 : Prop := AuxNs2638 → eventuallyDef_19 → AuxNs273 → eventuallyDef_2
def auxDef_10075 : Prop := AuxNs2638 → eventuallyDef_19 → eventuallyDef_2 → AuxNs2209
def auxDef_6494 : Prop := AuxNs2638 → AuxNs6813.algHomDef_105 → AuxNs2701
def auxDef_928 : Prop := AuxNs2638 → derivationDef_3 → AuxNs1695 → AuxNs2701 → AuxNs171
def auxDef_11395 : Prop := AuxNs2638 → AuxNs6677
def auxDef_11298 : Prop := AuxNs2638 → Indep → AuxNs171 → AuxNs6677 → AuxNs5246
def auxDef_4310 : Prop := AuxNs2638 → AuxNs171 → eventuallyDef_17
def auxDef_2391 : Prop := AuxNs2638 → auxDef_5037
def AuxNs6039 : Prop := Val.algHomSumDef → Val.AuxNs180 → AuxNs5246 → eventuallyDef_17 → auxDef_5037 → AuxNs1888
def auxDef_12551 : Prop := AuxNs468
def auxDef_8092 : Prop := AuxNs2638 → AuxNs468 → Exists
def auxDef_9046 : Prop := AuxNs2638 → AuxNs289

structure AuxNs263 : Prop where
  deriv : derivationDef_3
  frames : AuxNs100
  degree : AuxNs273
  aux_sym_7738 : AuxNs2209
  canon : AuxNs171
  dim : AuxNs6677
  aux_sym_4531 : AuxNs5246
  aux_sym_1088 : eventuallyDef_17
  aux_sym_1287 : auxDef_5037
  aux_sym_1882 : AuxNs1888
  aux_sym_7923 : Exists
  extend : AuxNs289

end aux_sym_5167.AuxNs6225.AuxNs96
