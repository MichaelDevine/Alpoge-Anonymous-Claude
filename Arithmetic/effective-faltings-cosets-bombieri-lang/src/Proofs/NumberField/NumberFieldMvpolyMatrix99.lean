module
public import Proofs.NumberField.NumberFieldMvpolyMatrix96
public import Proofs.MvPolynomial.Mvpoly

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs1607

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def evalDef_19 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : AuxNs2124 F δ) (i : ℕ) (x : Fin 2 → F) (e : Fin 2),
    eval x (f.mvpolyDef_14 i e) = (f.lift^[i] x) e

def auxDef_2867 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : AuxNs2124 F δ) (i : ℕ) (e : Fin 2), (f.mvpolyDef_14 i e).IsHomogeneous (δ ^ i)

def aevalDef_8 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : AuxNs2124 F δ) (i : ℕ) (x : Fin 2 → AlgebraicClosure F),
    (∀ e, aeval x (f.mvpolyDef_14 i e) = 0) → x = 0

def AuxNs2812 : Prop :=
  ∀ (F : Type) [Field F] (U V : MvPolynomial (Fin 2) F) (D D' : ℕ), U.IsHomogeneous D → V.IsHomogeneous D' →
    (∀ x : Fin 2 → AlgebraicClosure F, aeval x U = 0 → aeval x V = 0 → x = 0) → IsRelPrime U V

def mvpolySumDef_18 : Prop :=
  ∀ (F : Type) [Field F] (U V : MvPolynomial (Fin 2) F) (D m n : ℕ) (A : Fin n → MvPolynomial (Fin 2) F),
    U.IsHomogeneous D → V.IsHomogeneous D → IsRelPrime U V → m < D → (∀ a, (A a).IsHomogeneous m) →
      ∑ a, A a * U ^ (a : ℕ) * V ^ (n - 1 - a) = 0 → ∀ a, A a = 0

def auxDef_10960 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : AuxNs2124 F δ) (j : ℕ) (a : Fin j → Fin δ), 1 ≤ δ →
    (f.mvpolyProdDef_14 j a).IsHomogeneous (δ ^ j - 1)

def auxDef_9007 : Prop := auxDef_2867 → auxDef_10960

def linIndepDef_8 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : AuxNs2124 F δ) (j : ℕ), 1 ≤ δ → LinearIndependent F (f.mvpolyProdDef_14 j)

def auxDef_5196 : Prop :=
  auxDef_2867 → aevalDef_8 → AuxNs2812 → mvpolySumDef_18 → auxDef_10960 →
    linIndepDef_8

def mvpolyEvalDef_44 : Prop :=
  ∀ (F : Type) [Field F] (n : ℕ) (P : MvPolynomial (Fin 2) F) (x : Fin (n + 1) → Fin 2 → F),
    P.IsHomogeneous n → auxDef_10038 x → (∀ b, eval (x b) P = 0) → P = 0

def mvpolyMatrixDetDef_32 : Prop :=
  ∀ (F : Type) [Field F] (k : ℕ) (s : Fin k → MvPolynomial (Fin 2) F) (x : Fin k → Fin 2 → F), 1 ≤ k →
    (∀ a, (s a).IsHomogeneous (k - 1)) → LinearIndependent F s → auxDef_10038 x →
      (Matrix.of fun a b => eval (x b) (s a)).det ≠ 0

def auxDef_7316 : Prop := mvpolyEvalDef_44 → mvpolyMatrixDetDef_32

end aux_sym_5167.AuxNs1607
