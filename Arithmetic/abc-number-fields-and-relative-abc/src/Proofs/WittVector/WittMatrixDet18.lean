import Proofs.NumberField.NumberFieldPrimeLog
import Proofs.WittVector.MeasureWittZmodExists
import Proofs.Measure.MeasureSubmodulePrime
import Proofs.ZMod.ZmodPrimeNnreal15
import Proofs.Submodule.SubmoduleZmodPrimeEq
import Proofs.WittVector.WittNumberFieldMatrix5

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

variable {p : ℕ} [Fact p.Prime]

def auxDef_13542 (D : ℕ) (t : aux_sym_7932 p) : aux_sym_7932 p := (iterateFrobeniusEquiv (aux_sym_7932 p) p D).symm t
def auxDef_10369 (D : ℕ) (t : (aux_sym_7932 p)ˣ) : (aux_sym_7932 p)ˣ :=
  Units.map (iterateFrobeniusEquiv (aux_sym_7932 p) p D).symm.toMonoidHom t

def eventuallyFilterDef_6 (p : ℕ) {L : Type} [aux_sym_7861 L] (x : ℕ → aux_sym_6440 L) (y : aux_sym_6440 L) : Prop :=
  ∃ c : ℝ, ∀ᶠ D in atTop, aux_sym_7087 (x D) y (c / (p : ℝ) ^ D)

abbrev AuxNs5926 (p : ℕ) [Fact p.Prime] : Type := ℕ →₀ AuxNs265 p
def AuxNs5926.auxDef_149 (v : AuxNs5926 p) : Prop := ∃ l, IsUnit (v l)
def AuxNs5926.aux_decl_141 (n : ℕ) (v v' : AuxNs5926 p) : Prop := ∀ l, (p : AuxNs265 p) ^ n ∣ v l - v' l
def auxDef_546 {m : ℕ} (a : aux_sym_7019 p m) : AuxNs5926 p := a.mapRange (fun x => (x.val : AuxNs265 p)) (by simp)
def sumDef_236 {m : ℕ} (g : aux_sym_2902 p m) (v : AuxNs5926 p) : AuxNs5926 p :=
  v.sum fun l x => x • auxDef_546 (g.1 (aux_sym_253 l))
def wittListSumDef {m : ℕ} (u : List (aux_sym_7019 p m × aux_sym_7932 p)) : AuxNs5926 p :=
  (u.map fun l => WittVector.teichmuller p l.2 • auxDef_546 l.1).sum
def listDef_31 {m : ℕ} (D : ℕ) (u : List (aux_sym_7019 p m × aux_sym_7932 p)) : List (aux_sym_7019 p m × aux_sym_7932 p) :=
  u.map fun l => (l.1, auxDef_13542 D l.2)

section Abstract
variable {m : ℕ} {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} (X : AuxNs2134 m Ω κ)

def eventuallyFilterListDef : Prop := ∀ u u' : List (aux_sym_7019 p m × aux_sym_7932 p), (∀ l ∈ u, l.1 0 = 0) →
    (∀ l ∈ u', l.1 0 = 0) →
  (wittListSumDef u).aux_decl_141 (m + 1) (wittListSumDef u') →
  ∃ c : ℝ, ∀ᶠ D in atTop, aux_sym_7087 (X.aux_sym_9569 D (listDef_31 D u)) (X.aux_sym_9569 D (listDef_31 D u')) (c / (p : ℝ) ^ D)

def eventuallyFilterListDef_2 : Prop := ∀ u : List (aux_sym_7019 p m × aux_sym_7932 p), ∃ c : ℝ, ∀ᶠ D in atTop, ∀ D' ≥ D,
  aux_sym_7087 (X.aux_sym_9569 D (listDef_31 D u)) (X.aux_sym_9569 D' (listDef_31 D' u)) (c / (p : ℝ) ^ D)

structure WittListStruct where
  pt : AuxNs5926 p → Ω.F
  word : ∀ (u : List (aux_sym_7019 p m × aux_sym_7932 p)) w, (∀ l ∈ u, l.1 0 = 0) → (wittListSumDef u).aux_decl_141 (m + 1) w →
    eventuallyFilterDef_6 p (fun D => X.aux_sym_9569 D (listDef_31 D u)) (pt w)
  move : ∀ (g : aux_sym_2902 p m) (w : AuxNs5926 p), w 0 = 0 → g.1 (aux_sym_253 0) = aux_sym_253 0 → aux_sym_192 g (hyp 1 0) = hyp 1 0 →
    X.a g • pt w = pt (sumDef_236 g w)
  aux_sym_2624 : ∀ a (t : (aux_sym_7932 p)ˣ) (w : AuxNs5926 p), a ≠ 0 → w 0 = 0 →
    eventuallyFilterDef_6 p (fun D => auxDef_4375 ((X.aux_sym_1545 a).tor p D (auxDef_10369 D t)) • pt w)
      (pt (w.update a (WittVector.teichmuller p (t : aux_sym_7932 p) * w a)))

structure WittStruct extends WittListStruct X where
  line : AuxNs5926 p → ℕ → Ω.F
  congr : ∀ (v v' : AuxNs5926 p) j, v 0 = 0 → v' 0 = 0 → v.auxDef_149 → j ≤ m + 1 →
      v.aux_decl_141 (m + 1) v' →
    line v j = line v' j
  int : ∀ (a : aux_sym_7019 p m) j, a 0 = 0 → auxDef_11798 a → j ≤ m + 1 → line (auxDef_546 a) j = X.ζ (aux_decl_292 a j)
  fld_2058 : ∀ (g : aux_sym_2902 p m) (v : AuxNs5926 p) j, v 0 = 0 → v.auxDef_149 → j ≤ m + 1 →
      g.1 (aux_sym_253 0) = aux_sym_253 0 →
    aux_sym_192 g (hyp 1 0) = hyp 1 0 → X.a g • line v j = line (sumDef_236 g v) j
  fld_733 : ∀ a (t : (aux_sym_7932 p)ˣ) (v : AuxNs5926 p) j, a ≠ 0 → v 0 = 0 → v.auxDef_149 → j ≤ m + 1 →
    eventuallyFilterDef_6 p (fun D => auxDef_4375 ((X.aux_sym_1545 a).tor p D (auxDef_10369 D t)) • line v j)
      (line (v.update a (WittVector.teichmuller p (t : aux_sym_7932 p) * v a)) j)
  swap : ∀ (g : aux_sym_2902 p m) (i : ℕ) (v : AuxNs5926 p) j, v 0 = 0 → v i = 0 → v.auxDef_149 → j ≤ m + 1 →
    (∀ l, g.1 (aux_sym_253 l) = aux_sym_253 (Equiv.swap 0 i l)) → X.a g • line v j = line v j
  aux_sym_1635 : ∀ (v : AuxNs5926 p) j, v 0 = 0 → v.auxDef_149 → j ≤ m + 1 →
      X.Over {N | AuxNs6004 1 0 N} (line v j)
  aux_sym_4634 : ∀ (v : AuxNs5926 p) j, v 0 = 0 → v.auxDef_149 → j ≤ m + 1 →
    (line v j ⊞₂ X.ζ (aux_decl_292 (aux_sym_253 0) (m + 1 - j))) ⊞₂ X.ζ (aux_sym_251 (aux_sym_253 0)) =
        pt ((p : AuxNs265 p) ^ (m + 1 - j) • v) ⊞₂ X.ζ (aux_sym_251 (aux_sym_253 0))
end Abstract

def primeDef_58 (Q : ∀ {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ}, AuxNs2134 m Ω κ →
    Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : aux_sym_3844.{0} (aux_sym_7932 p)) (κ : ℝ) (X : AuxNs2134 m Ω κ), p ≠ 2 → Q X

def AuxNs3848 : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : aux_sym_3844.{0} (aux_sym_7932 p)) (x : ℕ → M.F),
  ((∃ c : ℝ, ∀ᶠ D in atTop, ∀ D' ≥ D, aux_sym_7087 (x D) (x D') (c / (p : ℝ) ^ D)) → ∃ y, eventuallyFilterDef_6 p x y) ∧
  (∀ y y', eventuallyFilterDef_6 p x y → eventuallyFilterDef_6 p x y' → y = y') ∧
  ∀ (y y' : M.F) (c : ℝ), M.aux_sym_127 = 1 → 0 ≤ c → aux_sym_7087 y y' c → dist y y' ≤ c

def AuxNs6008 : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (A : Type) [Fintype A]
    [DecidableEq A]
  (Q : Matrix A A (AuxNs265 p) → Prop), (∀ a b (c : ℤ), a ≠ b →
      Q (Matrix.transvection a b (c : AuxNs265 p))) →
  (∀ a (t : (aux_sym_7932 p)ˣ), Q (Matrix.diagonal
      (Function.update 1 a (WittVector.teichmuller p (t : aux_sym_7932 p))))) → Q 1 →
  (∀ g h, Q g → Q h → Q (g * h)) → (∀ g h, (∀ a b, (p : AuxNs265 p) ^ n ∣ g a b - h a b) → Q g → Q h) →
  (∀ a b (x : AuxNs265 p), a ≠ b → Q (Matrix.transvection a b x)) ∧ ∀ g, g.det = 1 → Q g

def AuxNs3316 : Prop := ∀ (p : ℕ) [Fact p.Prime] (A σ : Type) [Fintype A] [DecidableEq A]
    [Fintype σ]
  (w : Matrix σ A (AuxNs265 p)), AuxNs564 w → ∃ (i : σ ↪ A) (g : Matrix (Option A) (Option A) (AuxNs265 p)),
      g.det = 1 ∧
    ∀ α, g (some (i α)) none = 0 ∧ ∀ l, g (some (i α)) (some l) = w α l

def AuxNs3538 : Prop := AuxNs3848 → primeDef_58 fun X => eventuallyFilterListDef X → eventuallyFilterListDef_2 X →
    Nonempty (WittListStruct X)
def auxDef_1103 : Prop := AuxNs3848 → AuxNs6008 → AuxNs3316 →
  primeDef_58 fun X => Nonempty (WittListStruct X) → Nonempty (WittStruct X)

section Rule
variable [NeZero p] {W : zmodPrimeDef_17 p} {n : ℕ}

def aux_sym_4969 {A σ : Type} [DecidableEq A] (l : A) (t : (aux_sym_7932 p)ˣ) (w : Matrix σ A (AuxNs265 p)) :
    Matrix σ A (AuxNs265 p) :=
  Matrix.of fun α k => if k = l then WittVector.teichmuller p (t : aux_sym_7932 p) * w α k else w α k

def matrixZmodDef_40 (ζ : AuxNs5297 W n) (ξ : matrixZmodNnrealDef_2 W n) {A : Type} [Fintype A] [DecidableEq A]
    (Z : A → aux_sym_1797 → ZMod (p ^ n))
    (l : A) (N : AuxNs5727 W.M) : Prop :=
  (∀ a, N.AuxNs5301 (ζ Z a)) ∧ ∀ {σ : Type} [Fintype σ] (w : Matrix σ A (AuxNs265 p)) a (t : (aux_sym_7932 p)ˣ),
      AuxNs564 w →
    eventuallyFilterDef_6 p (fun D => auxDef_4375 (N.tor p D (auxDef_10369 D t)) • ξ Z w a) (ξ Z (aux_sym_4969 l t w) a)

structure MatrixZmodSumStruct (ζ : AuxNs5297 W n) (ξ : matrixZmodNnrealDef_2 W n) : Prop where
  base : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → aux_sym_1797 → ZMod (p ^ n)) a,
      AuxNs2909 (fun ω α => E α ω) →
    ξ E 1 a = ζ E a
  pull : ∀ {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype σ]
    (Z : A' → aux_sym_1797 → ZMod (p ^ n)) (L : Matrix A A' ℤ) (w : Matrix σ A (AuxNs265 p)) a,
        AuxNs2909 (fun ω α => Z α ω) →
    AuxNs2909 (fun ω α => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) → AuxNs564 w →
    ξ (fun α ω => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) w a =
        ξ Z (w * L.map (Int.cast : ℤ → AuxNs265 p)) a
  aux_sym_2144 : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → aux_sym_1797 → ZMod (p ^ n))
      (w : Matrix σ A (AuxNs265 p)) a
    (g : aux_sym_4202), AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w → g • ξ Z w a = ξ (fun α => aux_decl_574 g (Z α)) w a
  congr : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → aux_sym_1797 → ZMod (p ^ n))
      (w w' : Matrix σ A (AuxNs265 p)) a,
    AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w → (∀ α l, (p : AuxNs265 p) ^ n ∣ w α l - w' α l) → ξ Z w a =
        ξ Z w' a
  aux_sym_2624 : ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → aux_sym_1797 → ZMod (p ^ n)) (l : A),
      AuxNs2909 (fun ω α => Z α ω) →
    ∃ N, matrixZmodDef_40 ζ ξ Z l N
  aux_sym_2695 : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      (Z Z' : A → aux_sym_1797 → ZMod (p ^ n)),
    AuxNs2909 (fun ω α => Z α ω) → AuxNs2909 (fun ω α => Z' α ω) → ∃ V : B → aux_sym_1797 → ZMod (p ^ n),
      AuxNs2909 (fun ω α => Sum.elim Z V α ω) ∧ AuxNs2909 (fun ω α => Sum.elim Z' V α ω) ∧
      ∀ b, ∃ N, matrixZmodDef_40 ζ ξ (Sum.elim Z V) (.inr b) N ∧
          matrixZmodDef_40 ζ ξ (Sum.elim Z' V) (.inr b) N
  aux_sym_4519 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → aux_sym_1797 → ZMod (p ^ n)) a (α γ : σ) (i : ℕ)
      (χ : ZMod (p ^ n)),
    α ≠ γ → AuxNs2909 (fun ω α => E α ω) → (∀ k, aux_sym_5807 (fun j => a (α, j)) (k + i) ≤
        aux_sym_5807 (fun j => a (γ, j)) k) →
    ζ (Function.update E α fun ω => E α ω + (p : ZMod (p ^ n)) ^ i * χ * E γ ω) a = ζ E a
end Rule

section System
variable [NeZero p] {W : zmodPrimeDef_17 p} {D : AuxNs413 W} (S : aux_sym_10109 D) (U : Set ℝ) (lam : ℝ≥0) (m : ℕ)

def zmodSumDef_7 (ξ : matrixZmodNnrealDef_2 W (m + 1)) : Prop :=
  MatrixZmodSumStruct (S.aux_sym_113 (aux_sym_9676 U) (m + 1)) ξ ∧
      ∀ (ι : ℕ ↪ ℕ) {A : Type} [Fintype A] [DecidableEq A] (i : A ↪ ℕ) (l : A)
    (c : A → ZMod (p ^ (m + 1))), c l = 1 →
    ∃ N, matrixZmodDef_40 (S.aux_sym_113 (aux_sym_9676 U) (m + 1)) ξ
        (Function.update (fun k => aux_sym_4243 ι (aux_sym_253 (i k) : aux_sym_7019 p m)) l
            (aux_sym_4243 ι (∑ k, c k • aux_sym_253 (i k) : aux_sym_7019 p m))) l N ∧
      N.up = S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_sym_251 (∑ k, c k • aux_sym_253 (i k) : aux_sym_7019 p m)) ∧ N.aux_sym_9054 =
          S.aux_sym_10683 (aux_sym_9676 U) lam ι (hyp (1 : aux_sym_2902 p m) (i l))

def auxDef_1628 (ξ : matrixZmodNnrealDef_2 W (m + 1)) : Prop :=
  zmodSumDef_7 S U lam m ξ ∧ MatrixZmodNnrealStruct (S.aux_sym_113 (aux_sym_9676 U) (m + 1)) ξ (integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U))

def matrixZmodDef_29 (ok : ∀ {A : Type}, (A → AuxNs265 p) → Prop) : Prop :=
  ∀ (o : ℕ) (ho : o < m + 1) (ξ : matrixZmodNnrealDef_2 W (m + 1)) (aux_sym_444 : matrixZmodNnrealDef_2 W (o + 1)),
      auxDef_1628 S U lam m ξ →
    auxDef_1628 S U lam o aux_sym_444 → ∀ {A : Type} [Fintype A] [DecidableEq A]
        (Z : A → aux_sym_1797 → ZMod (p ^ (m + 1)))
      (w : Matrix Unit A (AuxNs265 p)), AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w → ok (w ()) →
      aux_sym_444 (fun α ω => aux_sym_1256.aux_sym_27 p (o + 1) (Z α ω)) w (Pi.single ((), Fin.last o) 1) =
               ξ Z w (Pi.single ((), ⟨o, ho⟩) 1)

def aux_decl_654 {A : Type} (w : A → AuxNs265 p) : Prop := ∃ (a b : A) (c : ℕ) (t : aux_sym_7932 p), a ≠ b ∧ w a = 1 ∧
  w b = (p : AuxNs265 p) ^ c * WittVector.teichmuller p t ∧ ∀ k, k ≠ a → k ≠ b → w k = 0
end System

def primeNnrealDef_2 (Q : ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} {D : AuxNs413 W}, aux_sym_10109 D →
    Set ℝ → ℝ≥0 → ℕ → Prop) :
    Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : zmodPrimeDef_17 p) [W.IsDense] (D : AuxNs413 W) (S : aux_sym_10109 D)
      (U : Set ℝ) (lam : ℝ≥0) (m : ℕ),
    IsOpen U → U ⊆ aux_decl_165 p → AuxNs149 p (aux_sym_9676 U) lam → Q S U lam m

def auxDef_7597 : Prop := AuxNs3848 → primeNnrealDef_2 fun {p} _ _ {W} _ S U lam m =>
  ∀ (ι : ℕ ↪ ℕ) (Ω : aux_sym_3844.{0} (aux_sym_7932 p)) (κ : ℝ) (X : AuxNs2134 m Ω κ) (φ : Ω.toAuxStruct26.Hom W.M.toAuxStruct26)
      (hφ : aux_sym_3844.AuxNs2400 φ)
    (Λ : WittStruct X) (h : aux_sym_4202) (g : aux_sym_2902 p m) (v : AuxNs5926 p) (j : ℕ),
    (∀ N, AuxNs3625 N → aux_sym_2222 hφ (X.ζ N) = S.aux_sym_10683 (aux_sym_9676 U) lam ι N) → v 0 = 0 → v.auxDef_149 → j ≤ m + 1 →
        g.1 (aux_sym_253 0) = aux_sym_253 0 →
    aux_sym_192 g (hyp 1 0) = hyp 1 0 → (∀ l, v l ≠ 0 → aux_decl_574 h (aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m)) = aux_sym_4243 ι (g.1 (aux_sym_253 l))) →
    h • aux_sym_2222 hφ (Λ.line v j) = aux_sym_2222 hφ (Λ.line (sumDef_236 g v) j)

def auxDef_3979 : Prop := AuxNs3848 → auxDef_7597 →
    (primeDef_58 fun X => Nonempty (WittStruct X)) →
  primeNnrealDef_2 fun S U lam m => ∃ ξ, zmodSumDef_7 S U lam m ξ

def primeDef_21 (Q : ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} {n : ℕ}, AuxNs5297 W n →
    matrixZmodNnrealDef_2 W n → ℝ → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : zmodPrimeDef_17 p) (n : ℕ) (ζ : AuxNs5297 W n) (ξ : matrixZmodNnrealDef_2 W n)
      (κ : ℝ), 0 < n → p ≠ 2 →
    AuxNs124 ζ κ → MatrixZmodSumStruct ζ ξ → Q ζ ξ κ

def auxDef_13376 : Prop := AuxNs6008 → AuxNs3316 → primeDef_21 fun _ ξ _ =>
    matrixZmodNnrealDef_4 ξ
def auxDef_7281 : Prop := AuxNs3848 → primeDef_21 fun ζ ξ κ => matrixZmodNnrealDef_4 ξ → MatrixZmodNnrealStruct ζ ξ κ
def auxDef_541 : Prop := AuxNs3848 → primeDef_21 fun ζ ξ κ => MatrixZmodNnrealStruct ζ ξ κ → ∀ κ₁ l,
    ZmodDistNnrealStruct ζ κ κ₁ l → matrixZmodDistDef_2 ξ l
def auxDef_8543 : Prop := AuxNs3848 → primeNnrealDef_2 fun S U lam m => matrixZmodDef_29 S U lam m aux_decl_654
def auxDef_10942 : Prop := primeNnrealDef_2 fun S U lam m => matrixZmodDef_29 S U lam m aux_decl_654 →
    matrixZmodDef_29 S U lam m fun _ => True
def auxDef_1396 : Prop := primeNnrealDef_2 fun {p} _ _ _ _ S U lam m =>
    (∀ o, ∃ aux_sym_444, auxDef_1628 S U lam o aux_sym_444) →
  (matrixZmodDef_29 S U lam m fun _ => True) → ∀ ξ, auxDef_1628 S U lam m ξ →
    wittZmodEventuallyDef (S.aux_sym_113 (aux_sym_9676 U) (m + 1)) ξ (integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U))
def auxDef_12217 : Prop := AuxNs3848 → primeDef_21 fun ζ ξ κ => matrixZmodNnrealDef_4 ξ → MatrixZmodNnrealStruct ζ ξ κ →
    wittZmodEventuallyDef ζ ξ κ →
  matrixZmodDistDef_3 ξ κ
def auxDef_5183 : Prop := primeDef_21 fun ζ ξ κ => MatrixZmodNnrealStruct ζ ξ κ → matrixZmodDistDef_3 ξ κ → matrixZmodDistDef ξ κ
def AuxNs1988 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : zmodPrimeDef_17 p) (c : Core W) (n : ℕ)
    (ζ : AuxNs5297 c.W' n)
  (ξ : matrixZmodNnrealDef_2 c.W' n) (κ : ℝ), (MatrixZmodSumStruct ζ ξ → MatrixZmodSumStruct (auxDef_12132 c ζ) fun Z w a =>
      c.aux_decl_62 (ξ Z w a)) ∧
    (wittZmodEventuallyDef ζ ξ κ → wittZmodEventuallyDef (auxDef_12132 c ζ) (fun Z w a => c.aux_decl_62 (ξ Z w a)) κ)
def primeNnrealDef_9 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : zmodPrimeDef_17 p) (c : Core W)
    (D : AuxNs413 c.W') (S : aux_sym_10109 D)
  (U : Set ℝ) (lam : ℝ≥0) (m : ℕ), IsOpen U → U ⊆ aux_decl_165 p → AuxNs149 p (aux_sym_9676 U) lam →
    ∃ ξ, AuxNs4129 (auxDef_12132 c (S.aux_sym_113 (aux_sym_9676 U) (m + 1))) ξ (integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U)) lam
def auxDef_10101 : Prop := primeNnrealDef_9 → primeFinsetDef_15

theorem aux_lem_22541 (lim : AuxNs3848) (aux_sym_4681 : AuxNs6008) (frame : AuxNs3316)
    (congr : primeDef_58 fun X => eventuallyFilterListDef X) (aux_sym_3169 : primeDef_58 fun X => eventuallyFilterListDef_2 X)
    (orbit : AuxNs3538)
    (line : auxDef_1103) (aux_sym_9758 : auxDef_7597) (rule : auxDef_3979) (transport : auxDef_13376)
    (aux_sym_8186 : auxDef_7281)
    (modulus : auxDef_541) (leaf : auxDef_8543) (aux_sym_3699 : auxDef_10942) (action : auxDef_1396)
    (aux_sym_5632 : auxDef_12217)
    (fibre : auxDef_5183) (inc : AuxNs1988) : primeNnrealDef_9 := by
  intro p _ _ W c D S U lam m hU hI ok
  have odd : p ≠ 2 := by have := S.aux_sym_9678; omega
  have lines : primeDef_58 fun X => Nonempty (WittStruct X) := fun p _ m Ω κ X h =>
    line lim aux_sym_4681 frame p m Ω κ X h (orbit lim p m Ω κ X h (congr p m Ω κ X h)
        (aux_sym_3169 p m Ω κ X h))
  have full : ∀ o, ∃ ξ, auxDef_1628 S U lam o ξ := fun o => by
    obtain ⟨ξ, hξ⟩ := rule lim aux_sym_9758 lines p c.W' D S U lam o hU hI ok
    have ex := S.exact hU hI ok (o + 1)
    exact ⟨ξ, hξ, aux_sym_8186 lim p _ _ _ ξ _ o.succ_pos odd ex hξ.1
        (transport aux_sym_4681 frame p _ _ _ ξ _ o.succ_pos odd ex hξ.1)⟩
  obtain ⟨ξ, hξ⟩ := full m
  have act : wittZmodEventuallyDef (S.aux_sym_113 (aux_sym_9676 U) (m + 1)) ξ (integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U)) :=
    action p c.W' D S U lam m hU hI ok full
      (aux_sym_3699 p c.W' D S U lam m hU hI ok (leaf lim p c.W' D S U lam m hU hI ok)) ξ hξ
  have ex := (S.exact hU hI ok (m + 1)).aux_decl_62 c
  have rule' := (inc p W c _ _ ξ (integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U))).1 hξ.1.1
  have act' : wittZmodEventuallyDef _ (fun Z w a => c.aux_decl_62 (ξ Z w a)) _ := (inc p W c _ _ ξ _).2 act
  have tr : matrixZmodNnrealDef_4 fun Z w a => c.aux_decl_62 (ξ Z w a) :=
      transport aux_sym_4681 frame p _ _ _ _ _ m.succ_pos odd ex rule'
  have fr := aux_sym_8186 lim p _ _ _ _ _ m.succ_pos odd ex rule' tr
  have aux_sym_1945 : matrixZmodDistDef_3 (fun Z w a => c.aux_decl_62 (ξ Z w a)) _ :=
      aux_sym_5632 lim p _ _ _ _ _ m.succ_pos odd ex rule' tr fr act'
  exact ⟨_, ex, fr, modulus lim p _ _ _ _ _ m.succ_pos odd ex rule' fr _ _
      (of_nnreal_lem_42 c (S.aux_sym_9699 ok.pf ok.le)), aux_sym_1945,
    fibre p _ _ _ _ _ m.succ_pos odd ex rule' fr aux_sym_1945, tr, act'⟩

end aux_sym_5167.aux_sym_10058
