import Proofs.NumberField.NumberFieldPlaceMvpoly46

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial NumberField Module aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 aux_sym_349
open aux_sym_5167.aux_sym_10058 aux_sym_5167.AuxNs108
open aux_sym_5167.One (lead aux_sym_14)
open aux_sym_4157 (ht)
open Fintype (card)

structure aux_sym_3910 (F : Type) [Field F] [NumberField F] (s r : ℕ) where
  K : ℕ
  D : ℕ
  W : ℕ
  T : ℕ
  y : ℕ
  t : ℕ
  J : ℝ
  x : Fin s ⊕ Fin r → F
  ν : Matrix (Fin s ⊕ Fin r) (Fin s) F
  L : Fin s → ℝ
  u : Bool → F
  aux_sym_6518 : InfinitePlace F → AuxNs38 (Fin s ⊕ Fin r)
  κ₁ : FinitePlace F → AuxNs38 (Fin s ⊕ Fin r)

structure AuxStruct183 (s r : ℕ) (φ : Type) where
  π : ℕ → Fin (s + r) → Fin s ⊕ Fin r
  l₁ : Fin s ⊕ Fin r
  shape : φ → AuxNs38 (Fin s ⊕ Fin r)
  order : φ → Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)
  cls : AuxNs38 (Fin s ⊕ Fin r) → (Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)) → φ

namespace aux_sym_3910
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : aux_sym_3910 F s r)

def aux_sym_226 : ℕ := ⌈Real.exp (d.J / (10 * d.K * d.T))⌉₊

def logDef_37 : ℝ := Real.log d.aux_sym_226

def size (j : ℕ) (k : Fin (s + r)) : ℕ :=
  if h : (k : ℕ) < j ∧ (k : ℕ) < s then
    ⌈(max (d.L ⟨k, h.2⟩) 0 + ((s + r) ^ 2 : ℕ) * Real.log 2) / d.logDef_37⌉₊
  else ⌈((s + r) ^ 2 : ℕ) * Real.log 2 / d.logDef_37⌉₊

def aux_sym_3781 (j : ℕ) : ℕ :=
  if s ≤ j then d.y else
    aux_sym_3781 (j + 1) + (2 * aux_sym_3781 (j + 1) + 1) * (j + 2) + 1 + 11 * (d.K + 1)
termination_by s - j

def first : ℕ := max 1 (Finset.univ.filter fun k : Fin s => d.L k < 2 * d.K * d.J).card

def auxDef_3880 (j : ℕ) : ℕ := if h : 0 < s + r then d.size j ⟨0, h⟩ else 0

def auxDef_12827 (j : ℕ) : ℕ := if h : j - 1 < s + r then d.size j ⟨j - 1, h⟩ else 0

def aux_decl_196 (j : ℕ) : ℕ :=
  if j = d.first then
    d.T * ∑ i, d.size j i + Finset.univ.sup (d.size j) + (d.aux_sym_3781 j + 3) * d.auxDef_3880 j -
      d.T * d.auxDef_3880 j
  else
    d.T * ∑ i, d.size j i + Finset.univ.sup (d.size j) + d.aux_sym_3781 j * d.auxDef_12827 j -
      d.aux_sym_3781 (j - 1) * d.auxDef_12827 j

end aux_sym_3910

namespace aux_sym_3910
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : aux_sym_3910 F s r) {φ : Type}

def aux_sym_288 (π : Fin (s + r) → Fin s ⊕ Fin r) (j : ℕ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F :=
  fun l k => if h : (k : ℕ) < j ∧ (k : ℕ) < s then d.ν l ⟨k, h.2⟩ else if l = π k then 1 else 0

def aux_sym_9852 (b : Bool) : F := if b then ((d.aux_sym_226 : ℕ) : F)⁻¹ else 1

def aux_sym_3876 (ch : AuxStruct183 s r φ) (κ : AuxNs38 (Fin s ⊕ Fin r)) (j : ℕ) :
    Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F :=
  matrixDef_245 κ (d.u κ.real) * d.aux_sym_288 (ch.π j) j *
    Matrix.diagonal fun k => d.aux_sym_9852 κ.real ^ d.size j k
end aux_sym_3910

section Factors
variable {F ι : Type} [Field F] {n : ℕ}

def AuxNs169 (M : Matrix ι (Fin n) F) (τ : Fin n ≃ ι) (Y : Matrix ι (Fin n) F)
    (B : Matrix (Fin n) (Fin n) F) : Prop :=
  M = Y * B ∧ (∀ i k, k < i → B i k = 0) ∧ (∀ i, B i i * lead M τ i.castSucc = lead M τ i.succ) ∧
    (∀ l i, AuxNs6360 ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) (Y l i)) ∧
    (∀ i k, AuxNs6360 ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) (B i k)) ∧
    ∀ w : AbsoluteValue F ℝ, (∀ i l, w (One.aux_sym_14 M τ i l) ≤ w (lead M τ i.succ)) → ∀ c : ℝ,
      ((2 : ℝ) ^ n ^ 2 ≤ c ∨ 1 ≤ c ∧ IsNonarchimedean w) → (∀ l i, w (Y l i) ≤ 1) ∧
      (∀ k (X : ℝ), (∀ l, w (M l k) ≤ X) → ∀ i, w (B i k) ≤ c * X) ∧
      ∀ τ' j, w (lead M τ' j) ≤ c * w (lead M τ j)

open Classical in
def aux_decl_115 (M : Matrix ι (Fin n) F) (τ : Fin n ≃ ι) :
    Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F :=
  if ∀ i, lead M τ i ≠ 0 then Classical.epsilon fun p => AuxNs169 M τ p.1 p.2 else (M, 1)

def matrixDef_161 {s r : ℕ} (w : AbsoluteValue F ℝ) (M : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F) :
    Fin (s + r) ≃ Fin s ⊕ Fin r :=
  @Classical.epsilon _ ⟨finSumFinEquiv.symm⟩ fun τ =>
    (∀ i, lead M τ i ≠ 0) ∧ ∀ i l, w (One.aux_sym_14 M τ i l) ≤ w (lead M τ i.succ)
end Factors

namespace aux_sym_3910
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : aux_sym_3910 F s r) {φ : Type}

def matrixDef_282 (ch : AuxStruct183 s r φ) (f : φ) (j : ℕ) :
    Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F × Matrix (Fin (s + r)) (Fin (s + r)) F :=
  aux_decl_115 (d.aux_sym_3876 ch (ch.shape f) j) (ch.order f (Fin.ofNat _ j))

def aux_sym_8509 (ch : AuxStruct183 s r φ) : aux_sym_3711 s r φ :=
  ⟨d.first, ch.π, d.size, d.aux_sym_3781, d.aux_decl_196, ch.shape, ch.l₁⟩

def aux_sym_77 (ch : AuxStruct183 s r φ) (e : ℕ) : AuxNs117 s r φ F where
  x := d.x
  ν := d.ν
  u := d.u
  v := d.aux_sym_9852
  u' f l := d.x l * d.u (ch.shape f).real ^ (-(ch.shape f).e l)
  t f l := d.u (ch.shape f).real ^ (if (ch.shape f).kind = 2 then 1 else 0) /
    (d.x l * d.u (ch.shape f).real ^ (-(ch.shape f).e l))
  y j f q := match q.1 with
    | some l => if (ch.shape f).kind = 1 ∧ l = (ch.shape f).i₀ then 0
        else (d.matrixDef_282 ch f j).1 l q.2
    | none => if (ch.shape f).kind = 1 then (d.matrixDef_282 ch f j).1 (ch.shape f).i₀ q.2 else 0
  b j f q := (d.matrixDef_282 ch f j).2 q.1 q.2
  β o f := match o with
    | none => d.x ch.l₁ ^ (if 0 ≤ (ch.shape f).e ch.l₁ then e + d.t else e)
    | some j => (∏ l, d.x l) ^ d.D *
        (∏ i : Fin (s + r) with j.val ≤ i.val, (d.matrixDef_282 ch f j).2 i i) ^
          (d.T - 2 * d.aux_sym_3781 j - 1) /
        (d.u (ch.shape f).real ^ (ch.shape f).aux_sym_308 d.D d.W *
          d.aux_sym_9852 (ch.shape f).real ^ d.aux_decl_196 j)

def placeDef_23 (ch : AuxStruct183 s r φ) (w : InfinitePlace F) : φ :=
  ch.cls (d.aux_sym_6518 w) fun j => matrixDef_161 w.1 (d.aux_sym_3876 ch (d.aux_sym_6518 w) j)

def placeDef_4 (ch : AuxStruct183 s r φ) (w : FinitePlace F) : φ :=
  ch.cls (d.κ₁ w) fun j => matrixDef_161 w.1 (d.aux_sym_3876 ch (d.κ₁ w) j)
end aux_sym_3910
end aux_sym_5167.AuxNs1036
