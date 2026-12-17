import Proofs.NumberField.NumberFieldZmodDistDefs2

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349
open aux_sym_5167.E (auxDef_263 AuxNs6477 aux_sym_10349 auxDef_1178 zmodDef_125)
open aux_sym_5167.E.AuxStruct286 (aux_sym_387 aux_sym_7135 AuxNs163)

structure aux_sym_1884 (A : AuxStruct6) (n : ℕ) where
  S : AuxNs218 A n
  J : ℝ
  U : ℕ
  π : ℝ
  x : ℝ
  H : ℝ
  μ₁ : ℝ
  N : ℕ

namespace aux_sym_1884
variable {A : AuxStruct6} {n : ℕ} (L : aux_sym_1884 A n)
def ε : ℝ := L.S.lam / (L.U : ℝ) ^ 5
def ρ : ℕ := ⌈(L.U : ℝ) ^ 9 * L.S.lam⌉₊
def h : ℝ := (L.S.lam : ℝ) ^ 2 * L.J / (L.U : ℝ) ^ 3
def κ₁ : ℝ := L.S.κ + (L.S.lam : ℝ) ^ 2 / L.U
def top : ℝ := L.U * (L.S.lam : ℝ) ^ 2 * L.J

variable {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
def Lift (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.AuxStruct4) (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ) : Prop :=
  ∀ Z, AuxNs6477 Z z 0 → ∃ y, A.AuxNs12 L.ρ (D + c * L.h) y ∧
      L.S.AuxNs5071 Z w a y (c * L.ε) (100 * L.π) (c * L.μ₁)
structure AuxNs149 (z : 𝒜 → ℝ) (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ) : Prop where
  card : Fintype.card 𝒜 ≤ L.N
  aux_sym_7269 : ∀ α, L.x ≤ z α
  sum : ∑ q, (a q : ℝ) ≤ L.U
  ht : 2 * D ≤ L.top
  aux_sym_4293 : c ≤ L.U
def Base (z : ℝ) : Prop := ∀ (j : Fin n) (Z : Unit → auxDef_263), AuxNs6477 Z (fun _ => z) 0 →
    ∃ (y : A.M.F) (R : ℕ),
  A.AuxNs12 R (L.h / 2) y ∧ L.S.AuxNs5071 Z (fun _ _ : Unit => 1) (Pi.single ((), j) 1) y (L.ε / 2)
      (100 * L.π) (L.μ₁ / 2)
def aux_sym_199 (z : ℝ) : ℕ := ⌊Real.exp (z / 2)⌋₊
def aux_sym_10276 (x : ℝ) : ℕ → ℝ → Finset ℝ
  | 0, z => {z}
  | p + 1, z => open Classical in aux_sym_10276 x p (z / 2 + 3 * x) ∪ aux_sym_10276 x p (z - Real.log (aux_sym_199 z))
end aux_sym_1884

def aux_sym_3491 {R 𝒜 𝒜' σ σ' : Type} [Zero R] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) : σ ⊕ σ' → 𝒜 ⊕ 𝒜' → R
  | .inl α, .inl l => w α l
  | .inr α, .inr l => w' α l
  | _, _ => 0
def aux_sym_3343 {σ σ' : Type} {n : ℕ} (a : σ × Fin n → ℝ≥0) (a' : σ' × Fin n → ℝ≥0) :
    (σ ⊕ σ') × Fin n → ℝ≥0
  | (.inl α, j) => a (α, j)
  | (.inr α, j) => a' (α, j)
def finsetCardDef {r : ℕ} (x : ℝ) (I : Finset (Fin r)) : ℝ := 2 * x * ((r : ℝ) - I.card)

def AuxNs3463 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (S : AuxNs218 A n) (P : A.aux_sym_7730) {𝒜 σ 𝒜' σ' : Type}
    [Fintype 𝒜] [DecidableEq 𝒜]
  [Fintype σ] [DecidableEq σ] [Fintype 𝒜'] [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ']
      (Z : 𝒜 → auxDef_263) (Z' : 𝒜' → auxDef_263)
  (w : σ → 𝒜 → A.AuxStruct4) (w' : σ' → 𝒜' → A.AuxStruct4) a a' (y y' : A.M.F) (e e' p t : ℝ), P ∈ S.W →
      (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) →
  S.AuxNs4076 P Z w a y e p → S.AuxNs4076 P Z' w' a' y' e' p →
      dist (A.auxDef_6224 P (y ⊞₂ y')) (A.auxDef_6224 P y ⊞₂ A.auxDef_6224 P y') ≤ t →
  S.AuxNs4076 P (Sum.elim Z Z') (aux_sym_3491 w w') (aux_sym_3343 a a') (y ⊞₂ y') (e + e' + t) p
def distNnrealDef_2 : Prop := ∀ {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] (y z : X) (r e : ℝ),
    aux_sym_2804 z = r → dist y z ≤ e →
  0 < r → 2 * e ≤ r → dist ((2 : ℝ≥0)⁻¹ • y) z ≤ r - aux_sym_2804 y / 2 + e ^ 2 / r

def cardDef_152 : Prop := ∀ (x : ℝ) (p : ℕ) (z : ℝ), 1 ≤ x → 0 ≤ z →
    (aux_sym_1884.aux_sym_10276 x p z).card ≤ 2 ^ p ∧
  ∀ z' ∈ aux_sym_1884.aux_sym_10276 x p z, z / 2 ^ p ≤ z' ∧ z' ≤ z / 2 ^ p + 6 * x

end aux_sym_5167.aux_sym_10058.AuxNs4887
