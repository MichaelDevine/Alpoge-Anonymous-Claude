import Proofs.NumberField.NumberFieldZmodDistDefs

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
structure AuxNs2514 : Prop where
  aux_sym_9825 : 100 ≤ L.U ∧ 0 < n ∧ 10 * n ≤ L.U
  lam : (L.U : ℝ) ^ 30 ≤ L.S.lam ∧ (L.S.lam : ℝ) ^ 2 / 3 ≤ L.S.κ ∧ L.S.κ ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2
  low : L.U ^ 15 * L.ρ ≤ L.S.aux_sym_4644 ∧ (L.U : ℝ) ^ 16 * L.top ≤ L.S.aux_sym_9049 ∧ L.S.aux_sym_79 ≤ 1 ∧ 2 * L.U ^ 13 < L.S.pmin
  aux_sym_2476 : (L.U : ℝ) ^ 60 * (L.S.c₀ * (L.S.aux_sym_4644 : ℝ) ^ 3) ≤ L.J
  aux_sym_5341 : (L.U : ℝ) ^ 15 * L.S.aux_sym_5341 ≤ L.μ₁ ∧ 40 * L.S.aux_sym_4644 * ((L.U : ℝ) ^ 14 * L.top) / L.S.η ≤ L.μ₁ ∧
    (L.U : ℝ) ^ 15 * L.J ^ 2 ≤ L.μ₁ ∧ (L.U : ℝ) ^ 2 * L.μ₁ < L.S.card
  aux_sym_10912 : 0 < L.π ∧ L.π ≤ 1 / 1000 ∧ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.aux_sym_8911 - L.x) ≤ L.π ∧ 0 ≤ L.S.aux_sym_8911 ∧ 1 ≤ L.N ∧
    ∀ p, 0 ≤ p → p ≤ 300 * L.π → L.U * L.N * L.S.aux_sym_2300 p ≤ L.ε / 10
  size : (L.U : ℝ) ^ 36 * (L.H + L.x) ≤ L.J ∧ aux_sym_9469 A.F ≤ L.H ∧ 1 ≤ L.H ∧ L.U ≤ L.x

variable {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
def Lift (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.AuxStruct4) (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ) : Prop :=
  ∀ Z, AuxNs6477 Z z 0 → ∃ y, A.AuxNs12 L.ρ (D + c * L.h) y ∧ L.S.AuxNs5071 Z w a y (c * L.ε) (100 * L.π) (c * L.μ₁)
structure AuxNs149 (z : 𝒜 → ℝ) (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ) : Prop where
  card : Fintype.card 𝒜 ≤ L.N
  aux_sym_7269 : ∀ α, L.x ≤ z α
  sum : ∑ q, (a q : ℝ) ≤ L.U
  ht : 2 * D ≤ L.top
  aux_sym_4293 : c ≤ L.U
def Base (z : ℝ) : Prop := ∀ (j : Fin n) (Z : Unit → auxDef_263), AuxNs6477 Z (fun _ => z) 0 → ∃ (y : A.M.F) (R : ℕ),
  A.AuxNs12 R (L.h / 2) y ∧ L.S.AuxNs5071 Z (fun _ _ : Unit => 1) (Pi.single ((), j) 1) y (L.ε / 2) (100 * L.π) (L.μ₁ / 2)
def aux_sym_199 (z : ℝ) : ℕ := ⌊Real.exp (z / 2)⌋₊
def aux_sym_10276 (x : ℝ) : ℕ → ℝ → Finset ℝ
  | 0, z => {z}
  | p + 1, z => open Classical in aux_sym_10276 x p (z / 2 + 3 * x) ∪ aux_sym_10276 x p (z - Real.log (aux_sym_199 z))
end aux_sym_1884

def aux_sym_3491 {R 𝒜 𝒜' σ σ' : Type} [Zero R] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) : σ ⊕ σ' → 𝒜 ⊕ 𝒜' → R
  | .inl α, .inl l => w α l
  | .inr α, .inr l => w' α l
  | _, _ => 0
def aux_sym_3343 {σ σ' : Type} {n : ℕ} (a : σ × Fin n → ℝ≥0) (a' : σ' × Fin n → ℝ≥0) : (σ ⊕ σ') × Fin n → ℝ≥0
  | (.inl α, j) => a (α, j)
  | (.inr α, j) => a' (α, j)
def nnrealFinsetCardDef {r n : ℕ} (T : Finset (Fin r)) (j : ℕ) (q : {I : Finset (Fin r) // I ⊆ T} × Fin n) : ℝ≥0 :=
  if q.1.1.card + (q.2 : ℕ) = j then 1 else 0
def finsetCardDef {r : ℕ} (x : ℝ) (I : Finset (Fin r)) : ℝ := 2 * x * ((r : ℝ) - I.card)

def AuxNs3463 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (S : AuxNs218 A n) (P : A.aux_sym_7730) {𝒜 σ 𝒜' σ' : Type} [Fintype 𝒜] [DecidableEq 𝒜]
  [Fintype σ] [DecidableEq σ] [Fintype 𝒜'] [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ'] (Z : 𝒜 → auxDef_263) (Z' : 𝒜' → auxDef_263)
  (w : σ → 𝒜 → A.AuxStruct4) (w' : σ' → 𝒜' → A.AuxStruct4) a a' (y y' : A.M.F) (e e' p t : ℝ), P ∈ S.W → (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) →
  S.AuxNs4076 P Z w a y e p → S.AuxNs4076 P Z' w' a' y' e' p → dist (A.auxDef_6224 P (y ⊞₂ y')) (A.auxDef_6224 P y ⊞₂ A.auxDef_6224 P y') ≤ t →
  S.AuxNs4076 P (Sum.elim Z Z') (aux_sym_3491 w w') (aux_sym_3343 a a') (y ⊞₂ y') (e + e' + t) p
def AuxNs182 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (L : aux_sym_1884 A n), L.AuxNs2514 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {𝒜' : Type} [Fintype 𝒜']
  [DecidableEq 𝒜'] (Z : 𝒜 → auxDef_263) (Z' : 𝒜' → auxDef_263) (φ : (𝒜 → ℤ) → 𝒜' → ℤ) (w : σ → 𝒜 → A.AuxStruct4) (w' : σ → 𝒜' → A.AuxStruct4)
  (a : σ × Fin n → ℝ≥0) (y : A.M.F) (g : aux_sym_4202) (k : ℝ≥0) (D e m : ℝ), 0 < k → A.AuxNs1526 y → A.D y ≤ k * D →
  L.S.AuxNs5071 Z w (k • a) y (k * e) (90 * L.π) m → L.S.AuxStruct302 Z L.π → (∀ α, Loc (Z α)) → aux_sym_10349 (auxDef_1178 g (aux_sym_387 φ Z)) Z' L.π →
  aux_sym_7624 φ w' w → Fintype.card 𝒜' ≤ L.N → ∑ q, (a q : ℝ) ≤ L.U →
  ∃ y', A.AuxNs12 L.ρ D y' ∧ L.S.AuxNs5071 Z' w' a y' (e + L.ε / 2) (100 * L.π) m
def AuxNs5493 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (L : aux_sym_1884 A n), L.AuxNs2514 → (∀ z, L.x ≤ z → L.Base z → ∀ j, L.Lift (fun _ : Unit => z) (fun _ _ : Unit => 1)
    (Pi.single ((), j) 1) 0 1) ∧ ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.AuxStruct4),
  ((∀ P, AuxNs6901 P w) → L.Lift z w 0 0 0) ∧ ∀ (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ), L.Lift z w a D c →
    (∀ D' c', D + c * L.h ≤ D' + (c' : ℕ) * L.h → c ≤ c' → L.Lift z w a D' c') ∧
    (∀ {τ : Type} [Fintype τ] (f : τ → σ), Function.Injective f → (∀ q, q.1 ∉ Set.range f → a q = 0) →
      L.Lift z (w ∘ f) (fun q => a (f q.1, q.2)) D c) ∧
    ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜 → 𝒜') (z' : 𝒜' → ℝ) (w' : σ → 𝒜' → A.AuxStruct4), Function.Injective f →
      z' ∘ f = z → (∀ α v, aux_sym_198 w' α v = aux_sym_198 w α (v ∘ f)) → L.Lift z' w' a D c
def AuxNs5013 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (L : aux_sym_1884 A n), L.AuxNs2514 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {𝒜' σ' : Type} [Fintype 𝒜']
  [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ'] (z : 𝒜 → ℝ) (z' : 𝒜' → ℝ) (w : σ → 𝒜 → A.AuxStruct4) (w' : σ' → 𝒜' → A.AuxStruct4) a a'
  (D D' : ℝ) (c c' : ℕ), 0 ≤ D → 0 ≤ D' → L.AuxNs149 (Sum.elim z z') (aux_sym_3343 a a') (D + D') (c + c') → L.Lift z w a D c →
  L.Lift z' w' a' D' c' → L.Lift (Sum.elim z z') (aux_sym_3491 w w') (aux_sym_3343 a a') (D + D') (c + c' + 1)
def nnrealDef_71 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (L : aux_sym_1884 A n), L.AuxNs2514 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (z z' : 𝒜 → ℝ) (w : σ → 𝒜 → A.AuxStruct4)
  (a : (σ ⊕ σ) × Fin n → ℝ≥0) (s : A.AuxStruct4) (D : ℝ) (c : ℕ), L.AuxNs149 (Sum.elim z z') a D c → (∀ α, z' α + 2 * L.x ≤ z α) →
  (∀ α, aux_sym_437 (fun j => a (.inl α, j)) fun j => a (.inr α, j)) → aux_sym_2211 s ≤ L.H → (∀ v : ℤ, |v| ≤ L.U ^ 13 → s ≠ v) →
  L.Lift (Sum.elim z z') (aux_sym_3491 w w) a D c →
  L.Lift (Sum.elim z z') (auxDef_653 Sum.inl Sum.inr (fun _ => s) (aux_sym_3491 w w)) a D (c + 1)
def distNnrealDef_2 : Prop := ∀ {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] (y z : X) (r e : ℝ), aux_sym_2804 z = r → dist y z ≤ e →
  0 < r → 2 * e ≤ r → dist ((2 : ℝ≥0)⁻¹ • y) z ≤ r - aux_sym_2804 y / 2 + e ^ 2 / r
def AuxNs4321 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (L : aux_sym_1884 A n), L.AuxNs2514 → ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (z z' : 𝒜 → ℝ) (w : 𝒜 → A.AuxStruct4) (j : Fin n)
  (u : ℕ) (D : ℝ) (c : ℕ), L.AuxNs149 (Sum.elim z z') (nnrealDef_161 j) D c → (∀ α, z' α + 2 * L.x ≤ z α) → 0 < u →
  Real.log u ≤ L.J → L.Lift (Sum.elim z z') (fun b => cond b (Sum.elim 0 w) (Sum.elim w 0)) (nnrealDef_161 j) D c →
  L.Lift (Sum.elim z z') (fun b => cond b (Sum.elim 0 w) (Sum.elim w fun l => u * w l)) (nnrealDef_161 j)
    (D + L.κ₁ * Real.log u) (c + 1)
def AuxNs3647 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (L : aux_sym_1884 A n), L.AuxNs2514 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {σ' : Type} [Fintype σ']
  [DecidableEq σ'] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.AuxStruct4) (w' : σ' → 𝒜 → A.AuxStruct4) (a : (σ ⊕ σ') × Fin n → ℝ≥0) (k : σ' → 𝒜 → ℤ)
  (D : ℝ) (c : ℕ), L.AuxNs149 z a D c → Fintype.card σ' ≤ L.U → (∀ α β, aux_sym_198 w α (k β) = 0) →
  (Matrix.of fun β β' => aux_sym_198 w' β (k β')).det ≠ 0 → aux_sym_4393 (Matrix.of fun β β' => aux_sym_198 w' β (k β')).det ≤ L.J ^ 2 →
  (∀ β l, |(k β l : ℝ)| * Real.exp (3 * L.x) ≤ Real.exp (z l)) → L.Lift z (Sum.elim w w') a D c →
  L.Lift z w (fun q => a (.inl q.1, q.2)) D (c + 1)
def AuxNs1976 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (L : aux_sym_1884 A n), L.AuxNs2514 → ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (z z₁ : 𝒜 → ℝ) (w : 𝒜 → A.AuxStruct4)
  (a : Unit × Fin n → ℝ≥0) (u : ℕ) (D : ℝ) (c : ℕ), L.AuxNs149 (Sum.elim z₁ fun α => z α - Real.log u) a D c → 0 < u →
  (∀ α, Real.log u + L.x ≤ z₁ α ∧ z₁ α + L.x ≤ z α) →
  L.Lift (Sum.elim z₁ fun α => z α - Real.log u) (fun _ => Sum.elim w fun l => u * w l) a D c →
  L.Lift z (fun _ => w) a D (c + 1)

section Generators
variable {A : AuxStruct6} {n : ℕ} (L : aux_sym_1884 A n) (G : matrix_card_aux A.F n (L.U ^ 13) L.H)
def aux_sym_1884.auxDef_12608 (z : ℝ) (j : Fin n) (D : ℝ) (c : ℕ) : Prop :=
  L.Lift (fun I => z + finsetCardDef L.x I) (fun _ : Unit => auxDef_10582 G.s ∅) (Pi.single ((), j) 1) D c
def aux_sym_1884.AuxNs4497 (p : ℕ) : Prop := 2 * 2 ^ G.r ≤ L.N ∧ 30 * (G.r + 1) ^ n * (p + 1) ^ n ≤ L.U
end Generators

def finsetCardDef_88 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (L : aux_sym_1884 A n), L.AuxNs2514 → ∀ (G : matrix_card_aux A.F n (L.U ^ 13) L.H), L.AuxNs4497 G 0 →
  ∀ (T : Finset (Fin G.r)) (j : ℕ) (z : ℝ), j < n → L.x ≤ z → (∀ c : ℕ, c ≤ T.card → L.Base (z + 2 * L.x * c)) →
  L.Lift (fun I : {I // I ⊆ T} => z + 2 * L.x * ((T.card : ℝ) - I.1.card)) (fun I I' : {I // I ⊆ T} => auxDef_10582 G.s I.1 I'.1)
    (nnrealFinsetCardDef T j) 0 (3 * (T.card + 1) ^ (j + 1) - 2)
def auxDef_3871 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (L : aux_sym_1884 A n), L.AuxNs2514 → ∀ (G : matrix_card_aux A.F n (L.U ^ 13) L.H), L.AuxNs4497 G 0 →
  ∀ (z : ℝ) (j : Fin n), L.H + 3 * L.x ≤ z → (∀ c : ℕ, c ≤ G.r → L.Base (z + 2 * L.x * c)) →
  L.auxDef_12608 G z j 0 (3 * (G.r + 1) ^ n)
def logDef_66 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (L : aux_sym_1884 A n), L.AuxNs2514 → ∀ (G : matrix_card_aux A.F n (L.U ^ 13) L.H), L.AuxNs4497 G 0 →
  ∀ (z : ℝ) (j : Fin n) (c c' : ℕ), 10 * L.x ≤ z → z ≤ 2 * L.J → c + c' + 5 ≤ L.U →
  L.auxDef_12608 G (z / 2 + 3 * L.x) j (((j : ℕ) + 1) * L.κ₁ * (z / 2 + 3 * L.x)) c →
  (∀ i : Fin n, (i : ℕ) + 1 = j → L.auxDef_12608 G (z - Real.log (aux_sym_1884.aux_sym_199 z)) i
    (((i : ℕ) + 1) * L.κ₁ * (z - Real.log (aux_sym_1884.aux_sym_199 z))) c') →
  L.auxDef_12608 G z j (((j : ℕ) + 1) * L.κ₁ * z) (c + c' + 5)
def auxDef_7092 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (L : aux_sym_1884 A n), L.AuxNs2514 → ∀ (G : matrix_card_aux A.F n (L.U ^ 13) L.H) (p : ℕ), L.AuxNs4497 G p →
  ∀ (z : ℝ) (j : Fin n), 2 ^ p * (L.H + 10 * L.x) ≤ z → z ≤ 2 * L.J →
  (∀ z' ∈ aux_sym_1884.aux_sym_10276 L.x p z, ∀ c : ℕ, c ≤ G.r → L.Base (z' + 2 * L.x * c)) → L.auxDef_12608 G z j (((j : ℕ) + 1) * L.κ₁ * z) L.U
def cardDef_152 : Prop := ∀ (x : ℝ) (p : ℕ) (z : ℝ), 1 ≤ x → 0 ≤ z → (aux_sym_1884.aux_sym_10276 x p z).card ≤ 2 ^ p ∧
  ∀ z' ∈ aux_sym_1884.aux_sym_10276 x p z, z / 2 ^ p ≤ z' ∧ z' ≤ z / 2 ^ p + 6 * x

end aux_sym_5167.aux_sym_10058.AuxNs4887
