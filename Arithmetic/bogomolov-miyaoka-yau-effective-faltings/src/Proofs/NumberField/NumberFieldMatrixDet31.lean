import Proofs.NumberField.NumberFieldMatrixDetDefs3
import Proofs.NumberField.NumberFieldFinrankZmod
import Proofs.NumberField.NumberFieldMatrixDet28

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_388
open aux_sym_5167.E (auxDef_263 AuxNs6477 aux_sym_10349 auxDef_1178 zmodDef_125)
open aux_sym_5167.E.AuxStruct286 (aux_sym_387)

def aux_sym_388.aux_sym_3699 {σ : Type} {n : ℕ} (o : σ → ℕ) (q : σ × Fin n) : ℝ≥0 := if (q.2 : ℕ) + 1 = o q.1 then 1 else 0

namespace aux_sym_1884
variable {A : AuxStruct6} {n : ℕ} (L : aux_sym_1884 A n)
structure AuxNs220 : Prop where
  aux_sym_9825 : 100 ≤ L.U ∧ 0 < n ∧ 10 * n ≤ L.U
  lam : (L.U : ℝ) ^ 30 ≤ L.S.lam ∧ (L.S.lam : ℝ) ^ 2 / 3 ≤ L.S.κ ∧ L.S.κ ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2
  low : L.U ^ 15 * L.ρ ≤ L.S.aux_sym_4644 ∧ (L.U : ℝ) ^ 16 * L.top ≤ L.S.aux_sym_9049 ∧ L.S.aux_sym_79 ≤ 1 ∧ 2 * L.U ^ 13 < L.S.pmin
  aux_sym_2476 : (L.U : ℝ) ^ 60 * (L.S.c₀ * (L.S.aux_sym_4644 : ℝ) ^ 3) ≤ L.J
  aux_sym_5341 : (L.U : ℝ) ^ 15 * L.S.aux_sym_5341 ≤ L.μ₁ ∧ 40 * L.S.aux_sym_4644 * ((L.U : ℝ) ^ 14 * L.top) / L.S.η ≤ L.μ₁ ∧
    (L.U : ℝ) ^ 15 * L.J ^ 2 ≤ L.μ₁ ∧ (L.U : ℝ) ^ 2 * L.μ₁ < L.S.card
  aux_sym_10912 : 0 < L.π ∧ L.π ≤ 1 / 1000 ∧ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.aux_sym_8911 - L.x) ≤ L.π ∧ 0 ≤ L.S.aux_sym_8911 ∧ 1 ≤ L.N ∧
    ∀ p, 0 ≤ p → p ≤ 300 * L.π → L.U * L.N * L.S.aux_sym_2300 p ≤ L.ε / 10
  size : (L.U : ℝ) ^ 36 * (L.H + L.x) ≤ L.J ∧ aux_sym_9469 A.F ≤ L.J ∧ 1 ≤ L.H ∧ L.U ≤ L.x
  aux_sym_8652 : ZmodDistLogStruct3 A L.S.c₀ ∧ aux_sym_5225 A.F ≤ L.H ∧ (L.U : ℝ) ^ 50 * L.top ≤ L.S.aux_sym_9049 ∧ L.S.η ≤ 1
  aux : ∃ 𝒬 : Finset Nat.Primes, (∀ q ∈ 𝒬, 2 * L.U ^ 13 < (q : ℕ) ∧ Real.log (q : ℕ) ≤ L.x) ∧ A.dim * L.μ₁ < 𝒬.card
def aux_sym_7170 : ℝ := (L.S.lam : ℝ) ^ 2 * L.J / L.U
variable {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
def aux_sym_6479 (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.AuxStruct4) (o : σ → ℕ) (D : ℝ) (c : ℕ) : Prop :=
  L.Lift z w (aux_sym_3699 o) (L.S.κ * D + c * L.aux_sym_7170) c
structure AuxNs1240 (z : 𝒜 → ℝ) (o : σ → ℕ) (D : ℝ) (c : ℕ) : Prop where
  card : Fintype.card 𝒜 + 1 ≤ L.N
  aux_sym_7269 : ∀ α, L.x ≤ z α
  order : ∀ α, o α ≤ n
  sum : ∑ α, o α + n ≤ L.U
  ht : 4 * |D| ≤ L.U * L.J
  aux_sym_4293 : c + 10 ≤ L.U
def aux_sym_9908 {B : Type} [Fintype B] (Z : 𝒜 → auxDef_263) (w : σ → 𝒜 → A.AuxStruct4) (top bot : B → σ) (Y : ℝ) (g : ℤ → aux_sym_4202) : Prop :=
  ∀ N : ℤ, |(N : ℝ)| ≤ Real.exp Y → ∃ φ, aux_sym_10349 (auxDef_1178 (g N) Z) (aux_sym_387 φ Z) L.π ∧ aux_sym_7624 φ w (auxDef_653 top bot (fun _ => N) w)
def AuxNs3684 {B : Type} [Fintype B] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.AuxStruct4) (top bot : B → σ) (Y : ℝ) : Prop :=
  ∀ Z, AuxNs6477 Z z 0 → ∃ g, L.aux_sym_9908 Z w top bot Y g
def auxDef_9020 (z : ℝ) (c : ℕ) : Prop := ∀ j ≤ n, L.aux_sym_6479 (fun _ : Unit => z) (fun _ _ : Unit => 1) (fun _ => j) (j * z) c
end aux_sym_1884

namespace aux_sym_388
def aux_sym_6449 {σ B : Type} (top bot : B → σ) (o : σ → ℕ) : Prop :=
  Function.Injective (Sum.elim top bot) ∧ ∀ β, o (bot β) = o (top β) - 1
def finsetCardDef_61 {σ B : Type} [Fintype B] (top : B → σ) (o : σ → ℕ) : ℕ := (Finset.univ.filter fun β => o (top β) ≠ 0).card
def auxDef_2502 {R 𝒜 σ : Type} [Mul R] (u : σ → R) (w : σ → 𝒜 → R) : σ → 𝒜 → R := fun α l => u α * w α l
def aux_sym_6678 {r : ℕ} (z ℓ : ℝ) (I : Finset (Fin r)) : ℝ := z - ℓ * I.card
structure aux_decl_392 (F : Type) [Field F] [NumberField F] (n : ℕ) where
  r : ℕ
  card : 2 ^ r ≤ 8 * Module.finrank ℚ F
  mon : Finset (Fin r) → 𝓞 F
  x : ℝ
  one : mon ∅ = 1
  flat : ∀ I, auxDef_11231 n (mon I)
  le : (∀ I, aux_sym_2211 (mon I) ≤ x) ∧ 3 * x ≤ numberFieldFinrankLogDef_47 n F
  fld_2961 : ∀ (y : 𝓞 F) (z : ℝ), auxDef_11231 n y → aux_sym_2211 y ≤ z → 2 * x ≤ z → ∃ c : Finset (Fin r) → ℤ,
    y = ∑ I, (c I : 𝓞 F) * mon I ∧ (y = 0 → c = 0) ∧ ∀ I, |(c I : ℝ)| ≤ Real.exp (z + aux_sym_5225 F - x)
def AuxNs2989 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), 0 < n → Nonempty (aux_decl_392 F n)

def AuxNs182 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (L : aux_sym_1884 A n), L.AuxNs220 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {𝒜' : Type} [Fintype 𝒜']
  [DecidableEq 𝒜'] (Z : 𝒜 → auxDef_263) (Z' : 𝒜' → auxDef_263) (φ : (𝒜 → ℤ) → 𝒜' → ℤ) (w : σ → 𝒜 → A.AuxStruct4) (w' : σ → 𝒜' → A.AuxStruct4)
  (a : σ × Fin n → ℝ≥0) (y : A.M.F) (g : aux_sym_4202) (k : ℝ≥0) (D e m : ℝ), 0 < k → A.AuxNs1526 y → A.D y ≤ k * D →
  L.S.AuxNs5071 Z w (k • a) y (k * e) (90 * L.π) m → L.S.AuxStruct302 Z L.π → (∀ α, Loc (Z α)) → aux_sym_10349 (auxDef_1178 g (aux_sym_387 φ Z)) Z' L.π →
  aux_sym_7624 φ w' w → Fintype.card 𝒜' ≤ L.N → ∑ q, (a q : ℝ) ≤ L.U →
  ∃ y', A.AuxNs12 L.ρ D y' ∧ L.S.AuxNs5071 Z' w' a y' (e + L.ε / 2) (100 * L.π) m
def AuxNs5493 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (L : aux_sym_1884 A n), L.AuxNs220 → (∀ z, L.x ≤ z → L.Base z → ∀ j, L.Lift (fun _ : Unit => z) (fun _ _ : Unit => 1)
    (Pi.single ((), j) 1) 0 1) ∧ ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.AuxStruct4),
  ((∀ P, AuxNs6901 P w) → L.Lift z w 0 0 0) ∧ ∀ (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ), L.Lift z w a D c →
    (∀ D' c', D + c * L.h ≤ D' + (c' : ℕ) * L.h → c ≤ c' → L.Lift z w a D' c') ∧
    (∀ {τ : Type} [Fintype τ] (f : τ → σ), Function.Injective f → (∀ q, q.1 ∉ Set.range f → a q = 0) →
      L.Lift z (w ∘ f) (fun q => a (f q.1, q.2)) D c) ∧
    ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜 → 𝒜') (z' : 𝒜' → ℝ) (w' : σ → 𝒜' → A.AuxStruct4), Function.Injective f →
      z' ∘ f = z → (∀ α v, aux_sym_198 w' α v = aux_sym_198 w α (v ∘ f)) → L.Lift z' w' a D c
def AuxNs5013 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (L : aux_sym_1884 A n), L.AuxNs220 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {𝒜' σ' : Type} [Fintype 𝒜']
  [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ'] (z : 𝒜 → ℝ) (z' : 𝒜' → ℝ) (w : σ → 𝒜 → A.AuxStruct4) (w' : σ' → 𝒜' → A.AuxStruct4) a a'
  (D D' : ℝ) (c c' : ℕ), 0 ≤ D → 0 ≤ D' → L.AuxNs149 (Sum.elim z z') (aux_sym_3343 a a') (D + D') (c + c') → L.Lift z w a D c →
  L.Lift z' w' a' D' c' → L.Lift (Sum.elim z z') (aux_sym_3491 w w') (aux_sym_3343 a a') (D + D') (c + c' + 1)
def AuxNs4321 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (L : aux_sym_1884 A n), L.AuxNs220 → ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (z z' : 𝒜 → ℝ) (w : 𝒜 → A.AuxStruct4) (j : Fin n)
  (u : ℕ) (D : ℝ) (c : ℕ), L.AuxNs149 (Sum.elim z z') (nnrealDef_161 j) D c → (∀ α, z' α + 2 * L.x ≤ z α) → 0 < u →
  Real.log u ≤ L.J → L.Lift (Sum.elim z z') (fun b => cond b (Sum.elim 0 w) (Sum.elim w 0)) (nnrealDef_161 j) D c →
  L.Lift (Sum.elim z z') (fun b => cond b (Sum.elim 0 w) (Sum.elim w fun l => u * w l)) (nnrealDef_161 j)
    (D + L.κ₁ * Real.log u) (c + 1)
def AuxNs3647 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (L : aux_sym_1884 A n), L.AuxNs220 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {σ' : Type} [Fintype σ']
  [DecidableEq σ'] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.AuxStruct4) (w' : σ' → 𝒜 → A.AuxStruct4) (a : (σ ⊕ σ') × Fin n → ℝ≥0) (k : σ' → 𝒜 → ℤ)
  (D : ℝ) (c : ℕ), L.AuxNs149 z a D c → Fintype.card σ' ≤ L.U → (∀ α β, aux_sym_198 w α (k β) = 0) →
  (Matrix.of fun β β' => aux_sym_198 w' β (k β')).det ≠ 0 → aux_sym_4393 (Matrix.of fun β β' => aux_sym_198 w' β (k β')).det ≤ L.J ^ 2 →
  (∀ β l, |(k β l : ℝ)| * Real.exp (3 * L.x) ≤ Real.exp (z l)) → L.Lift z (Sum.elim w w') a D c →
  L.Lift z w (fun q => a (.inl q.1, q.2)) D (c + 1)
def AuxNs1976 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (L : aux_sym_1884 A n), L.AuxNs220 → ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (z z₁ : 𝒜 → ℝ) (w : 𝒜 → A.AuxStruct4)
  (a : Unit × Fin n → ℝ≥0) (u : ℕ) (D : ℝ) (c : ℕ), L.AuxNs149 (Sum.elim z₁ fun α => z α - Real.log u) a D c → 0 < u →
  (∀ α, Real.log u + L.x ≤ z₁ α ∧ z₁ α + L.x ≤ z α) →
  L.Lift (Sum.elim z₁ fun α => z α - Real.log u) (fun _ => Sum.elim w fun l => u * w l) a D c →
  L.Lift z (fun _ => w) a D (c + 1)

structure aux_decl_857 {A : AuxStruct6} {n : ℕ} (S : AuxNs218 A n) (P : A.aux_sym_7730) {𝒜 σ B : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    [DecidableEq σ] [Fintype B] (w : σ → 𝒜 → A.AuxStruct4) (E : aux_sym_7357 A n P 𝒜) (top bot : B → σ) (o : σ → ℕ)
    (z : A.AuxStruct4 → (A.aux_sym_81 P).M.F) : Prop where
  gram : ∀ s, IsUnit (P.2 s) → aux_sym_6129 (z s) (z 0) = aux_sym_1573 S (aux_sym_3699 o) 0 ^ 2 - finsetCardDef_61 top o * S.κ
  aux_sym_5632 : ∀ (k Q : ℕ) (N : Fin k → ℤ) (u : Fin k → (A.aux_sym_81 P).M.F) (s : A.AuxStruct4) (t : AuxNs265 P.1), IsUnit (Q : AuxNs265 P.1) →
    Q * t = P.2 s → Function.Injective (fun v => (N v : ZMod P.1)) → (∀ v, IsUnit (t - (N v : AuxNs265 P.1))) →
    ∑ v, aux_sym_1573 S (aux_sym_3699 o) 0 * (aux_sym_1573 S (aux_sym_3699 o) 0 - dist (u v) (z (N v * Q))) - finsetCardDef_61 top o * S.κ ≤
      aux_sym_6129 (aux_decl_254 P.1 (fun v => algHomZmodDef_7 (N v : ZMod P.1)) u (auxDef_5373 t)) (z s)
  fibre : ∀ (k Q : ℕ) (N : Fin (k + 2) → ℤ) (c : Fin (k + 2) → ℝ≥0) (s : A.AuxStruct4) (t : AuxNs265 P.1), IsUnit (Q : AuxNs265 P.1) →
    Q * t = P.2 s → Function.Injective (fun v => (N v : ZMod P.1)) → (∀ v, IsUnit (t - (N v : AuxNs265 P.1))) → c 0 = 1 →
    c 1 = 1 → (∀ v, c v ≤ 1) → dist (aux_decl_254 P.1 (fun v => algHomZmodDef_7 (N v : ZMod P.1)) (fun v => c v • z (N v * Q)) (auxDef_5373 t))
      ((∑ v, c v) • z s) ≤ √(2 * (finsetCardDef_61 top o * S.κ))
def auxDef_5537 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (S : AuxNs218 A n) (P : A.aux_sym_7730) {𝒜 σ B : Type} [Fintype 𝒜] [DecidableEq 𝒜]
  [Fintype σ] [DecidableEq σ] [Fintype B] (w : σ → 𝒜 → A.AuxStruct4) (E : aux_sym_7357 A n P 𝒜) (top bot : B → σ) (o : σ → ℕ), P ∈ S.W →
  AuxNs6901 P w → AuxNs2909 (fun ω α => E α ω) → aux_sym_6449 top bot o → (∀ α, o α ≤ n) →
  aux_decl_857 S P w E top bot o fun t => S.aux_sym_283 (auxDef_653 top bot (fun _ => t) w) (aux_sym_3699 o) P E
def sumDef_146 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (S : AuxNs218 A n) {σ : Type} [Fintype σ] [DecidableEq σ] (o : σ → ℕ),
  (∀ α, o α ≤ n) → aux_sym_1573 S (aux_sym_3699 o) 0 ^ 2 = (∑ α, o α : ℕ) * S.κ ∧ ∑ q, (aux_sym_3699 (n := n) o q : ℝ) ≤ (∑ α, o α : ℕ) ∧
  (∀ α l, aux_sym_5807 (fun j : Fin n => aux_sym_3699 o (α, j)) l = if l < o α then 1 else 0) ∧
  (∀ o' : σ → ℕ, (∀ α, o' α ≤ n) → aux_decl_973 S (fun q => aux_sym_3699 o q) (fun q => aux_sym_3699 o' q) = (∑ α, min (o α) (o' α) : ℕ) * S.κ) ∧
  ∀ {B : Type} [Fintype B] (top bot : B → σ), aux_sym_6449 top bot o →
    (∀ β, aux_sym_437 (fun j : Fin n => aux_sym_3699 o (top β, j)) fun j => aux_sym_3699 o (bot β, j)) ∧
    ∑ β, (aux_sym_127 n S.κ (fun j => aux_sym_3699 o (top β, j)) - aux_sym_127 n S.κ fun j => aux_sym_3699 o (bot β, j)) = finsetCardDef_61 top o * S.κ
def matrixDetDef_23 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (S : AuxNs218 A n) (P : A.aux_sym_7730) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
  [DecidableEq σ] (w : σ → 𝒜 → A.AuxStruct4) (E : aux_sym_7357 A n P 𝒜) (o : σ → ℕ) (g : Matrix σ σ A.AuxStruct4), P ∈ S.W → AuxNs6901 P w →
  AuxNs2909 (fun ω α => E α ω) → (∀ α, o α ≤ n) → IsUnit (P.2 g.det) → (∀ α β, g α β ≠ 0 → o α ≤ o β) →
  AuxNs6901 P (g * Matrix.of w) ∧ S.aux_sym_283 (g * Matrix.of w) (aux_sym_3699 o) P E = S.aux_sym_283 w (aux_sym_3699 o) P E
def auxDef_13426 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (S : AuxNs218 A n) (P : A.aux_sym_7730) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
  [DecidableEq σ] (Z : 𝒜 → auxDef_263) (w : σ → 𝒜 → A.AuxStruct4) (o : σ → ℕ) (y : A.M.F) (e p : ℝ), P ∈ S.W → (∀ α, o α ≤ n) →
  (∀ u : σ → A.AuxStruct4, (∀ α, IsUnit (P.2 (u α))) →
    (S.AuxNs4076 P Z (auxDef_2502 u w) (aux_sym_3699 o) y e p ↔ S.AuxNs4076 P Z w (aux_sym_3699 o) y e p)) ∧
  ∀ (α γ : σ) (N v M : ℤ), α ≠ γ → o γ ≤ o α → N * v = M → IsUnit (M : AuxNs265 P.1) →
    S.AuxNs4076 P Z (auxDef_653 (fun _ : Unit => α) (fun _ => γ) (fun _ => N) w) (aux_sym_3699 o) y e p →
    S.AuxNs4076 P Z (auxDef_653 (fun _ : Unit => γ) (fun _ => α) (fun _ => v) (auxDef_2502 (Function.update 1 γ M) w))
      (aux_sym_3699 (o ∘ Equiv.swap α γ)) y e p

def AuxNs1654 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (L : aux_sym_1884 A n), L.AuxNs220 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {𝒜' σ' B : Type} [Fintype 𝒜']
  [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ'] [Fintype B] (z : 𝒜 → ℝ) (z' : 𝒜' → ℝ) (w : σ → 𝒜 → A.AuxStruct4) (w' : σ' → 𝒜' → A.AuxStruct4)
  (top : B → σ) (bot : B → σ') (Y : ℝ), Fintype.card 𝒜 + Fintype.card 𝒜' ≤ L.N →
  (∀ N : ℤ, |(N : ℝ)| ≤ Real.exp Y → ∀ b, ∃ F : 𝒜 → ℤ, (∀ l, |(F l : ℝ)| * Real.exp (z' b + 2 * L.x) ≤ Real.exp (z l)) ∧
    ∀ α, aux_sym_198 w α F = ∑ β, if top β = α then N * w' (bot β) b else 0) →
  L.AuxNs3684 (Sum.elim z z') (aux_sym_3491 w w') (Sum.inl ∘ top) (Sum.inr ∘ bot) Y
def nnrealSumDef_21 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (L : aux_sym_1884 A n), L.AuxNs220 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B]
  (Z : 𝒜 → auxDef_263) (w : σ → 𝒜 → A.AuxStruct4) (o : σ → ℕ) (top bot : B → σ) (y : A.M.F) (g : Fin (L.U ^ 13) → aux_sym_4202) (c : ℕ)
  (m : ℝ), (∀ α, o α ≤ n) → ∑ α, o α ≤ L.U → aux_sym_6449 top bot o → A.AuxNs12 L.ρ L.top y → L.S.AuxNs6603 m (fun P => AuxNs6901 P w ∧
    ∀ v : Fin (L.U ^ 13), L.S.AuxNs4076 P Z (auxDef_653 top bot (fun _ => (-((v : ℕ) + 1) : ℤ)) w) (aux_sym_3699 o) (g v • y) (c * L.ε)
      (95 * L.π)) →
  ∃ C : A.AuxStruct209 (L.U ^ 13) L.ρ (L.U ^ 13) (fun v => -((v : ℕ) + 1)) fun v => g v • y, ∀ s : A.AuxStruct4, aux_sym_2211 s ≤ 2 * L.J →
    (∀ v : ℕ, v < L.U ^ 13 → s ≠ (-(v + 1) : ℤ)) → A.AuxNs12 (L.U ^ 13 * L.ρ) ((L.U : ℝ) ^ 45 * L.top) (C.aux_sym_347 s) ∧
      L.S.AuxNs5071 Z (auxDef_653 top bot (fun _ => s) w) (((L.U ^ 13 : ℕ) : ℝ≥0) • aux_sym_3699 o) (C.aux_sym_347 s)
        ((L.U : ℝ) ^ 13 * (c * L.ε + L.ε / 2)) (95 * L.π) (m + L.μ₁ / 2)
def AuxNs5797 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (L : aux_sym_1884 A n), L.AuxNs220 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {B ι : Type} [Fintype B]
  [Fintype ι] (Z : 𝒜 → auxDef_263) (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.AuxStruct4) (o : σ → ℕ) (top bot : B → σ) (y y' : A.M.F) (g : ℤ → aux_sym_4202)
  (t : ι → ℤ) (s : A.AuxStruct4) (Y : ℝ) (c : ℕ), AuxNs6477 Z z 0 → L.AuxNs1240 z o 0 0 → c ≤ L.U → aux_sym_6449 top bot o →
  A.AuxNs12 L.ρ L.top y →
  L.S.AuxNs5071 Z w (aux_sym_3699 o) y (c * L.ε) (100 * L.π) (c * L.μ₁) → L.aux_sym_9908 Z w top bot Y g → Y ≤ 2 * L.J →
  Fintype.card ι ≤ L.U ^ 13 → (∀ i, t i ∣ ((L.U ^ 13).factorial : ℤ) ∧ |(t i : ℝ)| * (L.U : ℝ) ^ 13 ≤ Real.exp Y) →
  A.AuxNs12 L.ρ ((L.U : ℝ) ^ 32 * L.top) y' → aux_sym_2804 y'.aux_sym_2728 ≤ L.U * L.S.lam → s ≠ 0 → aux_sym_2211 s ≤ 2 * L.J →
  ∃ q : Nat.Primes, 2 * L.U ^ 13 < (q : ℕ) ∧ Real.log (q : ℕ) ≤ L.x ∧ IsCoprime s ((q : ℕ) : A.AuxStruct4) ∧ ∀ m : ℕ, 0 < m →
    (A.aux_sym_68 q).b y' ((A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • y)) ≤ m * (aux_sym_6129 y.aux_sym_2728 y'.aux_sym_2728 + (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3) ∧
    ∀ i, |(t i : ℝ)| * ((q : ℕ) : ℝ) ^ m ≤ Real.exp Y →
      dist ((A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • y)) ((A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • g (t i * (q : ℕ) ^ m) • y)) ≤ m * (5 * (L.U * L.ε))
def distLogNnrealDef : Prop := ∀ {A : AuxStruct6} (q : Nat.Primes) {ι : Type} [Fintype ι] (y y' h : A.M.F) (u : ι → A.M.F) (g : ι → aux_sym_4202)
  (c : ι → ℝ≥0) (m : ℕ) (G r δ a b : ℝ), A.logDef_120 q ((A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • y)) h ≤
    ∑ i, A.logDef_120 q ((A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • y)) (u i) + G → aux_sym_2804 y.aux_sym_2728 = r → (∀ i, dist (u i) (c i • g i • y) ≤ a) →
  (∀ i, dist ((A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • y)) ((A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • g i • y)) ≤ m * δ) →
  dist h ((∑ i, c i) • y') ≤ (∑ i, c i : ℝ≥0) * δ → (A.aux_sym_68 q).b y' ((A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • y)) ≤ m * b →
  A.D h ≤ ∑ i, A.D (u i) + G + m * Real.log (q : ℕ) * ((∑ i, c i : ℝ≥0) * (b - r ^ 2 + 2 * δ * r) + Fintype.card ι * a * r)
def AuxNs4601 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (L : aux_sym_1884 A n), L.AuxNs220 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B]
  (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.AuxStruct4) (o : σ → ℕ) (top bot : B → σ) (s : A.AuxStruct4) (Y D : ℝ) (c : ℕ), L.AuxNs1240 z o D c → aux_sym_6449 top bot o →
  L.AuxNs3684 z w top bot Y → aux_sym_2211 s + 2 * L.x ≤ Y → Y ≤ 2 * L.J → (∀ v : ℤ, |v| ≤ L.U ^ 13 → s ≠ v) → L.aux_sym_6479 z w o D c →
  L.aux_sym_6479 z (auxDef_653 top bot (fun _ => s) w) o D (c + 1)
def AuxNs3618 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (L : aux_sym_1884 A n), L.AuxNs220 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.AuxStruct4) (o : σ → ℕ) (α γ : σ) (Y D : ℝ) (c : ℕ), L.AuxNs1240 z o D (c - 5) → o γ + 1 = o α →
  L.AuxNs3684 z w (fun _ : Unit => α) (fun _ => γ) Y → (L.U : ℝ) ^ 15 * L.x ≤ Y → Y ≤ 2 * L.J → L.aux_sym_6479 z w o D c →
  L.aux_sym_6479 z w (o ∘ Equiv.swap α γ) (D - Y) (c + 1)

def matrixDetCardDef_6 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (L : aux_sym_1884 A n), L.AuxNs220 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (z : 𝒜 → ℝ)
  (w : σ → 𝒜 → A.AuxStruct4) (o : σ → ℕ) (D : ℝ) (c : ℕ), ((∀ P, AuxNs6901 P w) → L.aux_sym_6479 z w 0 0 0) ∧ (L.aux_sym_6479 z w o D c →
    (∀ D' c', D ≤ D' → c ≤ c' → L.aux_sym_6479 z w o D' c') ∧ L.aux_sym_6479 z w o (D - (L.U : ℝ) ^ 30 * L.x) (c + 1) ∧
    (∀ g : Matrix σ σ A.AuxStruct4, (∀ α, o α ≤ n) → g.det ≠ 0 → aux_sym_4393 g.det ≤ L.J → (∀ α β, g α β ≠ 0 → o α ≤ o β) →
      (∀ α, L.x ≤ z α) → Fintype.card 𝒜 ≤ L.N → L.aux_sym_6479 z (g * Matrix.of w) o D (c + 1)) ∧
    (∀ {τ : Type} [Fintype τ] [DecidableEq τ] (f : τ → σ), Function.Injective f → (∀ α, α ∉ Set.range f → o α = 0) →
      L.aux_sym_6479 z (w ∘ f) (o ∘ f) D c) ∧
    (∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜' → 𝒜) (w' : σ → 𝒜' → A.AuxStruct4), Function.Injective f →
      (∀ α v, aux_sym_198 w α v = aux_sym_198 w' α (v ∘ f)) → (∀ α, L.x ≤ z α) → Fintype.card 𝒜 ≤ L.N → (∀ α, o α ≤ n) →
      ∑ α, o α ≤ L.U → L.aux_sym_6479 (z ∘ f) w' o D (c + 1)) ∧
    ∀ {𝒜' σ' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ'] (z' : 𝒜' → ℝ) (w' : σ' → 𝒜' → A.AuxStruct4) o' D' c',
      L.AuxNs149 (Sum.elim z z') (aux_sym_3699 (Sum.elim o o')) (L.S.κ * (D + D') + (c + c' + 1 : ℕ) * L.aux_sym_7170) (c + c') →
      L.aux_sym_6479 z' w' o' D' c' → L.aux_sym_6479 (Sum.elim z z') (aux_sym_3491 w w') (Sum.elim o o') (D + D') (c + c' + 2))
def expCardSumDef : Prop := ∀ {A : AuxStruct6} {n : ℕ} (L : aux_sym_1884 A n), L.AuxNs220 → L.Base (3 * L.x) → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.AuxStruct4) (o : σ → ℕ) (α : σ) (δ : A.AuxStruct4) (Y D : ℝ) (c : ℕ), L.AuxNs1240 z o D c → Fintype.card 𝒜 + 2 ≤ L.N →
  ∑ β, o β + 2 * n ≤ L.U → o α ≠ 0 → δ ≠ 0 → aux_sym_2211 δ ≤ L.J → (L.U : ℝ) ^ 15 * L.x ≤ Y → Y ≤ 2 * L.J →
  (∀ N : ℤ, |(N : ℝ)| ≤ Real.exp Y → ∃ F : 𝒜 → ℤ, (∀ l, |(F l : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (z l)) ∧
    ∀ β, aux_sym_198 w β F = if α = β then N * δ else 0) →
  L.aux_sym_6479 z w o D c → L.aux_sym_6479 z w (Function.update o α (o α - 1)) (D - Y) (c + 7)
def logDef_121 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (L : aux_sym_1884 A n), L.AuxNs220 → ∀ (z : ℝ) (j : Fin n) (c c' : ℕ), 2 ≤ L.N → 10 * L.x ≤ z → z ≤ 2 * L.J →
  c + c' + 5 ≤ L.U → L.Lift (fun _ : Unit => z / 2 + 3 * L.x) (fun _ _ : Unit => 1) (Pi.single ((), j) 1)
    (((j : ℕ) + 1) * L.κ₁ * (z / 2 + 3 * L.x)) c →
  (∀ i : Fin n, (i : ℕ) + 1 = j → L.Lift (fun _ : Unit => z - Real.log (aux_sym_1884.aux_sym_199 z)) (fun _ _ : Unit => 1)
    (Pi.single ((), i) 1) (((i : ℕ) + 1) * L.κ₁ * (z - Real.log (aux_sym_1884.aux_sym_199 z))) c') →
  L.Lift (fun _ : Unit => z) (fun _ _ : Unit => 1) (Pi.single ((), j) 1) (((j : ℕ) + 1) * L.κ₁ * z) (c + c' + 5)
def auxDef_12221 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (L : aux_sym_1884 A n), L.AuxNs220 → ∀ (p : ℕ) (z : ℝ), 2 ≤ L.N → 6 * n * (p + 1) ^ n ≤ L.U → 2 ^ p * (10 * L.x) ≤ z →
  z ≤ 2 * L.J → (∀ z' ∈ aux_sym_1884.aux_sym_10276 L.x p z, L.Base z') → L.auxDef_9020 z (6 * n * (p + 1) ^ n)

structure AuxNs1035 {A : AuxStruct6} {n : ℕ} (L : aux_sym_1884 A n) {H T : ℝ} (G : NumberFieldExpStruct A.F n (L.U ^ 13) H T) (c₀ : ℕ) : Prop where
  size : 4 * H ≤ L.J ∧ 0 ≤ T ∧ 8 * T ≤ L.J
  count : 2 * 2 ^ G.r + 2 ≤ L.N ∧ 100 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n ≤ L.U
  base : L.Base (3 * L.x) ∧ ∀ i ≤ G.r, L.auxDef_9020 (L.J - (G.ℓ + 4 * L.x) * i) c₀
def finsetCardSumDef_17 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (L : aux_sym_1884 A n), L.AuxNs220 → ∀ {H T : ℝ} (G : NumberFieldExpStruct A.F n (L.U ^ 13) H T) (c₀ : ℕ), AuxNs1035 L G c₀ →
  ∀ (S : Finset (Fin G.r)) (i j : ℕ), i + S.card ≤ G.r → j ≤ n →
  L.aux_sym_6479 (fun I : {I // I ⊆ S} => aux_sym_6678 (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I.1)
    (fun I I' : {I // I ⊆ S} => auxDef_10582 G.s I.1 I'.1) (fun I => j - I.1.card)
    (∑ I : {I // I ⊆ S}, (j - I.1.card : ℕ) * aux_sym_6678 (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I.1)
    ((c₀ + 3) * (S.card + 1) ^ j - 3)
section Flag
variable {F : Type} [Field F] [NumberField F] {r m : ℕ} {s : Fin r → 𝓞 F} {ℓ H T : ℝ} (Φ : NumberFieldMatrixDetStruct s m ℓ H T)
abbrev auxDef_5947 : Type := {I : finsetCardDef_41 m r // Φ.cut ≤ Φ.rank I}
def auxDef_5909 (I : auxDef_5947 Φ) (J : Finset (Fin r)) : 𝓞 F := ∑ I', Φ.g I.1 I' * auxDef_10582 s I'.1 J
def cardDef_101 (I : auxDef_5947 Φ) : ℕ := m - I.1.1.card
def finsetSumDef_60 (z : Finset (Fin r) → ℝ) : ℝ := ∑ I : auxDef_5947 Φ, (cardDef_101 Φ I : ℝ) * z I.1.1
end Flag
def auxDef_11341 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (L : aux_sym_1884 A n), L.AuxNs220 → ∀ {H T : ℝ} (G : NumberFieldExpStruct A.F n (L.U ^ 13) H T) (c₀ : ℕ), AuxNs1035 L G c₀ →
  ∀ (j : ℕ) (hj : j < n), L.aux_sym_6479 (aux_sym_6678 L.J (G.ℓ + 4 * L.x))
    (Sum.elim (fun _ : Unit => auxDef_10582 G.s ∅) (auxDef_5909 (G.flag j hj))) (Sum.elim (fun _ => j + 1) (cardDef_101 (G.flag j hj)))
    ((j + 1) * L.J + finsetSumDef_60 (G.flag j hj) (aux_sym_6678 L.J (G.ℓ + 4 * L.x))) (12 * n * (c₀ + 1) * (G.r + 1) ^ n)
def cardDef_84 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (L : aux_sym_1884 A n), L.AuxNs220 → ∀ {H T : ℝ} (G : NumberFieldExpStruct A.F n (L.U ^ 13) H T) (c₀ : ℕ), AuxNs1035 L G c₀ →
  ∀ (j : ℕ) (hj : j < n) {C : Type} [Fintype C] [DecidableEq C] (ω : C → A.AuxStruct4) (z : C → ℝ) (o c : ℕ) (D : ℝ),
  2 ^ G.r + Fintype.card C + 2 ≤ L.N → (∀ b, L.x ≤ z b) → o ≤ n → |D| ≤ n * L.J → c ≤ 40 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n →
  L.aux_sym_6479 (Sum.elim (aux_sym_6678 L.J (G.ℓ + 4 * L.x)) z) (aux_sym_3491 (auxDef_5909 (G.flag j hj)) fun _ : Unit => ω)
    (Sum.elim (cardDef_101 (G.flag j hj)) fun _ => o) (D + finsetSumDef_60 (G.flag j hj) (aux_sym_6678 L.J (G.ℓ + 4 * L.x))) c →
  L.aux_sym_6479 z (fun _ : Unit => ω) (fun _ => o) D (c + 10 * n * (G.r + 1) ^ n)
def cardDef_44 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (L : aux_sym_1884 A n), L.AuxNs220 → ∀ {H T : ℝ} (G : NumberFieldExpStruct A.F n (L.U ^ 13) H T) (c₀ : ℕ), AuxNs1035 L G c₀ →
  ∀ {C : Type} [Fintype C] [DecidableEq C] (ω : C → A.AuxStruct4) (z : C → ℝ) (z₀ : ℝ), (∃ b, ω b = 1) → (∀ b, auxDef_11231 n (ω b)) →
  (∀ b, L.x ≤ z b ∧ z b + aux_sym_2211 (ω b) ≤ z₀) → 2 ^ G.r + Fintype.card C + 2 ≤ L.N → 4 * z₀ ≤ L.J → ∀ j ≤ n,
  L.aux_sym_6479 z (fun _ : Unit => ω) (fun _ => j) (j * (z₀ + T)) (j * (35 * n * (c₀ + 1) * (G.r + 1) ^ n))

end aux_sym_388
end aux_sym_5167.aux_sym_10058.AuxNs4887
