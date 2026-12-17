import Proofs.MvPolynomial.MvpolyMatrixDetDefs11

section

open scoped BigOperators
noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs4048
open aux_sym_5167 MvPolynomial NumberField aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V
    aux_sym_9190.AuxNs896
  aux_sym_5167.V.aux_sym_7037
open Fintype (card)

section ringHomDef_176
variable {ι S : Type} [CommRing S] {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι)

def lead (i : Fin (n + 1)) : S := (M.submatrix (τ ∘ Fin.castLE i.is_le) (Fin.castLE i.is_le)).det

def aux_sym_14 (i : Fin n) (l : ι) : S := lead M (Function.update τ i l) i.succ
end ringHomDef_176

def matrixDef_112 : Prop := ∀ (L ι : Type) [Field L] (w : AbsoluteValue L ℝ) (n : ℕ)
  (M : Matrix ι (Fin n) L) (τ₀ : Fin n ≃ ι), lead M τ₀ (Fin.last n) ≠ 0 → ∃ τ : Fin n ≃ ι,
    (∀ i, lead M τ i ≠ 0) ∧ ∀ i : Fin n, (∀ l, w (aux_sym_14 M τ i l) ≤ w (lead M τ i.succ)) ∧ ∀ B : ℝ,
      (∀ l, w (M l i) ≤ B) → w (lead M τ i.succ) ≤ 2 ^ n * B * w (lead M τ i.castSucc) ∧
        (IsNonarchimedean w → w (lead M τ i.succ) ≤ B * w (lead M τ i.castSucc))

def matrixSumDef_14 : Prop := ∀ (L ι : Type) [Field L] (n : ℕ) (M : Matrix ι (Fin n) L) (τ : Fin n → ι)
  (i : Fin n), lead M τ i.castSucc ≠ 0 → ∃ c : Fin n → L, c i = 1 ∧ (∀ j, i < j → c j = 0) ∧
    ∀ l, aux_sym_14 M τ i l = lead M τ i.castSucc * ∑ j, M l j * c j

structure AuxNs4590 (ι : Type) (s s' r' : ℕ) (S : Type) where
  x : ι → S
  V : ι → Fin s → S
  A : ι → Fin s' → S
  ν : ι → Fin r' → S

def AuxNs4590.map {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : AuxNs4590 ι s s' r' S) :
    AuxNs4590 ι s s' r' S' :=
  ⟨fun l => f (z.x l), fun l a => f (z.V l a), fun l a => f (z.A l a), fun l a => f (z.ν l a)⟩

def aux_sym_5042 {σ ι : Type} {s s' r' : ℕ} (ε : Fin s → σ) (x : ι → ℚ) (V : Matrix σ ι ℚ)
    (A : Matrix (Fin s') ι ℚ)
    (ν : Matrix (Fin r') ι ℚ) : AuxNs4590 ι s s' r' ℚ :=
  ⟨x, fun l a => V (ε a) l / x l, fun l a => A a l / x l, fun l a => ν a l / x l⟩

structure AuxStruct121 (σ : Type) (s s' r : ℕ) where
  kind : Fin 3
  real : Bool
  e : σ ⊕ Fin r → ℤ
  i₀ : σ ⊕ Fin r
  τ : Fin (s + r) ≃ σ ⊕ Fin r
  B : Fin s' → σ ⊕ Fin r

namespace AuxStruct121
variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' : ℕ} (κ : AuxStruct121 σ s s' r) {S : Type}
  [CommRing S]
  (z : AuxNs4590 (σ ⊕ Fin r) s s' r' S)

def auxDef_3529 (W : ℕ) : Prop := (∀ l, (κ.e l).natAbs ≤ W) ∧ (κ.kind = 0 → κ.e = 0) ∧
    (κ.kind = 1 → κ.e κ.i₀ ≠ 0)

def aux_sym_308 (D W : ℕ) : ℕ := ![0, D + 2 * ∑ l, (κ.e l).natAbs, W + ∑ l, (κ.e l).natAbs] κ.kind

def aux_sym_4531 : Matrix (σ ⊕ Fin r) (Fin (s + r)) S := fun l c =>
  let col := fun l => Fin.append (z.V l) (fun j => if l = .inr j then (1 : S) else 0) c
  if κ.kind = 1 ∧ l ≠ κ.i₀ then κ.e κ.i₀ * col l - κ.e l * col κ.i₀ else col l

def auxDef_116 (i : Fin (s + r + 1)) : S := lead (κ.aux_sym_4531 z) κ.τ i

def aux_sym_363 : S := (Matrix.of fun i j => z.A (κ.B i) j).det

def aux_sym_931 (i : ℕ) : ℤ := if κ.kind = 1 ∧ (κ.τ.symm κ.i₀ : ℕ) < i then 1 else 0

def aux_sym_201 : aux_sym_264 (σ ⊕ Fin r) r' r → S × S × ℤ × ℤ
  | .inl (.inl (.inl none)) => (1, 1, 1, 0)
  | .inl (.inl (.inl (some l))) => (z.x l, 1, -κ.e l, 0)
  | .inl (.inl (.inr l)) => (1, z.x l, κ.e l + if κ.kind = 2 then 1 else 0, 0)
  | .inl (.inr (none, .inl _)) => (0, 1, 0, 0)
  | .inl (.inr (some l, .inl a)) => ((if κ.kind = 1 then (κ.e κ.i₀ : S) else 1) *
      lead (Matrix.of fun l' => Fin.snoc (α := fun _ => S) (z.A l') (z.ν l' a))
        (Fin.snoc (α := fun _ => σ ⊕ Fin r) κ.B l) (Fin.last _), κ.aux_sym_363 z, 0, 1)
  | .inl (.inr (none, .inr j)) => (if κ.kind =
                                    1 then aux_sym_14 (κ.aux_sym_4531 z) κ.τ (j.natAdd s) κ.i₀ else 0,
      κ.auxDef_116 z (j.natAdd s).succ, 1 - κ.aux_sym_931 (s + j + 1), 0)
  | .inl (.inr (some l, .inr j)) => (if κ.kind = 1 ∧ l =
                                      κ.i₀ then 0 else aux_sym_14 (κ.aux_sym_4531 z) κ.τ (j.natAdd s) l,
      κ.auxDef_116 z (j.natAdd s).succ, κ.aux_sym_931 (s + j) - κ.aux_sym_931 (s + j + 1), 0)
  | .inr none => (1, 1, 0, 1)
  | .inr (some j) => (κ.auxDef_116 z (j.natAdd s).succ,
                       (if κ.real then 2 ^ (s + r) else 1) * κ.auxDef_116 z (j.natAdd s).castSucc,
      κ.aux_sym_931 (s + j + 1) - κ.aux_sym_931 (s + j), 0)

def aux_sym_5421 (D W l' : ℕ) : S × S × ℤ × ℤ :=
  ((∏ l, z.x l) ^ D * κ.auxDef_116 z (Fin.last _) ^ l', κ.auxDef_116 z ⟨s, by omega⟩ ^ l',
    l' * (κ.aux_sym_931 (s + r) - κ.aux_sym_931 s) - κ.aux_sym_308 D W, -(card (σ ⊕ Fin r) * (D + 1) : ℕ))

def AuxNs315 (W : ℕ) : Prop := κ.auxDef_3529 W ∧ IsUnit (κ.aux_sym_363 z) ∧ ∀ i, IsUnit (κ.auxDef_116 z i)
end AuxStruct121

def aux_decl_310 (u : Bool × Bool → ℚˣ) (b : Bool) (y : ℚ × ℚ × ℤ × ℤ) : ℚ :=
  y.1 / y.2.1 * (u (false, b) : ℚ) ^ y.2.2.1 * (u (true, b) : ℚ) ^ y.2.2.2

def AuxNs3317 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r r' s K k D W l' : ℕ)
    (𝓛 : AuxNs455 σ r) (ε : Fin s ≃ σ)
  (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ)
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ)
  (J Λ : ℝ), 0 < r → s + r ≤ K → 0 < k → l' ≤ D → D ≤ W → 2 * k * (K * (D - l') + 4 * (K + 1) ^ 2) ≤
      l' → 𝓛.aux_sym_6738 x V A →
  𝓛.AuxNs285 x A ν Λ → (8 * (K + 1) * (W + 1) ^ 2 : ℕ) * (1 + Λ) ≤ J → ∑ l,
      Height.logHeight₁ (x l) ≤ K * J →
  matrixDetLogDef x V (J / k) → let z := aux_sym_5042 ε x V A ν
  ∃ (u : Bool × Bool → ℚˣ) (aux_sym_6518 : InfinitePlace ℚ → AuxStruct121 σ s 𝓛.s r)
    (κ₁ : FinitePlace ℚ → AuxStruct121 σ s 𝓛.s r), (∀ b, aux_sym_4157.ht (u b : ℚ) ≤ (4 * K + 1) * J) ∧
        (∀ κ ∈ Set.range aux_sym_6518 ∪ Set.range κ₁, κ.AuxNs315 z W) ∧
    (∀ (w : InfinitePlace ℚ) i, w (aux_decl_310 u (aux_sym_6518 w).real ((aux_sym_6518 w).aux_sym_201 z i)) ≤ 1) ∧
    (∀ (w : FinitePlace ℚ) i, w (aux_decl_310 u (κ₁ w).real ((κ₁ w).aux_sym_201 z i)) ≤ 1) ∧
    J ≤ aux_sym_4781.numberFieldPlaceLogDef_2 (fun κ : AuxStruct121 σ s 𝓛.s r => aux_decl_310 u κ.real (κ.aux_sym_5421 z D W l')) aux_sym_6518 κ₁

structure AuxNs5963 (σ : Type) (s s' r r' : ℕ) (Φ ψ : Type) where
  ε : Fin s ≃ σ
  name : AuxNs4590 (σ ⊕ Fin r) s s' r' (Option Φ)
  span : σ → Fin s' ⊕ Fin r'
  aux_sym_7565 : ψ → AuxStruct121 σ s s' r
  classes : AuxNs471 Φ (Bool × Bool) ψ (aux_sym_264 (σ ⊕ Fin r) r' r)

def AuxNs352 {Φ S : Type} [CommRing S] (v : Φ → S) (b : Bool) (μ : Option (Φ × (Bool × Bool → ℤ)))
    (y : S × S × ℤ × ℤ) :
    Prop := μ.elim (y.1 = 0) fun μ =>
  y.2.1 * v μ.1 = y.1 ∧ μ.2 = Pi.single (false, b) y.2.2.1 + Pi.single (true, b) y.2.2.2

def AuxNs5963.AuxNs2627 {σ Φ ψ S : Type} [Fintype σ] [DecidableEq σ] [CommRing S] {s r r' : ℕ} (𝓛 : AuxNs455 σ r)
    (𝒩 : AuxNs5963 σ s 𝓛.s r r' Φ ψ) (δ D W l' : ℕ) (c : 𝓛.γ → S) (T : Fin 𝓛.s → S)
    (v : Φ → S) : Prop :=
  let z := 𝒩.name.map fun o => o.elim 0 v
  let tangent := fun y : σ ⊕ Fin r → S => ∀ i, ∑ l,
      aux_sym_416 c z.x (pderiv (.inr l) (𝓛.ρ i)) * (z.x l * y l) = 0
  ((∀ l, IsUnit (z.x l)) ∧ (∀ i, z.x (.inl (𝓛.e i)) = T i) ∧
    (∀ i, aux_sym_416 c z.x (𝓛.ρ i) = 0 ∧ (AuxNs3157.AuxNs47.subst c (𝓛.ρ i)).totalDegree ≤
        2 ^ δ) ∧
    IsUnit (eval z.x (aux_sym_343 fun i => AuxNs3157.AuxNs47.subst c (𝓛.ρ i))) ∧
    (∀ i ∉ Finset.univ.map 𝓛.e, aux_sym_416 c (z.x ∘ .inl) (𝓛.R i) = 0) ∧
    IsUnit (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else aux_sym_416 c (z.x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det) ∧
  ((∀ a b, z.x (.inl (𝒩.ε b)) * z.V (.inl (𝒩.ε b)) a = if a = b then 1 else 0) ∧
    (∀ a, tangent (z.V · a)) ∧ (∀ a, tangent (z.A · a)) ∧ (∀ a, tangent (z.ν · a)) ∧
      (∀ a, ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l,
        aux_sym_416 c (z.x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * (z.x (.inl l) * z.A (.inl l) a) =
            0) ∧
    IsUnit (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (𝒩.span j)).det) ∧
  ∀ f, (𝒩.aux_sym_7565 f).AuxNs315 z W ∧ AuxNs352 v (𝒩.aux_sym_7565 f).real (some (𝒩.classes.β f))
    ((𝒩.aux_sym_7565 f).aux_sym_5421 z D W l') ∧ ∀ i, AuxNs352 v (𝒩.aux_sym_7565 f).real (𝒩.classes.z f i)
        ((𝒩.aux_sym_7565 f).aux_sym_201 z i)

def mvpolyIdealPrimeDef_10 : Prop := ∀ (σ γ Φ ψ : Type) [Fintype σ] [DecidableEq σ] (s r r' K δ l y l' : ℕ)
    (𝓛 : AuxNs455 σ r)
  (𝓜 : aux_sym_8528.AuxNs6735 γ 𝓛.s Φ Unit) (𝒩 : AuxNs5963 σ s 𝓛.s r r' Φ ψ) (j : 𝓛.γ → γ)
  (I : Ideal (MvPolynomial γ ℤ)),
  let D := l + 10 * K + 10
  let W := K * 2 ^ l * D
  0 < r → s + r ≤ K → (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y → l' + (r - 1) * (D + 1) =
      r * (l - y - 4) →
  (∀ (S : Type) [CommRing S] (c : γ → S) T Θ (v : Φ → S), mvpolyIdealAevalDef_2 I c →
      AuxNs6637.auxDef_4822 𝓜 c T Θ v →
    𝒩.AuxNs2627 𝓛 δ D W l' (c ∘ j) T v) →
  ∀ (p : ℕ) [Fact p.Prime], W < p → ∀ c, mvpolyIdealAevalDef_2 I c →
      wittAlgHomDef 𝓜 𝒩.classes p (2 ^ l + 1) c (20 * K * W)

def mvpolyMatrixIdealDef_5 (a : ℕ) (G : ℕ → ℕ) : Prop :=
  ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] [Fintype γ'] (s r r' δ g D W l' : ℕ)
  (𝓛 : AuxNs455 σ r) (ε : Fin s ≃ σ) (c' : γ' → ℚ) (x : σ ⊕ Fin r → ℚ) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (Λ : ℝ),
  0 < 𝓛.s → s + r ≤ a → r' ≤ s → l' ≤ D → D ≤ W → W ≤ a ^ 3 → 𝓛.AuxNs32 g → card γ' ≤ g →
      (∀ k, aux_sym_4157.ht (c' k) ≤ Λ) →
  (∀ i, (AuxNs3157.AuxNs47.subst 𝓛.c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) → 𝓛.aux_sym_6738 x V A → 𝓛.AuxNs285 x A
      ν Λ →
  (∀ b l, AuxNs6360 g (Sum.elim c' x) (ν b l)) →
  (mvpolyDef_267 (G g) (G g * (𝓛.aux_decl_136 + Λ)) fun i => x (.inl (𝓛.e i))) ∨
  ∃ (γ Φ ψ : Type) (_ : Fintype γ) (_ : Fintype Φ) (_ : Fintype ψ) (𝓜 : aux_sym_8528.AuxNs6735 γ 𝓛.s Φ
      Unit)
      (I : Ideal (MvPolynomial γ ℤ))
    (c : γ → ℚ) (j : 𝓛.γ → γ) (𝒩 : AuxNs5963 σ s 𝓛.s r r' Φ ψ) (ϑ : ℚ) (v : Φ → ℚ), AuxNs91 (G g) 𝓜 I ∧
        𝒩.classes.AuxNs32 (G g) ∧
    mvpolyIdealAevalDef_2 I c ∧ (∀ k, aux_sym_4157.ht (c k) ≤ G g * (𝓛.aux_decl_136 + Λ)) ∧
    (∀ (S : Type) [CommRing S] (c'' : γ → S) T Θ (v' : Φ → S), mvpolyIdealAevalDef_2 I c'' →
      AuxNs6637.auxDef_4822 𝓜 c'' T Θ v' → 𝒩.AuxNs2627 𝓛 δ D W l' (c'' ∘ j) T v') ∧
    AuxNs6637.auxDef_4822 𝓜 c (fun i => x (.inl (𝓛.e i))) ϑ v ∧
        (∀ f, aux_sym_4157.ht (v f) ≤ G g * (𝓛.aux_decl_136 + Λ + ∑ l, aux_sym_4157.ht (x l))) ∧
    (𝒩.name.map fun o => o.elim 0 v) = aux_sym_5042 ε x V A ν ∧
    ∀ κ : AuxStruct121 σ s 𝓛.s r, κ.AuxNs315 (aux_sym_5042 ε x V A ν) W → κ ∈ Set.range 𝒩.aux_sym_7565

def auxDef_3826 : Prop := ∀ (s e m : ℕ) (J : ℝ) (t : Fin s → ℚ), 0 ≤ J →
  mvpolyDef_267 e (J / ((m * (e + 1) ^ s : ℕ) + 1)) t → aux_sym_8528.mvpolyDef_267 e m J t

def auxDef_3755 : Prop := matrixDef_112 → matrixSumDef_14 → AuxNs3317
def auxDef_2171 : Prop :=
  aux_sym_5760.wittPrimeDef_15 → matrixSumDef_14 → wittMvpolyPrimeDef_41 → AuxNs4966 → AuxNs4217 →
      mvpolyIdealPrimeDef_10
def auxDef_1115 : Prop := AuxNs3435 → auxDef_8382 → ∀ a G G', aux_sym_9190.AuxNs896.AuxNs57 a G G' →
    numberFieldMvpolyFinsetDef_5 a G → mvpolyMatrixIdealDef_5 a G'
def auxDef_8041 : Prop := auxDef_8382 → AuxNs3317 → mvpolyIdealPrimeDef_10 → ∀ a G G',
  aux_sym_9190.AuxNs896.AuxNs57 a G G' → mvpolyMatrixIdealDef_5 a G → numberFieldPlaceFinrankDef_51 a G → mvpolyCardSumDef a G'
def AuxNs3470 : Prop := auxDef_8382 → auxDef_3826 → (∀ a, mvpolyCardSumDef a (aux_sym_6031 a)^[9 ^ 8]) → auxDef_12697

end aux_sym_4781.aux_sym_9190.AuxNs4048
