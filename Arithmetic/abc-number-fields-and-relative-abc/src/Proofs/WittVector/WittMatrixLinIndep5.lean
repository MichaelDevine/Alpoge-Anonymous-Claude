import Proofs.Measure.MeasureZmodPrimeNonempty2
import Proofs.WittVector.MeasureWittSubalgebra
import Proofs.Topology.ZmodPrimeFilter
import Proofs.WittVector.WittNumberFieldMvpoly65

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020
open aux_sym_4249.AuxNs4096 (AuxNs285 AuxNs338 aux_sym_7087 auxDef_4375)

variable {p : ℕ} [Fact p.Prime] [NeZero p]

def matrixZmodNnrealDef_2 (W : aux_sym_1256.zmodPrimeDef_17 p) (n : ℕ) : Type 1 :=
  ∀ {A σ : Type} [Fintype A] [Fintype σ], (A → aux_sym_1797 → ZMod (p ^ n)) → Matrix σ A (AuxNs265 p) →
      (σ × Fin n → ℝ≥0) → W.M.F

def AuxNs564 {A σ : Type} (w : Matrix σ A (AuxNs265 p)) : Prop :=
  LinearIndependent (aux_sym_1256.aux_sym_7932 p) fun α l => (w α l).coeff 0

def matrixDef_287 {A σ B : Type} [Fintype B] [DecidableEq σ] (top bot : B → σ) (s : AuxNs265 p)
    (w : Matrix σ A (AuxNs265 p)) :
    Matrix σ A (AuxNs265 p) := fun α l => w α l + ∑ β, if top β = α then s * w (bot β) l else 0

def nnrealDef_161 {n : ℕ} (j : Fin n) : Bool × Fin n → ℝ≥0 := fun x =>
  if x.1 then (if (x.2 : ℕ) + 1 = j then 1 else 0) else if x.2 = j then 1 else 0

def auxDef_5373 (s : AuxNs265 p) : OnePoint (aux_sym_1256.aux_sym_7932 p) := (s.coeff 0 : aux_sym_1256.aux_sym_7932 p)

variable {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ}

structure MatrixZmodNnrealStruct (ζ : AuxNs5297 W n) (ξ : matrixZmodNnrealDef_2 W n) (κ : ℝ) : Prop where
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
  add : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → aux_sym_1797 → ZMod (p ^ n))
      (w : Matrix σ A (AuxNs265 p)) a b,
    AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w → ξ Z w (a + b) = ξ Z w a ⊞₂ ξ Z w b
  smul : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → aux_sym_1797 → ZMod (p ^ n))
      (w : Matrix σ A (AuxNs265 p))
    (t : ℝ≥0) a, AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w → ξ Z w (t • a) = t • ξ Z w a
  gram : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
      (Z : A → aux_sym_1797 → ZMod (p ^ n))
    (w : Matrix σ A (AuxNs265 p)) a b, AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w →
    aux_sym_6129 (ξ Z w a) (ξ Z w b) = ∑ x, ∑ y, (a x : ℝ) * AuxNs1028.aux_decl_156 σ n κ x y * b y
  sub : ∀ {A σ τ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [Fintype τ]
      (Z : A → aux_sym_1797 → ZMod (p ^ n))
    (w : Matrix σ A (AuxNs265 p)) (i : τ ↪ σ) a, AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w →
        (∀ q, q.1 ∉ Set.range i → a q = 0) →
    ξ Z w a = ξ Z (w.submatrix i id) fun q => a (i q.1, q.2)
  normal : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → aux_sym_1797 → ZMod (p ^ n))
      (w : Matrix σ A (AuxNs265 p)) a,
    AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w → AuxNs285 (ξ Z w a)
  unit : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → aux_sym_1797 → ZMod (p ^ n))
      (w : Matrix σ A (AuxNs265 p)) a
    (u : σ → AuxNs265 p), AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w → (∀ α, IsUnit (u α)) →
    ξ Z (Matrix.of fun α l => u α * w α l) a = ξ Z w a
  aux_sym_4519 : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
      (Z : A → aux_sym_1797 → ZMod (p ^ n))
    (w : Matrix σ A (AuxNs265 p)) a (α γ : σ) (i : ℕ) (χ : AuxNs265 p), α ≠ γ → AuxNs2909 (fun ω α => Z α ω) →
        AuxNs564 w →
    (∀ m, aux_sym_5807 (fun j => a (α, j)) (m + i) ≤ aux_sym_5807 (fun j => a (γ, j)) m) →
    ξ Z (w.updateRow α (w α + ((p : AuxNs265 p) ^ i * χ) • w γ)) a = ξ Z w a

def matrixZmodDistDef_2 (ξ : matrixZmodNnrealDef_2 W n) (l : ℝ≥0) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z Z' : A → aux_sym_1797 → ZMod (p ^ n))
      (w : Matrix σ A (AuxNs265 p)) a,
    AuxNs2909 (fun ω α => Z α ω) → AuxNs2909 (fun ω α => Z' α ω) → AuxNs564 w →
    dist (ξ Z w a) (ξ Z' w a) ≤ 4 * (l * n * ∑ x, (a x : ℝ)) * ∑ α,
        √(aux_sym_1256.H fun ω => Z α ω - Z' α ω)

def matrixZmodDistDef_3 (ξ : matrixZmodNnrealDef_2 W n) (κ : ℝ) : Prop :=
  ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → aux_sym_1797 → ZMod (p ^ n)) (w : Matrix σ A (AuxNs265 p)) a (top bot : B → σ) (k : ℕ)
    (N : Fin k → ℤ)
    (u : Fin k → W.M.F) (s : AuxNs265 p), AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w →
        Function.Injective (Sum.elim top bot) →
    (∀ β, aux_sym_437 (fun j => a (top β, j)) fun j => a (bot β, j)) →
        Function.Injective (fun v => (N v : ZMod p)) →
    (∀ v, IsUnit (s - (N v : AuxNs265 p))) →
    ∑ v, aux_sym_2804 (ξ Z w a) * (aux_sym_2804 (ξ Z w a) - dist (u v) (ξ Z (matrixDef_287 top bot (N v : AuxNs265 p) w) a)) -
        ∑ β, (aux_sym_127 n κ (fun j => a (top β, j)) - aux_sym_127 n κ fun j => a (bot β, j)) ≤
      aux_sym_6129 (aux_decl_254 p (fun v => algHomZmodDef_7 (N v : ZMod p)) u (auxDef_5373 s)) (ξ Z (matrixDef_287 top bot s w) a)

def matrixZmodDistDef (ξ : matrixZmodNnrealDef_2 W n) (κ : ℝ) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → aux_sym_1797 → ZMod (p ^ n)) (w : Matrix Bool A (AuxNs265 p))
      (j : Fin n)
    (k : ℕ) (N : Fin (k + 2) → ℤ) (c : Fin (k + 2) → ℝ≥0) (s : AuxNs265 p), AuxNs2909 (fun ω α => Z α ω) →
        AuxNs564 w →
    Function.Injective (fun v => (N v : ZMod p)) → (∀ v, IsUnit (s - (N v : AuxNs265 p))) → c 0 = 1 →
        c 1 = 1 → (∀ v, c v ≤ 1) →
    dist (aux_decl_254 p (fun v => algHomZmodDef_7 (N v : ZMod p))
        (fun v => c v • ξ Z (matrixDef_287 (fun _ : Unit => false) (fun _ => true) (N v : AuxNs265 p) w)
            (nnrealDef_161 j))
        (auxDef_5373 s))
      ((∑ v, c v) • ξ Z (matrixDef_287 (fun _ : Unit => false) (fun _ => true) s w) (nnrealDef_161 j)) ≤
          √(2 * κ)

def matrixZmodNnrealDef_4 (ξ : matrixZmodNnrealDef_2 W n) : Prop :=
  ∀ {A σ I : Type} {τ : I → Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
      [∀ i, Fintype (τ i)] [Finite I]
    (Z : A → aux_sym_1797 → ZMod (p ^ n)) (w : Matrix σ A (AuxNs265 p)) (L : ∀ i, Matrix (τ i) σ (AuxNs265 p))
    (a : ∀ i, τ i × Fin n → ℝ≥0),
    AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w → (∀ i, AuxNs564 (L i)) →
    ∃ E : σ → aux_sym_1797 → ZMod (p ^ n), AuxNs2909 (fun ω α => E α ω) ∧ ∀ ε > 0,
      ∃ (Φ Ψ : W.M.toAuxStruct26.Hom W.M.toAuxStruct26) (hΦ : aux_sym_3844.AuxNs2400 Φ) (hΨ : aux_sym_3844.AuxNs2400 Ψ),
        (∀ y, AuxNs4096.aux_sym_2222 hΦ (AuxNs4096.aux_sym_2222 hΨ y) = y) ∧
        ∀ i, aux_sym_7087 (AuxNs4096.aux_sym_2222 hΦ (ξ E (L i) (a i))) (ξ Z (L i * w) (a i)) ε

def matrixDef_179 {σ : Type} [DecidableEq σ] (β : σ) (z : AuxNs265 p) : Matrix Unit (σ × Bool) (AuxNs265 p) :=
  Matrix.of fun _ x => if x = (β, false) then 1 else if x = (β, true) then z else 0

def wittZmodEventuallyDef (ζ : AuxNs5297 W n) (ξ : matrixZmodNnrealDef_2 W n) (κ : ℝ) : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ) (hj : ∀ β, j β < n)
      (E : σ × Bool → aux_sym_1797 → ZMod (p ^ n)),
    AuxNs2909 (fun ω α => E α ω) → ∃ b : AuxNs338 ζ κ j E, ∀ β (z : AuxNs265 p), ∃ c : ℝ, ∀ᶠ D in atTop,
        ∀ x : AuxNs265 p,
      (WittVector.frobenius)^[D + j β] x = z →
        aux_sym_7087 (auxDef_4375 (AuxNs4096.aux_decl_711 (n := j β + 1) (fun y => ((b.X β).aux_sym_3472 y).map (b.aux_sym_6360 β)) D x) •
            (((b.X β).aux_sym_3472 0).map (b.aux_sym_6360 β)).up)
          (ξ E (matrixDef_179 β z) (Pi.single ((), ⟨j β, hj β⟩) 1)) (c / (p : ℝ) ^ D)

structure AuxNs4129 (ζ : AuxNs5297 W n) (ξ : matrixZmodNnrealDef_2 W n) (κ : ℝ) (l : ℝ≥0) : Prop where
  exact : AuxNs4096.AuxNs124 ζ κ
  aux_sym_5969 : MatrixZmodNnrealStruct ζ ξ κ
  mod : matrixZmodDistDef_2 ξ l
  aux_sym_5632 : matrixZmodDistDef_3 ξ κ
  fibre : matrixZmodDistDef ξ κ
  transport : matrixZmodNnrealDef_4 ξ
  action : wittZmodEventuallyDef ζ ξ κ

def zmodDistNnrealDef_5 {η : ℝ} {Λ : Finset ℝ} (𝒥 : aux_sym_1256.AuxNs1114 W n η Λ) : Prop :=
  Λ.Nonempty → (∀ l ∈ Λ, aux_sym_1256.aux_sym_3054 η l ⊆ AuxNs4096.aux_decl_165 p) → ∀ lam : ℝ≥0,
      (∀ l ∈ Λ, aux_sym_1256.aux_sym_231 η l ≤ lam) →
    ∃ (ζ : AuxNs5297 W n) (ξ : matrixZmodNnrealDef_2 W n), ZmodDistNnrealStruct ζ (AuxNs4096.finsetSumDef_40 η Λ) (AuxNs4096.finsetSumDef_33 η Λ) lam ∧
      AuxNs4129 ζ ξ (AuxNs4096.finsetSumDef_40 η Λ) lam ∧
      ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → aux_sym_1797 → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0),
        AuxNs2909 (fun ω α => E α ω) →
        dist (ζ E a) (aux_sym_2084 𝒥 E a) ^ 2 ≤ n * (∑ q, (a q : ℝ)) ^ 2 *
            ((η * lam) ^ 2 * (Λ.card * aux_sym_1256.aux_sym_197 η))

end aux_sym_5167.aux_sym_10058
