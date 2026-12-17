module

public import Proofs.Measure.MeasureZmodPrimeNonempty7
public import Proofs.WittVector.MeasureWittSubalgebra2
public import Proofs.Topology.ZmodPrimeFilter17
public import Proofs.WittVector.WittPrime3
public import Proofs.General.NnrealEq13

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs2450
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020
open aux_sym_4249.AuxNs4096 (AuxNs285 AuxNs338 aux_sym_7087 auxDef_4375)

variable {p : ℕ} [Fact p.Prime] [NeZero p]

def matrixZmodNnrealDef_2 (W : aux_sym_1256.zmodPrimeDef_17 p) (n : ℕ) : Type 1 :=
  ∀ {A σ : Type} [Fintype A] [Fintype σ], (A → aux_sym_1797 → ZMod (p ^ n)) → Matrix σ A (AuxNs265 p) → (σ × Fin n → ℝ≥0) → W.M.F

def AuxNs564 {A σ : Type} (w : Matrix σ A (AuxNs265 p)) : Prop :=
  LinearIndependent (aux_sym_1256.aux_sym_7932 p) fun α l => (w α l).coeff 0

def matrixDef_287 {A σ B : Type} [Fintype B] [DecidableEq σ] (top bot : B → σ) (s : AuxNs265 p) (w : Matrix σ A (AuxNs265 p)) :
    Matrix σ A (AuxNs265 p) := fun α l => w α l + ∑ β, if top β = α then s * w (bot β) l else 0

def nnrealDef_161 {n : ℕ} (j : Fin n) : Bool × Fin n → ℝ≥0 := fun x =>
  if x.1 then (if (x.2 : ℕ) + 1 = j then 1 else 0) else if x.2 = j then 1 else 0

def auxDef_5373 (s : AuxNs265 p) : OnePoint (aux_sym_1256.aux_sym_7932 p) := (s.coeff 0 : aux_sym_1256.aux_sym_7932 p)

variable {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ}

structure MatrixZmodNnrealStruct (ζ : AuxNs5297 W n) (ξ : matrixZmodNnrealDef_2 W n) (κ : ℝ) : Prop where
  base : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → aux_sym_1797 → ZMod (p ^ n)) a, AuxNs2909 (fun ω α => E α ω) →
    ξ E 1 a = ζ E a
  pull : ∀ {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype σ]
    (Z : A' → aux_sym_1797 → ZMod (p ^ n)) (L : Matrix A A' ℤ) (w : Matrix σ A (AuxNs265 p)) a, AuxNs2909 (fun ω α => Z α ω) →
    AuxNs2909 (fun ω α => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) → AuxNs564 w →
    ξ (fun α ω => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) w a = ξ Z (w * L.map (Int.cast : ℤ → AuxNs265 p)) a
  aux_sym_2144 : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → aux_sym_1797 → ZMod (p ^ n)) (w : Matrix σ A (AuxNs265 p)) a
    (g : aux_sym_4202), AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w → g • ξ Z w a = ξ (fun α => aux_decl_574 g (Z α)) w a
  add : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → aux_sym_1797 → ZMod (p ^ n)) (w : Matrix σ A (AuxNs265 p)) a b,
    AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w → ξ Z w (a + b) = ξ Z w a ⊞₂ ξ Z w b
  smul : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → aux_sym_1797 → ZMod (p ^ n)) (w : Matrix σ A (AuxNs265 p))
    (t : ℝ≥0) a, AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w → ξ Z w (t • a) = t • ξ Z w a
  gram : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → aux_sym_1797 → ZMod (p ^ n))
    (w : Matrix σ A (AuxNs265 p)) a b, AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w →
    aux_sym_6129 (ξ Z w a) (ξ Z w b) = ∑ x, ∑ y, (a x : ℝ) * AuxNs1028.aux_decl_156 σ n κ x y * b y
  sub : ∀ {A σ τ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [Fintype τ] (Z : A → aux_sym_1797 → ZMod (p ^ n))
    (w : Matrix σ A (AuxNs265 p)) (i : τ ↪ σ) a, AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w → (∀ q, q.1 ∉ Set.range i → a q = 0) →
    ξ Z w a = ξ Z (w.submatrix i id) fun q => a (i q.1, q.2)
  normal : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → aux_sym_1797 → ZMod (p ^ n)) (w : Matrix σ A (AuxNs265 p)) a,
    AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w → AuxNs285 (ξ Z w a)
  unit : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → aux_sym_1797 → ZMod (p ^ n)) (w : Matrix σ A (AuxNs265 p)) a
    (u : σ → AuxNs265 p), AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w → (∀ α, IsUnit (u α)) →
    ξ Z (Matrix.of fun α l => u α * w α l) a = ξ Z w a
  aux_sym_4519 : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → aux_sym_1797 → ZMod (p ^ n))
    (w : Matrix σ A (AuxNs265 p)) a (α γ : σ) (i : ℕ) (χ : AuxNs265 p), α ≠ γ → AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w →
    (∀ m, aux_sym_5807 (fun j => a (α, j)) (m + i) ≤ aux_sym_5807 (fun j => a (γ, j)) m) →
    ξ Z (w.updateRow α (w α + ((p : AuxNs265 p) ^ i * χ) • w γ)) a = ξ Z w a

def matrixZmodNnrealDef_4 (ξ : matrixZmodNnrealDef_2 W n) : Prop :=
  ∀ {A σ I : Type} {τ : I → Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [∀ i, Fintype (τ i)] [Finite I]
    (Z : A → aux_sym_1797 → ZMod (p ^ n)) (w : Matrix σ A (AuxNs265 p)) (L : ∀ i, Matrix (τ i) σ (AuxNs265 p)) (a : ∀ i, τ i × Fin n → ℝ≥0),
    AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w → (∀ i, AuxNs564 (L i)) →
    ∃ E : σ → aux_sym_1797 → ZMod (p ^ n), AuxNs2909 (fun ω α => E α ω) ∧ ∀ ε > 0,
      ∃ (Φ Ψ : W.M.toAuxStruct26.Hom W.M.toAuxStruct26) (hΦ : aux_sym_3844.AuxNs2400 Φ) (hΨ : aux_sym_3844.AuxNs2400 Ψ),
        (∀ y, AuxNs4096.aux_sym_2222 hΦ (AuxNs4096.aux_sym_2222 hΨ y) = y) ∧
        ∀ i, aux_sym_7087 (AuxNs4096.aux_sym_2222 hΦ (ξ E (L i) (a i))) (ξ Z (L i * w) (a i)) ε

end aux_sym_10207.AuxNs2450
