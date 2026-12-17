module

public import Proofs.WittVector.WittMatrixDet25
public import Proofs.Measure.MeasureTendstoNhdsDefs3
public import Proofs.General.NnrealEq13
public import Proofs.ZMod.ZmodPrimeNnrealDefs3
public import Proofs.Measure.MeasureZmodPrime96
public import Proofs.Measure.MeasurePrimeCoprime2
public import Proofs.Measure.MeasureZmodFilter
public import Proofs.Measure.MeasurableMeasureIntegral75
public import Proofs.Measure.MeasureMatrixTendsto17

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_10207.AuxNs2450
open aux_sym_4249.AuxNs4096 (AuxNs285 aux_sym_7087 aux_sym_2222)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ}

def matrixZmodDef_28 (ξ : matrixZmodNnrealDef_2 W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → aux_sym_1797 → ZMod (p ^ n)) (w : Matrix σ A (AuxNs265 p)) a b,
    AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w → ξ Z w (a + b) = ξ Z w a ⊞₂ ξ Z w b

def matrixZmodNnrealDef_3 (ξ : matrixZmodNnrealDef_2 W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → aux_sym_1797 → ZMod (p ^ n)) (w : Matrix σ A (AuxNs265 p))
    (t : ℝ≥0) a, AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w → ξ Z w (t • a) = t • ξ Z w a

def matrixZmodSumDef (ξ : matrixZmodNnrealDef_2 W n) (κ : ℝ) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → aux_sym_1797 → ZMod (p ^ n))
    (w : Matrix σ A (AuxNs265 p)) a b, AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w →
    aux_sym_6129 (ξ Z w a) (ξ Z w b) = ∑ x, ∑ y, (a x : ℝ) * AuxNs1028.aux_decl_156 σ n κ x y * b y

def matrixZmodDef_26 (ξ : matrixZmodNnrealDef_2 W n) : Prop :=
  ∀ {A σ τ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [Fintype τ] (Z : A → aux_sym_1797 → ZMod (p ^ n))
    (w : Matrix σ A (AuxNs265 p)) (i : τ ↪ σ) a, AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w → (∀ q, q.1 ∉ Set.range i → a q = 0) →
    ξ Z w a = ξ Z (w.submatrix i id) fun q => a (i q.1, q.2)

def AuxNs4004 (ξ : matrixZmodNnrealDef_2 W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → aux_sym_1797 → ZMod (p ^ n)) (w : Matrix σ A (AuxNs265 p)) a,
    AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w → AuxNs285 (ξ Z w a)

def zmodDef_271 (ξ : matrixZmodNnrealDef_2 W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → aux_sym_1797 → ZMod (p ^ n)) (w : Matrix σ A (AuxNs265 p)) a
    (u : σ → AuxNs265 p), AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w → (∀ α, IsUnit (u α)) →
    ξ Z (Matrix.of fun α l => u α * w α l) a = ξ Z w a

def AuxNs4626 (ξ : matrixZmodNnrealDef_2 W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → aux_sym_1797 → ZMod (p ^ n))
    (w : Matrix σ A (AuxNs265 p)) a (α γ : σ) (i : ℕ) (χ : AuxNs265 p), α ≠ γ → AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w →
    (∀ m, aux_sym_5807 (fun j => a (α, j)) (m + i) ≤ aux_sym_5807 (fun j => a (γ, j)) m) →
    ξ Z (w.updateRow α (w α + ((p : AuxNs265 p) ^ i * χ) • w γ)) a = ξ Z w a

def matrixZmodDistDef_4 (ξ : matrixZmodNnrealDef_2 W n) (l : ℝ≥0) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z Z' : A → aux_sym_1797 → ZMod (p ^ n)) (v : Matrix Unit A (AuxNs265 p)) (j : Fin n),
    AuxNs2909 (fun ω α => Z α ω) → AuxNs2909 (fun ω α => Z' α ω) → AuxNs564 v →
    dist (ξ Z v (Pi.single ((), j) 1)) (ξ Z' v (Pi.single ((), j) 1)) ≤
      4 * (l * n) * ∑ α, √(aux_sym_1256.H fun ω => Z α ω - Z' α ω)

def aux_sym_9448 {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (l : A) (c : ℕ) (t : aux_sym_1256.aux_sym_7932 p) :
    Matrix Unit (A ⊕ B) (AuxNs265 p) :=
  Matrix.of fun _ x => if x = Sum.inr b then 1 else if x = Sum.inl l then (p : AuxNs265 p) ^ c * WittVector.teichmuller p t else 0

def AuxNs3684 (ξ : matrixZmodNnrealDef_2 W n) {B : Type} [Fintype B] [DecidableEq B] (g : Matrix B B (AuxNs265 p)) : Prop :=
  IsUnit g.det ∧ ∀ (Z : B → aux_sym_1797 → ZMod (p ^ n)) {I : Type} {τ : I → Type} [∀ i, Fintype (τ i)] [Finite I]
    (L : ∀ i, Matrix (τ i) B (AuxNs265 p)) (a : ∀ i, τ i × Fin n → ℝ≥0), AuxNs2909 (fun ω α => Z α ω) → (∀ i, AuxNs564 (L i)) →
    ∃ E : B → aux_sym_1797 → ZMod (p ^ n), AuxNs2909 (fun ω α => E α ω) ∧ ∀ ε > 0,
      ∃ (Φ Ψ : W.M.toAuxStruct26.Hom W.M.toAuxStruct26) (hΦ : aux_sym_3844.AuxNs2400 Φ) (hΨ : aux_sym_3844.AuxNs2400 Ψ),
        (∀ y, aux_sym_2222 hΦ (aux_sym_2222 hΨ y) = y) ∧ ∀ i, aux_sym_7087 (aux_sym_2222 hΦ (ξ E (L i) (a i))) (ξ Z (L i * g) (a i)) ε

end aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100
