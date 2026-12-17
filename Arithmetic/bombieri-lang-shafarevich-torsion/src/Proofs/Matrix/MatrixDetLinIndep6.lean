module
public import Proofs.NumberField.NumberFieldMvpolyPowerSeries3
public import Proofs.Derivation.DerivationMatrixDet20
public import Proofs.NumberField.NumberFieldPlaceMvpoly45

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open Matrix Height aux_sym_5167.One aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_6479
open Fintype (card)

section
variable {ι κ β : Type} [Fintype κ] [Fintype β] [DecidableEq κ] [DecidableEq β]

def AuxNs3116 (w : Option Nat.Primes) (ε : ℝ) (x u : ι → ℚ) : Prop :=
  w.elim (∀ l, aux_sym_5179 none (u l / x l) ≤ ε) fun q => auxDef_12480 q x u

def AuxNs6593 (x : ι → ℚ) (V : Matrix κ ι ℚ) (U : Matrix β ι ℚ) (G : ℝ) : Prop :=
  ∃ o : Option Nat.Primes → ℝ, (Function.support o).Finite ∧ G ≤ ∑ᶠ w, o w ∧ ∀ w (C' : Matrix β κ ℚ) (C : Matrix β β ℚ),
    (∀ a, AuxNs3116 w 1 x ((C' * V + C * U) a)) → aux_sym_5179 w C.det ≤ Real.exp (-o w)

def AuxNs6547 (x : ι → ℚ) (V : Matrix κ ι ℚ) (ε : ℝ) (θ : κ → ℚ) : Prop :=
  ∀ w c, AuxNs3116 w 1 x (c ᵥ* V) → aux_sym_5179 w (c ⬝ᵥ θ) ≤ w.elim ε fun _ => 1

def matrixDef_6 (x : ι → ℚ) (V : Matrix κ ι ℚ) (ε : ℝ) : Prop := ∃ θ, θ ≠ 0 ∧ AuxNs6547 x V ε θ

def AuxNs4713 (x : ι → ℚ) (V : Matrix κ ι ℚ) (ε : ℝ) : Prop :=
  ∃ e : Matrix κ κ ℚ, e.det ≠ 0 ∧ ∀ w i, AuxNs3116 w ε x ((e * V) i)

def matrixDef_211 {F : Type} [Field F] (x : ι → F) (V : Matrix κ ι F) (I : κ → ι) : Matrix κ κ F :=
  Matrix.of fun a b => V a (I b) / x (I b)
end

def matrixDef_95 (ι : Type) : Matrix Empty ι ℚ := 0

def AuxNs4600 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (x : ι → ℚ), (∀ l, x l ≠ 0) →
  (∃ M : Option Nat.Primes → Matrix ι ι ℚ, (Set.range M).Finite ∧ ∀ w, (M w).det ≠ 0 ∧
    ∀ u, AuxNs3116 w 1 x u ↔ ∀ l, aux_sym_5179 w ((u ᵥ* M w) l) ≤ 1) ∧
  ∀ w ε u, (AuxNs3116 w ε x u → ∀ l, (aux_sym_5179 w (x l) ≤ 1 → aux_sym_5179 w (u l) ≤ w.elim ε fun _ => 1) ∧
      aux_sym_5179 w (u l / x l) ≤ w.elim ε fun q => ((q : ℕ) : ℝ)) ∧
    ((∀ l, aux_sym_5179 w (u l / x l) ≤ 1) → AuxNs3116 w 1 x u)

def auxDef_5383 : Prop := ∀ (F ι κ : Type) [Field F] [Fintype ι] [Fintype κ] [DecidableEq κ] (w : AbsoluteValue F ℝ)
  (x : ι → F) (V : Matrix κ ι F), (∀ l, x l ≠ 0) → LinearIndependent F V.row →
    ∃ I, (matrixDef_211 x V I).det ≠ 0 ∧ ∀ a l, w (((matrixDef_211 x V I)⁻¹ * V) a l / x l) ≤ 1

def matrixDetDef_27 : Prop := (∀ (ι ι' κ κ' β β' : Type) [Fintype κ] [Fintype κ'] [Fintype β] [Fintype β'] [DecidableEq β]
    [DecidableEq β'] (x' : ι' → ℚ) (j : ι → ι') (V : Matrix κ ι ℚ) (U : Matrix β ι ℚ) (V' : Matrix κ' ι' ℚ)
    (U' : Matrix β' ι' ℚ) (P : Matrix κ' κ ℚ) (Q : Matrix β' κ ℚ) (R : Matrix β' β' ℚ) (e : β' ≃ β) (G G' : ℝ), G' ≤ G →
    V'.submatrix id j = P * V → U'.submatrix id j = Q * V + R * U.submatrix e id → R.det ≠ 0 →
      AuxNs6593 (x' ∘ j) V U G → AuxNs6593 x' V' U' G') ∧
  ∀ (ι κ : Type) [Fintype κ] [DecidableEq κ] (x : ι → ℚ) (V : Matrix κ ι ℚ) (G : ℝ),
    (AuxNs6593 x V (matrixDef_95 ι) G ↔ G ≤ 0) ∧ (AuxNs6593 x (matrixDef_95 ι) V G → matrixDetLogDef x V G)

def AuxNs2024 : Prop := ∀ (ι κ μ β : Type) [Fintype ι] [Fintype κ] [Fintype μ] [Fintype β] [DecidableEq μ] [DecidableEq β]
  (x : ι → ℚ) (V : Matrix κ ι ℚ) (W : Matrix μ ι ℚ) (U : Matrix β ι ℚ) (G G' : ℝ), (∀ l, x l ≠ 0) →
  LinearIndependent ℚ (fromRows (fromRows V W) U).row → AuxNs6593 x (fromRows V W) U G → AuxNs6593 x V W G' →
    AuxNs6593 x V (fromRows W U) (G + G' - 4 * (card κ + card μ + card β + 1 : ℕ) ^ 2)

def matrixDetExpDef_3 : Prop := ∀ (ι κ β : Type) [Fintype κ] [Fintype β] [DecidableEq β] (x : ι → ℚ) (V : Matrix κ ι ℚ)
  (U : Matrix β ι ℚ) (B : Matrix β β ℚ) (b : Option Nat.Primes → ℝ), B.det ≠ 0 → (Function.support b).Finite →
  (∀ w c c' y y', AuxNs3116 w 1 x (c ᵥ* V + y ᵥ* U) → AuxNs3116 w 1 x (c' ᵥ* V + y' ᵥ* U) →
    aux_sym_5179 w (y ⬝ᵥ B *ᵥ y') ≤ Real.exp (b w)) → AuxNs6593 x V U (-(card β / 2 * ∑ᶠ w, b w) - card β ^ 2)

def AuxNs6074 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq κ] (x : ι → ℚ) (V : Matrix κ ι ℚ) (ε : ℝ),
  (∀ l, x l ≠ 0) → LinearIndependent ℚ V.row → 0 < ε → matrixDef_6 x V ε ∨ AuxNs4713 x V (12 ^ card κ / ε)

def matrixDetExpDef_5 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq κ] (x : ι → ℚ) (V : Matrix κ ι ℚ) (θ : κ → ℚ)
  (G Λ : ℝ), (∀ l, x l ≠ 0) → 0 ≤ Λ → AuxNs6547 x V (Real.exp Λ) θ → ¬ AuxNs6593 x (matrixDef_95 ι) V G → ∀ I,
  (matrixDef_211 x V I).det ≠ 0 → logHeight ((matrixDef_211 x V I)⁻¹ *ᵥ θ) ≤ G + 2 * ∑ l, logHeight₁ (x l) + Λ + card κ ^ 2

def logFinsetSumDef_13 : Prop := ∀ (ι : Type) [Fintype ι] (x : ι → ℚ) (R : ℕ), ∃ S : Finset Nat.Primes,
  (∀ q ∉ S, ∀ l, |padicValRat q (x l)| ≤ R) ∧ R * ∑ q ∈ S, Real.log (q : ℕ) ≤ 2 * ∑ l, logHeight₁ (x l)

def AuxNs2165 : Prop := aux_sym_66.AuxNs1230 → matrixDetDef_27
def AuxNs1738 : Prop := aux_sym_66.AuxNs1230 → AuxNs4600 → AuxNs2024
def AuxNs4524 : Prop := aux_sym_66.AuxNs1230 → matrixDetExpDef_3
def AuxNs6576 : Prop := aux_sym_66.AuxNs1230 → matrixDetCardDef_4 → AuxNs4600 → auxDef_5383 → AuxNs6074
def AuxNs2356 : Prop := aux_sym_66.AuxNs1230 → AuxNs4600 → matrixDetExpDef_5

end aux_sym_5167.V.AuxNs1303
