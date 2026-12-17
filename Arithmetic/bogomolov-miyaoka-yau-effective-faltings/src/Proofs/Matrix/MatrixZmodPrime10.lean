import Proofs.Matrix.MatrixZmodPrime4

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs1517
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs4096 aux_sym_4249.AuxNs4096.AuxNs5507 aux_sym_5167.aux_sym_10058 aux_sym_10020

def primeEventuallyFilterDef_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] {m : ℕ} {Ω M : aux_sym_3844.{0} (aux_sym_1256.aux_sym_7932 p)} {κ : ℝ}
  (X : AuxNs2134 m Ω κ) {Φ : Ω.toAuxStruct26.Hom M.toAuxStruct26} (h : aux_sym_3844.AuxNs2400 Φ), p ≠ 2 →
    ∃ c : ℝ, ∀ᶠ D in atTop, ∃ u : AuxNs6210 (n := m + 1) (fun z => (X.aux_sym_3472 z).map h) D c,
      ∀ ξ, u.U ξ = aux_decl_711 (fun z => (X.aux_sym_3472 z).map h) D ξ

def zmodPrimeCardDef : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : aux_sym_1256.zmodPrimeDef_17 p) (n : ℕ) (ζ : AuxNs5297 W n)
  (κ : ℝ) {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ) (E : σ × Bool → aux_sym_1797 → ZMod (p ^ n)) (d : AuxStruct249 ζ κ j E)
  (D c : ℕ) (u : ∀ β, AuxNs6210 (d.aux_decl_299 β) D c),
    ∃ w : AuxNs4275 d.aux_sym_3431 D (Fintype.card σ * c), ∀ ξ, (w.U ξ).1 = finsetProdDef_26 fun β => ((u β).U (ξ β)).1

def AuxNs921 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (y : ι → AuxNs265 p), AuxNs564 (Matrix.of (G.aux_sym_53 dep y fun α : G.AuxStruct196 dep => Pi.single α (1 : AuxNs265 p)))

def matrixZmodPrimeDef_14 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : aux_sym_1256.zmodPrimeDef_17 p) (n : ℕ) (ζ : AuxNs5297 W n)
  (ξ : matrixZmodNnrealDef_2 W n) (κ : ℝ) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (E : G.AuxStruct196 dep → aux_sym_1797 → ZMod (p ^ n))
  (y : ι → AuxNs265 p) (hj : ∀ β : aux_sym_9450.aux_sym_384 dep, β.1.2 < n), MatrixZmodNnrealStruct ζ ξ κ → AuxNs2909 (fun ω α => E α ω) →
    AuxNs564 (Matrix.of (G.aux_sym_53 dep y fun α : G.AuxStruct196 dep => Pi.single α (1 : AuxNs265 p))) →
    matrixZmodFinsetDef_2 ξ E y ∅ = 0 ∧ ∀ (β : aux_sym_9450.aux_sym_384 dep) (T : Finset (aux_sym_9450.aux_sym_384 dep)), β ∉ T →
      matrixZmodFinsetDef_2 ξ E y (insert β T) =
        ξ E (matrixDef_179 β (y β.1.1)) (Pi.single ((), ⟨β.1.2, hj β⟩) 1) ⊞₂ matrixZmodFinsetDef_2 ξ E y T

def AuxNs3582 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : aux_sym_1256.zmodPrimeDef_17 p) (n : ℕ) (ζ : AuxNs5297 W n) (κ : ℝ)
  {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ) (E : σ × Bool → aux_sym_1797 → ZMod (p ^ n)) (d : AuxStruct249 ζ κ j E) (D : ℕ)
  (c : ℝ) (u : ∀ β, AuxNs6210 (d.aux_decl_299 β) D c) (ξ : aux_sym_9450.aux_sym_3628 p σ (aux_sym_7328 p)) (t : σ → W.M.F) (cone : Finset σ → W.M.F)
  (ε : ℝ), cone ∅ = 0 → (∀ β T, β ∉ T → cone (insert β T) = t β ⊞₂ cone T) →
    (∀ β, AuxNs4561 ((u β).U (ξ β)).1 (d.aux_decl_299 β 0).up (t β) ε) →
    ∀ T, AuxNs4561 (finsetProdDef_26 fun β => ((u β).U (ξ β)).1) (aux_sym_7006 ζ j E 0 (aux_sym_4076 T) 0) (cone T) (T.card * ε)

def auxDef_11087 : Prop :=
  primeEventuallyFilterDef_2 → zmodPrimeCardDef → AuxNs921 → matrixZmodPrimeDef_14 → AuxNs3582 → wittZmodPrimeDef_5

end aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs1517
