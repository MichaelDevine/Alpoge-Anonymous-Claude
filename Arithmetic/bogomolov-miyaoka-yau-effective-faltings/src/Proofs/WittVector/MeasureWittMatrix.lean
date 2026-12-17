import Proofs.WittVector.WittMvpolyMatrix32
import Proofs.Measure.MeasureZmodPrime4

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs6222
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs4096 aux_sym_4249.AuxNs4096.AuxNs5507 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (zmodPrimeDef_17)

section Frame
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime]

def aux_decl_863 : G.AuxStruct196 dep → G.AuxStruct196 dep → AuxNs265 p := fun α => Pi.single α 1

variable {dep p} [NeZero p] {W : zmodPrimeDef_17 p} {n : ℕ}

def zmodFinsetDef_25 (ξ : matrixZmodNnrealDef_2 W n) (E : G.AuxStruct196 dep → aux_sym_1797 → ZMod (p ^ n)) (z : ι → AuxNs265 p) (T : Finset ι) (a : ℝ) :
    W.M.Sub Unit :=
  auxDef_2123 ξ E (aux_decl_863 dep p) 1 ⟨z, aux_sym_4076 (aux_sym_325 dep T), 0, a⟩
end Frame

section Constants
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)

def wittMatrixZmodDef (n k : ℕ) (s : AuxStruct286) (v₀ σ₀ : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : zmodPrimeDef_17 p) (ζ : AuxNs5297 W n) (ξ : matrixZmodNnrealDef_2 W n) (σ : ℝ) (l : ℝ≥0)
    {A : Type} [Fintype A] [DecidableEq A] (Z : A → aux_sym_1797 → ZMod (p ^ n)) (w : G.AuxStruct196 dep → A → AuxNs265 p) {V : Type}
    (y : V → ι → AuxNs265 p), AuxNs4129 ζ ξ (σ ^ 2) l → AuxNs2909 (fun ω α => Z α ω) → AuxNs564 (Matrix.of w) → σ₀ ≤ σ →
    σ ^ 3 ≤ p → v₀ ≤ evalDef_17 ξ Z w σ s ∧ ∀ x x' : aux_sym_7815 (AuxNs4792 ι V), x.AuxNs366 (AuxNs4792.AuxNs149 k) → x'.AuxNs366 (AuxNs4792.AuxNs149 k) →
      aux_decl_877 x + aux_decl_877 x' ≤ k →
      |AuxStruct315.rel (evalDef_33 ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x)
          (evalDef_33 ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x') -
        evalDef_17 ξ Z w σ s * auxDef_13695 p dep (s.N * σ) y x x'| ≤ 1 / k * evalDef_17 ξ Z w σ s

def wittZmodPrimeDef_3 (n k : ℕ) (s : AuxStruct286) (v₀ σ₀ : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : zmodPrimeDef_17 p) (ζ : AuxNs5297 W n) (ξ : matrixZmodNnrealDef_2 W n) (σ : ℝ) (l : ℝ≥0)
    (E : G.AuxStruct196 dep → aux_sym_1797 → ZMod (p ^ n)) {V : Type} (y : V → ι → AuxNs265 p), AuxNs4129 ζ ξ (σ ^ 2) l →
    AuxNs2909 (fun ω α => E α ω) → σ₀ ≤ σ → σ ^ 3 ≤ p →
    v₀ ≤ evalDef_17 ξ E (aux_decl_863 dep p) σ s ∧ ∀ x x' : aux_sym_7815 (AuxNs4792 ι V), x.AuxNs366 (AuxNs4792.AuxNs149 k) →
      x'.AuxNs366 (AuxNs4792.AuxNs149 k) → aux_decl_877 x + aux_decl_877 x' ≤ k →
      |AuxStruct315.rel (evalDef_33 ξ E (aux_decl_863 dep p) σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x)
          (evalDef_33 ξ E (aux_decl_863 dep p) σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x') -
        evalDef_17 ξ E (aux_decl_863 dep p) σ s * auxDef_13695 p dep (s.N * σ) y x x'| ≤
        1 / k * evalDef_17 ξ E (aux_decl_863 dep p) σ s
end Constants

def AuxNs5939 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι →
  (∀ l, 0 < dep l ∧ dep l ≤ n) → 1 ≤ k →
  ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ 1 → 100 * ((E.aux_sym_5792.aux_sym_5 dep : ℝ) + 1) * ε ≤ 1 → E.aux_sym_5792.aux_sym_10846 (E.aux_sym_5792.aux_sym_5 dep) * k * ε ≤ 1 / k →
  ∀ (A ρ v₀ σ₀ : ℝ) (hA : 0 < A), 0 < v₀ →
  (∀ σ, σ₀ ≤ σ → ∃ P : aux_sym_5591, P.A = A * σ ∧ P.N = ε / A * σ ∧ P.R = ρ * σ ∧ P.ε = ε ∧ P.AuxNs149 (aux_sym_10603 dep) (σ ^ 2) ∧
    v₀ ≤ P.r * volume.real (auxDef_11378 (aux_sym_9450.aux_sym_384 dep) P.N)) →
  wittMatrixZmodDef dep n k ⟨A, ε, hA, hε⟩ (v₀ / 2) (max σ₀ (max 2 (|ρ + ε * (ε / A)| + 2)))

def measureDef_16 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι →
  (∀ l, 0 < dep l ∧ dep l ≤ n) → 1 ≤ k →
  ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ 1 → 100 * ((E.aux_sym_5792.aux_sym_5 dep : ℝ) + 1) * ε ≤ 1 → E.aux_sym_5792.aux_sym_10846 (E.aux_sym_5792.aux_sym_5 dep) * k * ε ≤ 1 / k →
  ∀ (A ρ v₀ σ₀ : ℝ) (hA : 0 < A), 0 < v₀ →
  (∀ σ, σ₀ ≤ σ → ∃ P : aux_sym_5591, P.A = A * σ ∧ P.N = ε / A * σ ∧ P.R = ρ * σ ∧ P.ε = ε ∧ P.AuxNs149 (aux_sym_10603 dep) (σ ^ 2) ∧
    v₀ ≤ P.r * volume.real (auxDef_11378 (aux_sym_9450.aux_sym_384 dep) P.N)) →
  wittZmodPrimeDef_3 dep n k ⟨A, ε, hA, hε⟩ (v₀ / 2) (max σ₀ (max 2 (|ρ + ε * (ε / A)| + 2)))

end aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs6222
