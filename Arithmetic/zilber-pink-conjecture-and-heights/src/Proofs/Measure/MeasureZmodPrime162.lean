module

public import Proofs.Measure.MeasureIntegrableIntegral113

public import Proofs.Measure.MeasureZmodPrimeLe38

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (aux_sym_8286)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256

open aux_sym_10020 AuxNs355

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p}

def zmodFinsetDef_2 (W : zmodPrimeDef_17 p) (n : ℕ) {σ : Type} [Fintype σ] (E : σ → aux_sym_1797 → ZMod (p ^ n)) : W.M.F :=
  aux_sym_4518 Finset.univ fun α => aux_sym_6141 W n (E α)

def aux_sym_378 {R σ : Type} [CommRing R] [Fintype σ] (a : σ → R) (E : σ → aux_sym_1797 → R) : aux_sym_1797 → R :=
  fun ω => ∑ α, a α * E α ω

def aux_sym_623 {n : ℕ} {σ : Type} [Fintype σ] (i : ℕ) (a : σ → ZMod (p ^ n))
    (E : σ → aux_sym_1797 → ZMod (p ^ n)) : aux_sym_1797 → ZMod p :=
  aux_sym_378 (fun α => aux_sym_1611 p 0 (a α)) fun α => aux_sym_1611 p i ∘ E α

def aux_sym_5829 {n : ℕ} (q y : aux_sym_6687 W n) (E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)) (s : OnePoint (ZMod p)) : W.M.F :=
  q (aux_sym_4010 E₁ E₂ s) ⊞₂ y (aux_sym_8286 E₁ E₂ s)

def zmodDef_213 (D : AuxNs413 W) (η l : ℝ) (j : ℕ) (E₁ E₂ : aux_sym_1797 → ZMod (p ^ (j + 1))) : W.M.F :=
  (aux_sym_8376 D η l j).up (j + 1) E₁ ⊞₂ (aux_sym_8376 D η l j).up (j + 1) E₂

def zmodNnrealFinsetDef_14 (D : AuxNs413 W) (η l : ℝ) (j : ℕ) (γ : ℝ → ℝ≥0) (C : Finset (OnePoint (ZMod p)))
    (E₁ E₂ : aux_sym_1797 → ZMod (p ^ (j + 1))) (s : OnePoint (ZMod p)) : W.M.F :=
  aux_sym_312 p C (fun v => D.aux_sym_2265 (γ * (1 - aux_sym_6937 η l)) (aux_sym_4010 (aux_sym_1611 p 0 ∘ E₁) (aux_sym_1611 p 0 ∘ E₂) v)) s ⊞₂
    aux_sym_312 p C (fun v => D.aux_sym_2265 (γ * aux_sym_6937 η l) (aux_sym_4010 (aux_sym_1611 p j ∘ E₁) (aux_sym_1611 p j ∘ E₂) v)) s

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
