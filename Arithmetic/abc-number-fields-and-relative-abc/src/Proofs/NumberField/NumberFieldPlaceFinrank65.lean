import Mathlib

section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def placeISupDef_2 (w : InfinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, w (x i)

def placeISupDef (v : FinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, v (x i)

def auxDef_2074 (x : Fin n → K) : ℝ :=
  (∏ w : InfinitePlace K, placeISupDef_2 w x ^ w.mult) * ∏ᶠ v : FinitePlace K, placeISupDef v x

def aux_decl_372 (x : Fin n → K) : ℝ := Real.log (auxDef_2074 x) / (Module.finrank ℚ K : ℝ)

def aux_sym_9179 (l : Fin n → K) : ℝ := aux_decl_372 (Fin.cons 1 l : Fin (n + 1) → K)

def aux_sym_2782 {R : ℕ} (L : Fin R → Fin n → K) : ℝ := ⨆ r : Fin R, aux_sym_9179 (L r)

def placeIdealFinsetDef (T : Finset (FinitePlace K)) : ℝ :=
  ∏ v ∈ T, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)

def aux_sym_260 {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K)) : ℝ :=
  1 + aux_sym_2782 L + Real.log |(discr K : ℝ)| + Real.log (placeIdealFinsetDef T)

end aux_sym_5167.AuxNs191.AuxNs380
