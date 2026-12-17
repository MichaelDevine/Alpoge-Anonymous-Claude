module
public import Mathlib.Data.Real.Basic
public import Mathlib.Logic.Function.Iterate

@[expose] public section

noncomputable section
namespace aux_sym_9833.AuxNs5789

def aux_sym_8356 (γ : ℝ) (om : ℕ → ℝ) (i : ℕ) : ℝ := if i = 0 then om 0 + max γ 0 else om (i - 1)

def auxDef_4841 (γ e : ℝ) (om : ℕ → ℝ) (i : ℕ) : ℝ := max ((aux_sym_8356 γ om i + om i) / 2 - e) 0

def auxDef_2225 (e : ℝ) (om : ℕ → ℝ) (i : ℕ) : ℝ := max ((om i + om (i + 1)) / 2 - e) 0

def aux_sym_153 (γ e : ℝ) (om : ℕ → ℝ) : ℕ → ℝ := fun i => (auxDef_4841 γ e om i + auxDef_2225 e om i) / 2

def aux_sym_338 (γ e : ℝ) (N : ℕ) : ℕ → ℝ := (aux_sym_153 γ e)^[N] 0

end aux_sym_9833.AuxNs5789
