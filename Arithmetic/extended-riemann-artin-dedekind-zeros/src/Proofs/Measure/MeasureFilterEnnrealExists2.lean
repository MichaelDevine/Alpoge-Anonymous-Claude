module
public import Proofs.Measure.MeasureEventuallyFilterLe51
public import Proofs.Measure.MeasureZmodEventuallyEq7
import Proofs.Measure.MeasureZmodEventually11
import Proofs.Measure.MeasureZmodFilterExists

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020

variable {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {n C₀ : ℕ} (hA : aux_decl_646 d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem aux_exists_lem_498 {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, AuxNs4656 d n C₀ j a c → AuxNs21 d n C₀ j a' C' :=
  AuxNs423.aux_sym_105 hA h₀ hj a'
theorem aux_exists_lem_459 {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, AuxNs21 d n C₀ j a c → AuxNs258 d n C₀ j a' C' :=
  AuxNs423.aux_sym_162 hA h₀ hj a'
theorem aux_exists_lem_189 {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ,
      AuxNs258 d n C₀ j a c → AuxNs4656 d n C₀ j a c → AuxNs391 d n C₀ j a' C' :=
  AuxNs423.aux_decl_324 hA h₀ hj a'
theorem aux_exists_lem_465 {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, AuxNs391 d n C₀ j a c → AuxNs4656 d n C₀ (j + 1) a' C' :=
  AuxNs423.aux_sym_9019 hA h₀ hj a'
set_option linter.unusedSectionVars false in
theorem aux_lem_16889 (a : ℕ) : AuxNs4656 d n C₀ 0 a 0 :=
  AuxNs423.aux_lem_14273 hA a

end aux_sym_4249.aux_sym_1256
