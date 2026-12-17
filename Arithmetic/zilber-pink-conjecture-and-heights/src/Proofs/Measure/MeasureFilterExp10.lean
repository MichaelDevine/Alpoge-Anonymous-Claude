module
public import Proofs.Measure.MeasureTendstoEventually28
public import Proofs.Measure.MeasureEventuallyFilterLe63

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028

open aux_sym_10020
namespace AuxStruct10
variable {R : AuxNs6363} (S : AuxStruct10 R)
def aux_sym_195 : aux_sym_360 → S.AuxNs3926
  | .fin u => (S.aux_exists_lem_194 u).choose
  | .inf u => (S.aux_exists_lem_110 u).choose
def aux_sym_283 (u : ℕ → ℕ) : S.aux_sym_7939 → (S.aux_sym_195 (.fin u)).B := (S.aux_exists_lem_194 u).choose_spec.choose
theorem aux_lem_26901 {u} (h : (aux_sym_360.fin u).AuxNs149 R) : TendstoNhdsFilterStruct u (S.aux_sym_195 (.fin u)) (S.aux_sym_283 u) :=
  ((S.aux_exists_lem_194 u).choose_spec.choose_spec h).2
theorem aux_lem_29949 {u} (h : (aux_sym_360.inf u).AuxNs149 R) : TendstoEventuallyNhdsStruct u (S.aux_sym_195 (.inf u)) :=
  ((S.aux_exists_lem_110 u).choose_spec h).2
theorem aux_sym_8186 : ∀ {𝔭 : aux_sym_360}, 𝔭.AuxNs149 R → (S.aux_sym_195 𝔭).AuxNs263
  | .fin u, h => ((S.aux_exists_lem_194 u).choose_spec.choose_spec h).1
  | .inf u, h => ((S.aux_exists_lem_110 u).choose_spec h).1
def u₀ (R : AuxNs6363) (i : ℕ) : ℕ := ⌈Real.exp (R.J i)⌉₊
def aux_sym_10956 (a c : ℕ → ℕ) (y z : S.X) : ℝ := (S.aux_sym_195 (.inf (u₀ R))).aux_sym_5047 y
  ((S.aux_sym_195 (.inf (u₀ R))).ν ((R.aux_decl_53 fun i => Real.log (c i / a i)).toNNReal • z))
end AuxStruct10

end aux_sym_4249.AuxNs1028
