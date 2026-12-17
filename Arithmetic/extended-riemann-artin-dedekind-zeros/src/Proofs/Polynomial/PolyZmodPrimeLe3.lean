module
public import Proofs.Measure.MeasureIntegrablePolyEq

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs1905
open aux_sym_4249 aux_sym_4249.aux_sym_10033 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} (aux_sym_7932 p)}

theorem aux_lem_6805 (f g : (ZMod p)[X]) (hfg : IsCoprime f g) (hδ : 1 ≤ aux_sym_6382 f g) {ξ : aux_sym_3096 p M}
    (hξ : ξ.AuxNs1207) :
    ∃ η : aux_sym_3096 p M, η.AuxNs1207 ∧ (∀ s, η.aux_sym_347 s = ξ.aux_sym_347 (aux_decl_216 f g s)) ∧ η.aux_sym_92 ≤ aux_sym_6382 f g * ξ.aux_sym_92 ∧
      (∀ (s : OnePoint (aux_sym_7932 p)) (z : M.F),
        (zmodDef_205 f g s : ℝ) * AuxNs4528.aux_sym_281 (aux_decl_216 f g s) z ξ ≤ AuxNs4528.aux_sym_281 s ((zmodDef_205 f g s : ℝ≥0) • z) η) ∧
      (∀ u : M.F, aux_sym_6129 (AuxNs4528.aux_sym_2745 _ u) η = aux_sym_6129 (AuxNs4528.aux_sym_2745 _ u) ξ) ∧ aux_sym_2804 η = aux_sym_2804 ξ :=
  ⟨auxDef_8607 f g hfg hδ ξ, aux_lem_1894 f g hfg hδ hξ, aux_eq_lem_6561 f g hfg hδ ξ, aux_le_lem_9186 f g hfg hδ hξ,
    nnreal_le_lem_9 f g hfg hδ hξ, aux_eq_lem_11822 f g hfg hδ ξ, aux_eq_lem_2498 f g hfg hδ ξ⟩

end aux_sym_10207.AuxNs1905
