module
public import Proofs.Measure.MeasurableMeasureLinIndep2
public import Proofs.Measure.MeasureSubmoduleLinIndep7
public import Proofs.Measure.MeasureIntegrableIntegralDefs14
public import Proofs.Measure.MeasureZmodPrime153
public import Proofs.ZMod.AlgHomZmodPrime4
public import Proofs.Measure.MeasureLinIndepZmodEq3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256

variable {p : ℕ} [Fact p.Prime]

theorem eq_of_zmod_lem_208 (v : ZMod p) :
    aux_sym_198 p (Function.Embedding.refl ℕ) (e p 0 + v • e p 1) = fun ω => aux_sym_271 p 0 ω + v * aux_sym_271 p 1 ω := by
  rw [aux_lem_32335, aux_eq_lem_4425]
  simp only [e, finsupp_eq_lem_8]
  rfl

theorem ne_zero_of_zmod_lem_21 (v : ZMod p) : (e p 0 + v • e p 1 : auxDef_270 p) ≠ 0 := by
  intro h
  have := congrArg (fun f : auxDef_270 p => f 0) h
  simp [e] at this

theorem aux_lem_14401 (v : ZMod p) : AuxNs2909 fun ω => aux_sym_271 p 0 ω + v * aux_sym_271 p 1 ω := by
  rw [← eq_of_zmod_lem_208]
  exact aux_sym_2444.aux_lem_22160 (ne_zero_of_zmod_lem_21 v)

theorem aux_lem_27706 : AuxNs2909 (aux_sym_352 (aux_sym_271 p 0) (aux_sym_271 p 1)) := by
  have h := aux_sym_2444.aux_lem_10183 (p := p) (ι := Function.Embedding.refl ℕ) aux_sym_2444.lin_indep_zmod_lem_2
  simpa only [e, finsupp_eq_lem_8, Function.Embedding.refl_apply] using h

theorem zmod_of_nnreal_lem_22 {W : zmodPrimeDef_17 p} [W.IsDense] (D : AuxNs413 W) {γ : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) (v : ZMod p) :
    AuxNs5099.aux_sym_378 (D.B (Function.Embedding.refl ℕ)) γ (v : OnePoint (ZMod p)) =
      D.aux_sym_2265 γ fun ω => aux_sym_271 p 0 ω + v * aux_sym_271 p 1 ω := by
  show (D.B (Function.Embedding.refl ℕ)).F γ (e p 0 + v • e p 1) = _
  rw [D.link _ γ _ hγ (ne_zero_of_zmod_lem_21 v), eq_of_zmod_lem_208]

end aux_sym_9833
