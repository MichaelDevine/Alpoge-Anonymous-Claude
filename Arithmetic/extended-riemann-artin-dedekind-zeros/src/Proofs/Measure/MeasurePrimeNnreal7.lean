module
public import Proofs.Measure.MeasureZmodPrime76
public import Proofs.Measure.MeasurePrimeNnreal5
public import Proofs.Measure.MeasurePrimeNnreal3
public import Proofs.Measure.MeasurePrimeNnrealEq2
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.Submodule.SubmoduleZmodPrime8
public import Proofs.Measure.MeasureSubmoduleZmodEq8
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Measure.MeasureFilterDistEq13

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs1876
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

namespace MeasurePrimeNs3

theorem finset_lem_76 : DependsOn (aux_sym_225 (p := p) ι r) ((finsetDef_233 (p ^ (0 + 1)) ι (r + 1) : Finset aux_sym_247) : Set aux_sym_247) := by
  intro ω ω' h
  funext l
  exact of_finset_lem_47 (p := p) (m := 0) (ι := ι) (l := (l : ℕ))
    (I := finsetDef_233 (p ^ (0 + 1)) ι (r + 1)) (Finset.mem_image.2 ⟨l, Finset.mem_range.2 l.isLt, rfl⟩) h

theorem aux_lem_18336 (hW : aux_sym_9833.auxDef_5356) (hUo : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (h_step_6258 : AuxNs149 p (aux_sym_9676 U) lam) (v : AuxNs269) :
    AuxNs6681 (finsetDef_233 (p ^ (0 + 1)) ι (r + 1)) (aux_sym_283 S U lam ι r v) := by
  have h1 : AuxNs6681 (finsetDef_233 (p ^ (0 + 1)) ι (r + 1)) (zmodDef_159 S 1 (auxDef_280 r 1 (aux_sym_9676 U)) (aux_sym_225 ι r) v) :=
    aux_sym_34.aux_sym_7447 (aux_lem_4526 S (aux_lem_3949 hW hUo hUI) aux_lem_29704 v) finset_lem_76
  have h2 := (S.aux_lem_12406 (ι := ι) h_step_6258 0 (r + 1)).2.2
  exact (of_finset_lem_31 _).1.box _ h1 _ ((of_finset_lem_31 _).1.smul _ _ h2)

theorem aux_lem_28849 (hW : aux_sym_9833.auxDef_5356) (hUo : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (h_step_6258 : AuxNs149 p (aux_sym_9676 U) lam) (v : AuxNs269) :
    AuxNs3846 (aux_sym_283 S U lam ι r v) := by
  obtain ⟨h_step_19063, hN, hL⟩ := S.aux_lem_12406 (ι := ι) h_step_6258 0 (r + 1)
  have h_step_45742 : AuxNs6681 (finsetDef_233 (p ^ (0 + 1)) ι (r + 1)) (S.aux_sym_10777 (aux_sym_9676 U) ι (low p 0 (r + 1))) :=
    MeasureSubmoduleNs3.aux_lem_9831 S h_step_6258.pf le_rfl
  have h_step_46842 : AuxNs3846 (S.aux_sym_10777 (aux_sym_9676 U) ι (low p 0 (r + 1))) := by
    rw [MeasureSubmoduleNs3.finset_lem_34 S h_step_6258.pf]
    exact (MeasureSubmoduleNs3.finset_lem_12 (fun l => MeasureSubmoduleNs3.aux_lem_6546 S h_step_6258.pf (MeasureSubmoduleNs3.aux_lem_19671 l)) (r + 1)).1
  exact (of_nnreal_lem_262 (AuxNs2796.aux_lem_10851 h_step_19063) ⟨hN, ⟨_, hL⟩⟩ ⟨h_step_46842, ⟨_, h_step_45742⟩⟩
    (aux_lem_11483 S (aux_lem_3949 hW hUo hUI) aux_lem_29704 v) (aux_lem_14290 S hW hUo hUI h_step_6258 v) _).1

end MeasurePrimeNs3

open MeasurePrimeNs3 in
theorem aux_lem_1993 (hW : aux_sym_9833.auxDef_5356) (hUo : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (h_step_6258 : AuxNs149 p (aux_sym_9676 U) lam)
    {u v : AuxNs269} (huv : AuxNs269.aux_sym_205 p u ≠ AuxNs269.aux_sym_205 p v) {y : W.M.F}
    (hy : (aux_sym_788.aux_decl_51 (finsetDef_233 (p ^ (0 + 1)) ι (r + 1))).aux_sym_10349 W y) :
    aux_sym_6440.AuxNs5301 (aux_sym_283 S U lam ι r u) (aux_sym_283 S U lam ι r v) y :=
  (aux_eq_zero_lem_1848 (aux_lem_28620 S hW hUo hUI h_step_6258 huv)
    ⟨aux_lem_28849 S hW hUo hUI h_step_6258 u, AuxNs2796.iff_of_finset_lem_6.2 (aux_lem_18336 S hW hUo hUI h_step_6258 u)⟩
    ⟨aux_lem_28849 S hW hUo hUI h_step_6258 v, AuxNs2796.iff_of_finset_lem_6.2 (aux_lem_18336 S hW hUo hUI h_step_6258 v)⟩ hy).1

end aux_sym_10207.AuxNs829.AuxNs1876
