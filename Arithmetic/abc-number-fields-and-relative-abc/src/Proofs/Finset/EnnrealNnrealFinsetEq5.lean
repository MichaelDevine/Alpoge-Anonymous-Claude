import Proofs.Metric.CoprimeDistLog3
import Proofs.Measure.MeasureIntegrableMatrixDefs
import Proofs.Measure.MeasureMatrixTendsto7

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs124
open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_10020

section h_step_17222
variable {T : aux_sym_223} {Γ : Type} [Group Γ] (a : T.AuxStruct247 Γ) (g : Γ)

theorem aux_eq_lem_16376 {S n : T.Sub Unit} (hS : S ∈ T.C Unit) (hn : n ∈ T.C Unit) :
    T.aux_sym_6907 (a.app g S) (a.app g n) = T.aux_sym_6907 S n := by
  unfold aux_sym_223.aux_sym_6907
  congr 1
  funext φ
  simp only [AuxStruct26.Sub.aux_eq_lem_16223]
  have hp : T.aux_sym_9569 (-φ) S ∈ T.C Unit := T.aux_sym_7336 _ _ hS
  have hi : n ⊓ T.aux_sym_9569 (-φ) S ∈ T.C Unit := (T.C Unit).inf_mem hn hp
  rw [← a.aux_sym_9569 g (-φ) S hS, ← a.aux_decl_208 g hn hp]
  unfold aux_sym_223.aux_sym_204
  rw [a.rel g _ hi _ hS, a.rel g _ hS _ hi]

theorem eq_of_finset_lem_25 {α : Type} (s : Finset α) (f : α → T.Sub Unit) (hf : ∀ i, f i ∈ T.C Unit) :
    s.sup (fun i => a.app g (f i)) = a.app g (s.sup f) ∧ s.sup f ∈ T.C Unit := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty]
    exact ⟨(a.aux_decl_417 g).symm, T.bot_mem' Unit⟩
  | insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, ih.1, a.sup g _ (hf i) _ ih.2]
    exact ⟨rfl, (T.C Unit).sup_mem (hf i) ih.2⟩

end h_step_17222

theorem aux_mem_lem_2676 (A : aux_sym_279) (q : Nat.Primes) (S : A.M.Sub Unit) : A.aux_sym_2528 q S ∈ (A.pl q).T.C Unit :=
  (A.fld_288 q S).1.1

theorem aux_eq_lem_11564 (A : aux_sym_279) (q : Nat.Primes) (g : aux_sym_4202 aux_sym_247) (n : A.X q) (S : A.M.Sub Unit) :
    A.aux_sym_7820 q (aux_decl_657 A g S) (g • n) = A.aux_sym_7820 q S n := by
  unfold aux_sym_279.aux_sym_7820 aux_decl_657
  rw [← A.fld_1185 q g Unit S]
  exact aux_eq_lem_16376 (A.aux_sym_2198 q) g (aux_mem_lem_2676 A q S) ((A.pl q).T.fld_1412 Unit n.pt.2)

theorem aux_eq_lem_14805 (A : aux_sym_279) (q : Nat.Primes) (g : aux_sym_4202 aux_sym_247) (y z : A.M.F) :
    A.aux_sym_139 q (A.toAuxStruct53.aux_sym_192 g y) (A.toAuxStruct53.aux_sym_192 g z) = A.aux_sym_139 q y z := by
  unfold aux_sym_279.aux_sym_139
  congr 1
  funext c
  refine congrArg ENNReal.toReal (iInf_congr fun s => ?_)
  rw [← A.toAuxStruct53.aux_eq_lem_10995]
  simp only [AuxStruct53.aux_sym_4406, ← map_inf, ← A.fld_1185 q g Unit]
  have h := eq_of_finset_lem_25 (A.aux_sym_2198 q) g s (fun a => A.aux_sym_2528 q (y.step a ⊓ z.step (c - a))) fun a =>
      aux_mem_lem_2676 A q _
  rw [h.1, (A.aux_sym_2198 q).rel g _ (aux_mem_lem_2676 A q _) _ h.2]

theorem aux_lem_18777 : AuxNs475 := by
  intro A d q g n
  refine ⟨fun S => aux_eq_lem_11564 A q g n S, fun S hS => ?_, fun y hy => ?_, fun y z =>
      aux_eq_lem_14805 A q g y z⟩
  · unfold AuxNs3026
    rw [aux_eq_lem_11564, aux_decl_657, d.act g S hS]
  · unfold logDef_120
    rw [d.aux_eq_lem_5493 g hy, (A.aux_eq_lem_8588 q g y y n).2]

end aux_sym_5167.E.AuxNs124
