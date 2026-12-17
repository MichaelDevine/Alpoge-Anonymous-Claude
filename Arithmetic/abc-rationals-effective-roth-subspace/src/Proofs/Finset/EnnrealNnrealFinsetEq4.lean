import Proofs.Metric.CoprimeDistLog2
import Proofs.Measure.MeasureIntegrableMatrixDefs
import Proofs.Measure.MeasureMatrixTendsto7
import Proofs.General.LogEnnrealNnreal2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4781.AuxNs4466
open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_10020

section h_step_17222
variable {T : aux_sym_223} {Γ : Type} [Group Γ] (a : T.AuxStruct247 Γ) (g : Γ)

private theorem aux_eq_lem_10584 {S n : T.Sub Unit} (hS : S ∈ T.C Unit) (hn : n ∈ T.C Unit) :
    T.aux_sym_6907 (a.app g S) (a.app g n) = T.aux_sym_6907 S n := by
  unfold aux_sym_223.aux_sym_6907 aux_sym_223.aux_sym_204
  congr 1
  funext φ
  simp only [AuxStruct26.Sub.aux_eq_lem_16223]
  have hp := T.aux_sym_7336 (-φ) _ hS
  have hi := (T.C Unit).inf_mem hn hp
  rw [← a.aux_sym_9569 g (-φ) S hS, ← a.aux_decl_208 g hn hp, a.rel g _ hi _ hS, a.rel g _ hS _ hi]

private theorem eq_of_finset_lem_34 {α : Type} (s : Finset α) (f : α → T.Sub Unit)
    (hf : ∀ i, f i ∈ T.C Unit) :
    s.sup (fun i => a.app g (f i)) = a.app g (s.sup f) ∧ s.sup f ∈ T.C Unit := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨(a.aux_decl_417 g).symm, T.bot_mem' Unit⟩
  | insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, ih.1, a.sup g _ (hf i) _ ih.2]
    exact ⟨rfl, (T.C Unit).sup_mem (hf i) ih.2⟩

private theorem aux_eq_lem_5678 (φ : ℝ) {S : T.Sub Unit} (hS : S ∈ T.C Unit) :
    T.aux_sym_3054 φ (a.app g S) = a.app g (T.aux_sym_3054 φ S) := by
  unfold aux_sym_223.aux_sym_3054
  rw [a.sup g _ hS _ (T.aux_sym_7336 _ _ aux_sym_223.aux_mem_lem_2553), a.aux_eq_lem_2090]

end h_step_17222

private theorem aux_sym_5596 (A : aux_sym_279) (q : Nat.Primes) (S : A.M.Sub Unit) :
    A.aux_sym_2528 q S ∈ (A.pl q).T.C Unit :=
  (A.fld_288 q S).1.1

private theorem aux_eq_lem_13145 (A : aux_sym_279) (q : Nat.Primes) (g : aux_sym_4202 aux_sym_247) (n : A.X q)
    (S : A.M.Sub Unit) : A.aux_sym_7820 q (auxDef_12378 A g S) (g • n) = A.aux_sym_7820 q S n := by
  unfold aux_sym_279.aux_sym_7820 auxDef_12378
  rw [← A.fld_1185 q g Unit S]
  exact aux_eq_lem_10584 (A.aux_sym_2198 q) g (aux_sym_5596 A q S) ((A.pl q).T.fld_1412 Unit n.pt.2)

private theorem aux_eq_lem_8615 (A : aux_sym_279) (q : Nat.Primes) (g : aux_sym_4202 aux_sym_247) (y z : A.M.F) :
    A.aux_sym_139 q (A.toAuxStruct53.aux_sym_192 g y) (A.toAuxStruct53.aux_sym_192 g z) = A.aux_sym_139 q y z := by
  unfold aux_sym_279.aux_sym_139
  congr 1
  funext c
  refine congrArg ENNReal.toReal (iInf_congr fun s => ?_)
  rw [← A.toAuxStruct53.aux_eq_lem_10995]
  simp only [AuxStruct53.aux_sym_4406, ← map_inf, ← A.fld_1185 q g Unit]
  have h := eq_of_finset_lem_34 (A.aux_sym_2198 q) g s (fun a => A.aux_sym_2528 q (y.step a ⊓ z.step (c - a)))
    fun _ => aux_sym_5596 A q _
  rw [h.1, (A.aux_sym_2198 q).rel g _ (aux_sym_5596 A q _) _ h.2]

theorem aux_lem_18608 : auxDef_10527 := by
  intro A d q g n
  refine ⟨aux_eq_lem_13145 A q g n, fun S hS => ?_, fun y hy => ?_, aux_eq_lem_8615 A q g⟩
  · rw [auxDef_9464, auxDef_9464, aux_eq_lem_13145, auxDef_12378, d.act g S hS]
  · rw [logDef_98, logDef_98, d.aux_eq_lem_5493 g hy, (A.aux_eq_lem_8588 q g y y n).2]

private theorem aux_lem_9882 (A : aux_sym_279) (ℓ : Nat.Primes) (g : aux_sym_4202 aux_sym_247) (φ : ℝ)
    (U U' : A.M.Sub Unit) :
    AuxNs6456.auxDef_12955 ℓ φ (auxDef_12378 A g U) (auxDef_12378 A g U') =
      AuxNs6456.auxDef_12955 ℓ φ U U' := by
  have hU' := aux_sym_5596 A ℓ U'
  have hW : (A.pl ℓ).T.aux_sym_3054 φ (A.aux_sym_2528 ℓ U') ∈ (A.pl ℓ).T.C Unit :=
    ((A.pl ℓ).T.C Unit).sup_mem hU' ((A.pl ℓ).T.aux_sym_7336 _ _ aux_sym_223.aux_mem_lem_2553)
  unfold AuxNs6456.auxDef_12955 auxDef_12378
  rw [← A.fld_1185 ℓ g Unit U, ← A.fld_1185 ℓ g Unit U', aux_eq_lem_5678 (A.aux_sym_2198 ℓ) g φ hU',
    (A.aux_sym_2198 ℓ).rel g _ (aux_sym_5596 A ℓ U) _ hW]

theorem aux_sym_1722 : auxDef_11355 := fun A g m φ U U' =>
  Finset.sum_congr rfl fun ℓ _ => by rw [aux_lem_9882]

end aux_sym_4781.AuxNs4466
