module
public import Proofs.Measure.MeasureMatrixDet16
import Proofs.Measure.MeasureFilterDist28
import Proofs.Measure.MeasureFilterDistEqZero3
import Proofs.Metric.DistNnrealEq8
import Proofs.Measure.MeasureFilterDistEq13
import Proofs.Topology.SubgroupFilterDistLe
import Proofs.Measure.MeasureTendstoNhdsEqZero2
import Proofs.Measure.MeasureSubgroupFinsetEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs207.MeasureNnrealNs

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {w : aux_sym_9833.AuxNs1686} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Φ : σ → Type} [∀ α, Fintype (Γ α)]
  [∀ α, Fintype (Φ α)]

private theorem aux_lem_30413 {Θ : σ → Type} [∀ α, Fintype (Θ α)] {V : aux_sym_1797 → ∀ α, Θ α} (hV : AuxNs2909 V) {b : σ}
    {s : Finset σ} (hb : b ∉ s) : Indep (fun ω => V ω b) (fun ω (β : s) => V ω β) := by
  obtain ⟨g, I, hd, h_step_32633⟩ := AuxNs2970.aux_lem_24768 ((aux_iff_lem_1763 (E := fun α ω => V ω α)).1 hV).2
  have h1 : DependsOn (aux_decl_574 g (fun ω => V ω b)) (I b : Set aux_sym_247) := h_step_32633 b
  have h2 : DependsOn (aux_decl_574 g (fun ω (β : s) => V ω β)) ((s.biUnion I : Finset aux_sym_247) : Set aux_sym_247) := by
    intro ω ω' h
    funext β
    exact h_step_32633 β fun n hn => h n (by simp only [Finset.coe_biUnion, Set.mem_iUnion]; exact ⟨β, β.2, hn⟩)
  have hdisj : Disjoint (I b) (s.biUnion I) := by
    rw [Finset.disjoint_biUnion_right]
    intro β hβ
    exact hd fun e => hb (e ▸ hβ)
  have hi := (of_finset_lem_76 h1 h2 hdisj).aux_decl_574 g⁻¹
  rwa [← aux_sym_1069.aux_eq_lem_8772, ← aux_sym_1069.aux_eq_lem_8772, inv_mul_cancel] at hi

private theorem aux_eq_zero_lem_768 {Θ : Type} (Z : aux_sym_1797 → Θ) : aux_decl_921 Z (0 : w.A.M.F) = 0 :=
  AuxNs6234.aux_eq_lem_5884 (aux_lem_5172 Z).1 (aux_lem_5172 Z).2 (aux_lem_5172 Z).1.zero (fun v _ => le_rfl) (aux_sym_2604 _).ge

theorem finset_eq_lem_121 (y : σ → w.A.M.F) (X : aux_sym_1797 → ∀ α, Γ α) (U : aux_sym_1797 → ∀ α, Φ α)
    (h_step_36681 : AuxNs2909 fun ω α => (X ω α, U ω α))
    (hy : ∀ α, (y α).aux_sym_181 = 0 ∧ aux_sym_34 (fun ω => (X ω α, U ω α)) (y α)) :
    aux_decl_921 X (aux_sym_4518 Finset.univ y) = aux_sym_4518 Finset.univ fun α => aux_decl_921 (fun ω => X ω α) (y α) := by
  classical
  have hV := (aux_iff_lem_1763 (E := fun α ω => (X ω α, U ω α))).1 h_step_36681
  set z : σ → w.A.M.F := fun α => aux_decl_921 (fun ω => X ω α) (y α) with hz
  have hfst : ∀ α, auxDef_10189 (fun ω => X ω α) (fun ω => (X ω α, U ω α)) := fun α ω ω' e => congrArg Prod.fst e
  have h_step_18367 : ∀ α, AuxNs3846 (y α) ∧ aux_sym_34 (fun ω => (X ω α, U ω α)) (y α) := fun α =>
    ⟨aux_lem_25551 w.A.prod (hy α).1, (hy α).2⟩
  have h_step_46842 : ∀ α, AuxNs3846 (z α) ∧ aux_sym_34 (fun ω => (X ω α, U ω α)) (z α) := fun α =>
    ⟨aux_lem_25551 w.A.prod (AuxNs57.aux_eq_zero_lem_1052 _ (hy α).1), (AuxNs57.aux_lem_12094 _ (y α)).mono (hfst α)⟩
  obtain ⟨K, hK, h_step_38958, -⟩ := aux_mem_lem_1470 hV.2 h_step_18367
  obtain ⟨K', hK', h_step_52568, h_step_24933⟩ := aux_mem_lem_1470 hV.2 h_step_46842
  have key : ∀ s : Finset σ, aux_decl_921 (fun ω (β : s) => X ω β) (aux_sym_4518 s y) = aux_sym_4518 s z := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa [aux_sym_4518] using aux_eq_zero_lem_768 (w := w) (fun ω (β : (∅ : Finset σ)) => X ω β)
    | @insert b s hb ih =>
      rw [eq_of_finset_lem_289 hK hb (fun i _ => h_step_38958 i), eq_of_finset_lem_289 hK' hb (fun i _ => h_step_52568 i)]
      have hc : aux_decl_921 (fun ω (β : ↥(insert b s : Finset σ)) => X ω β) (y b ⊞₂ aux_sym_4518 s y) =
          aux_decl_921 (aux_sym_352 (fun ω => X ω b) (fun ω (β : s) => X ω β)) (y b ⊞₂ aux_sym_4518 s y) := by
        refine aux_eq_lem_9214 (fun ω ω' e => ?_) (fun ω ω' e => ?_) _
        · have e1 := congrArg Prod.fst e
          have e2 := congrArg Prod.snd e
          simp only at e1 e2
          funext ⟨β, hβ⟩
          rcases Finset.mem_insert.1 hβ with h | h
          · subst h
            exact e1
          · exact congrFun e2 ⟨β, h⟩
        · refine Prod.ext ?_ ?_
          · exact congrFun e ⟨b, Finset.mem_insert_self b s⟩
          · funext β
            exact congrFun e ⟨β, Finset.mem_insert_of_mem β.2⟩
      rw [hc]
      have hind : Indep (fun ω => (X ω b, U ω b)) (fun ω (β : s) => (X ω β, U ω β)) :=
        aux_lem_30413 h_step_36681 hb
      have hfix : aux_sym_34 (fun ω (β : s) => (X ω β, U ω β)) (aux_sym_4518 s y) := by
        intro g hg
        rw [eq_of_finset_lem_52]
        exact AuxNs2796.aux_eq_lem_11186 fun β hβ =>
          ((h_step_18367 β).2.mono (fun ω ω' e => congrFun e ⟨β, hβ⟩)) g hg
      have hd := dist_le_lem_52 hind (Z := fun ω => X ω b) (Z' := fun ω (β : s) => X ω β) (hfst b)
        (fun ω ω' e => funext fun β => congrArg Prod.fst (congrFun e β)) (h_step_18367 b).2 hfix (h_step_18367 b).1 (h_step_46842 b).1
      have hpr : aux_sym_10645 (aux_decl_921 (fun ω (β : s) => X ω β) (aux_sym_4518 s y)) = 0 := by
        rw [ih]
        exact (aux_iff_lem_2107 _).1 (h_step_24933 _ ((AuxNs1266.aux_lem_28937 hK').aux_sym_4518 fun i _ => h_step_52568 i))
      rw [hpr, show aux_sym_2804 (0 : w.A.M.F) = 0 from dist_self 0, mul_zero] at hd
      have h2 := le_antisymm hd (sq_nonneg _)
      rw [dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2), ih]
  have hu := key Finset.univ
  rw [← hu]
  refine aux_eq_lem_9214 (fun ω ω' e => ?_) (fun ω ω' e => ?_) _
  · funext β
    exact congrFun e ⟨β, Finset.mem_univ β⟩
  · funext β
    exact congrFun e β

end aux_sym_10207.AuxNs207.MeasureNnrealNs
