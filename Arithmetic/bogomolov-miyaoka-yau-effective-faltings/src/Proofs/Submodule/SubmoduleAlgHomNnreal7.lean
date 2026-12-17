import Proofs.Derivation.DerivationMatrixDet29
import Proofs.Valuation.ValuationAlgHomNnrealNeZero
import Proofs.IntermediateField.IntermediateFieldValuationFinrankEqZero

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs3879

open Module Finset
open scoped NNReal Classical

theorem aux_lem_12678 : auxDef_5940 := by
  intro hA hM hF hL L Ω F _ _ _ _ _ _ t hb hg X b S M hm h_step_20114 r q aux_sym_2720 hon
  have hV := hm.toAuxStruct159
  obtain ⟨-, -, -, aux_sym_9157, aux_sym_3991⟩ := hF L Ω F t hb hg X b S M hm
  have f2 := (hL L Ω F t hb hg X b S M hm).2
  have hq : ∀ j, q j ∈ X.R 2 0 := fun j => aux_sym_2720 ▸ Submodule.subset_span ⟨j, rfl⟩
  have hle : ∀ y ∈ X.R 2 0, ∀ i, M.aux_sym_4658 X 2 i y ≤ aux_sym_5384 X 2 b.1 y := fun y hy i => by
    rw [aux_sym_9157 2 one_le_two y hy]
    exact le_sup (f := fun i => M.aux_sym_4658 X 2 i y) (mem_univ i)
  have h1 : ∀ j i, M.aux_sym_4658 X 2 i (q j) ≤ 1 := fun j i => (hle _ (hq j) i).trans (hon.apply j).le
  have comb : ∀ (a : Fin r → Ω) (η : Fin r → L), (∀ j, b.1 (a j - algebraMap L Ω (η j)) < 1) →
      (∀ i, M.aux_sym_4658 X 2 i (∑ j, a j • q j) ≤ 1) ∧ M.aux_sym_8801 X 2 (∑ j, a j • q j) = ∑ j, η j • M.aux_sym_8801 X 2 (q j) := by
    intro a η h
    have h2 : ∀ i, ∀ j ∈ univ, M.v i ((a j • q j) / X.D (M.z i) ^ (2 : ℤ)) ≤ 1 := fun i j _ => by
      have := b.1.map_add_le (h j).le (b.alg_hom_le_lem (η j))
      rw [sub_add_cancel] at this
      rw [Algebra.smul_def, mul_div_assoc, map_mul, hV.ext]
      exact mul_le_one' this (h1 j i)
    refine ⟨fun i => ?_, funext fun i => ?_⟩
    · rw [AuxStruct121.aux_sym_4658, sum_div]
      exact (M.v i).map_sum_le (h2 i)
    · rw [AuxStruct121.aux_sym_8801, sum_div, (hV.sum_lem_128 _ _ (h2 i)).1, Finset.sum_apply]
      exact sum_congr rfl fun j _ => congrFun (f2 _ _ _ (h1 j) (h j)) i
  refine ⟨h1, Fintype.linearIndependent_iff.2 fun g hg j => ?_, le_antisymm (Submodule.span_le.2 ?_) fun y hy => ?_⟩
  · obtain ⟨c1, c2⟩ := comb (fun j => algebraMap L Ω (g j)) g fun j => by simp
    have aux_sym_10146 : aux_sym_5384 X 2 b.1 (∑ j, algebraMap L Ω (g j) • q j) < 1 := by
      rw [aux_sym_9157 2 one_le_two _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hq j)),
        Finset.sup_lt_iff (by exact zero_lt_one)]
      exact fun i _ => (hV.aux_sym_2057 i _ (c1 i)).1 (congrFun (c2.trans hg) i)
    rw [hon] at aux_sym_10146
    by_contra h
    exact (b.aux_eq_lem_84 h).not_lt ((le_sup (f := fun j => b.1 (algebraMap     L Ω (g j))) (mem_univ j)).trans_lt aux_sym_10146)
  · rintro _ ⟨j, rfl⟩
    have := (aux_sym_3991 2 0 fun x hx => (hx rfl).elim).1 _ (hq j) (h1 j)
    rwa [show M.push 0 = 0 from funext M.aux_eq_zero_lem_553] at this
  · obtain ⟨y, aux_sym_2778, y2, rfl⟩ := hM.aux_sym_1139 L Ω F t hb hg X b S M hm h_step_20114 2 le_rfl y hy
    obtain ⟨a, rfl⟩ := AuxNs3290.aux_sym_143 y (aux_sym_2720 ▸ aux_sym_2778)
    rw [hon] at y2
    choose η hη using fun j => (hA.mean L Ω t hb).residue b (a j)
      ((le_sup (f := fun j => b.1 (a j)) (mem_univ j)).trans y2)
    rw [(comb a η hη).2]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

end aux_sym_5167.AuxNs6291.AuxNs3879
