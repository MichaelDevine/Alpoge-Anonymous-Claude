module

public import Proofs.General.AuxModule17
public import Proofs.Topology.TendstoNhdsFilter7
import Proofs.Measure.MeasurableMeasureIntegral27

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
set_option warn.classDefReducibility false
universe u

namespace aux_sym_1917
variable {I I' : Finset aux_sym_247} {x x' : aux_sym_1917 aux_sym_247} (k : ℕ)
set_option linter.unusedVariables false in
theorem aux_lem_27637 (hx : x.AuxNs423) (h : x.AuxNs6217 I) : (x.pull k).AuxNs423 ∧ (x.pull k).AuxNs6217 (aux_sym_247.aux_decl_424 k I) :=
  AuxNs1997.aux_lem_27637 k h
theorem aux_lem_10696 (h : Disjoint I I') (k' : ℕ) : Disjoint (aux_sym_247.aux_decl_424 k I) (aux_sym_247.aux_decl_424 k' I') := by
  refine Finset.disjoint_left.2 fun b hb hb' => ?_
  obtain ⟨n, hn, j, -, rfl⟩ := AuxNs1997.aux_iff_lem_887.1 hb
  obtain ⟨n', hn', j', -, e⟩ := AuxNs1997.aux_iff_lem_887.1 hb'
  exact Finset.disjoint_left.1 h hn ((AuxNs1997.aux_eq_lem_12219 e).1 ▸ hn')
theorem aux_eq_lem_4721 (x x' : aux_sym_1917 aux_sym_247) : (x.add x').pull k = (x.pull k).add (x'.pull k) := by
  funext t
  rcases le_or_gt t 0 with ht | ht
  · simp [pull, add, ht]
  · simp only [pull, add, ht.not_ge, ite_false]
    rfl
set_option linter.unusedVariables false in
theorem aux_lem_27550 (hx : x.AuxNs423) (hx' : x'.AuxNs423) (h : AuxNs6159 I x x') :
    AuxNs6159 (aux_sym_247.aux_decl_424 k I) (x.pull k) (x'.pull k) := by
  obtain ⟨c, on⟩ := AuxNs1997.aux_lem_27637 k h.1
  obtain ⟨c', aux_sym_10396⟩ := AuxNs1997.aux_lem_27637 k h.2.1
  refine ⟨on, aux_sym_10396, fun s t => ?_⟩
  rcases le_or_gt s 0 with hs | hs
  · rw [AuxNs1997.aux_eq_lem_15418 c hs]; exact Or.inl le_sup_right
  rcases le_or_gt t 0 with ht | ht
  · rw [AuxNs1997.aux_eq_lem_15418 c' ht]; exact Or.inr le_sup_right
  have := h.2.2 s t
  rw [AuxNs1997.aux_eq_lem_14159 h.1 hs, AuxNs1997.aux_eq_lem_14159 h.2.1 ht] at this
  rw [AuxNs1997.aux_eq_lem_14159 on hs, AuxNs1997.aux_eq_lem_14159 aux_sym_10396 ht, pull, pull, ite_eq_right hs.not_ge, ite_eq_right ht.not_ge]
  exact this.imp (fun le => AuxNs1997.aux_lem_427 _ le) fun le => AuxNs1997.aux_lem_427 _ le
theorem tendsto_nhds_lem_35 (hx : x.AuxNs423) (hx' : x'.AuxNs423) (h : AuxNs6159 I x x') :
    Tendsto (fun k => aux_sym_4755 (aux_sym_247.aux_decl_424 k I) (x.pull k) (x'.pull k)) atTop (𝓝 (aux_sym_4755 I x x')) :=
  AuxNs1997.tendsto_nhds_lem_35 hx hx' h.1 h.2.1
end aux_sym_1917

theorem AuxNs6375.aux_lem_16156 (m : AuxNs6375 auxDef_9505) {x : aux_sym_1917 aux_sym_247} (hx : x.AuxNs423) :
    CauchySeq fun k => m.F (x.pull k) := by
  obtain ⟨I, h⟩ := hx.1
  refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
  obtain ⟨δ, hδ, close⟩ := AuxNs1997.dist_le_lem_264 m h (half_pos hε)
  have lim : Tendsto (fun k : ℕ => (∑ n ∈ I, AuxClass.size n : ℝ) / 2 ^ k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  obtain ⟨k, hk⟩ := (lim.eventually_lt_const hδ).exists
  refine ⟨k, fun k' le => ?_⟩
  have sub := AuxNs1997.aux_subset_lem_156 le (subset_refl I)
  rw [dist_comm]
  exact (close (aux_sym_247.aux_decl_424 k' I) _ _ (AuxNs1997.comap_le_lem_2 sub) (AuxNs1997.comap_le_lem_2 subset_rfl)
    ((AuxNs1997.sum_le_lem_112 le sub).trans hk.le)).trans_lt (half_lt_self hε)
theorem AuxNs6375.tendsto_nhds_exists_of_finset_lem (m : AuxNs6375 auxDef_9505) {I : Finset aux_sym_247} {g : Equiv.Perm (auxDef_77 aux_sym_247)}
    (hg : Renaming g I) : ∃ h : ℕ → Equiv.Perm (auxDef_77 auxDef_9505), (∀ k, AuxNs4763 (h k)) ∧
      ∀ x : aux_sym_1917 aux_sym_247, x.AuxNs423 → x.AuxNs6217 I →
        Tendsto (fun k => dist (m.F ((x.move g).pull k)) (m.F ((x.pull k).move (h k)))) atTop (𝓝 0) := by
  obtain ⟨h, aux_sym_9758, lim⟩ := AuxNs1997.tendsto_nhds_exists_lem_14 hg
  refine ⟨h, fun k => ⟨_, aux_sym_9758 k⟩, fun x _ on => Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  obtain ⟨δ, hδ, close⟩ := AuxNs1997.dist_le_lem_264 m on (half_pos hε)
  filter_upwards [lim.eventually_lt_const hδ] with k hk
  have le := AuxNs1997.comap_le_lem_2 (k := k) (I := I) subset_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, AuxNs1997.aux_eq_lem_641 k x, AuxNs1997.aux_eq_lem_15748]
  exact (close (aux_sym_247.aux_decl_424 k I) (g.symm ∘ aux_sym_247.approx k) _ (fun _ _ e => hg.aux_decl_130.2 _ _ (le e))
    (fun a b e => @le ((h k)⁻¹ a) ((h k)⁻¹ b) ((aux_sym_9758 k).aux_decl_130.2 a b e)) hk.le).trans_lt (half_lt_self hε)

end aux_sym_4249
