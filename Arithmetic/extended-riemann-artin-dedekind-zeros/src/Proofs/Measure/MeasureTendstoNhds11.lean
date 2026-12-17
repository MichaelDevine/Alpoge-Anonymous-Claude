module
public import Proofs.General.AuxModule17
public import Proofs.Topology.TendstoNhdsFilter28
import Proofs.Measure.MeasurableMeasureIntegral100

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
  obtain ⟨rfl, -⟩ := AuxNs1997.aux_eq_lem_12219 e
  exact Finset.disjoint_left.1 h hn hn'
theorem aux_eq_lem_4721 (x x' : aux_sym_1917 aux_sym_247) : (x.add x').pull k = (x.pull k).add (x'.pull k) := by
  funext t
  by_cases ht : t ≤ 0 <;> simp [aux_sym_1917.pull, aux_sym_1917.add, ht]
  rfl

private theorem comap_eq_lem_21 {x : aux_sym_1917 aux_sym_247} {t : ℝ} (ht : 0 < t) :
    x.pull k t = Setoid.comap (aux_sym_247.approx k) (x t) := by
  simp only [aux_sym_1917.pull, not_le.2 ht, ↓reduceIte]

private theorem le_of_finset_lem_106 {J : Finset auxDef_9505} {y z : aux_sym_1917 auxDef_9505} (hy : y.AuxNs423) {s : ℝ}
    (hs : s ≤ 0) (hz : z.AuxNs423) (hzJ : z.AuxNs6217 J) (t : ℝ) : y.aux_decl_158 J s ≤ z.aux_decl_158 J t := by
  rw [AuxNs1997.aux_eq_lem_15418 hy hs]
  rcases le_or_gt t 0 with ht | ht
  · rw [AuxNs1997.aux_eq_lem_15418 hz ht]
  · exact (AuxNs1997.aux_eq_lem_14159 hzJ ht).symm ▸ hzJ.pos t ht

set_option linter.unusedVariables false in
theorem aux_lem_27550 (hx : x.AuxNs423) (hx' : x'.AuxNs423) (h : AuxNs6159 I x x') :
    AuxNs6159 (aux_sym_247.aux_decl_424 k I) (x.pull k) (x'.pull k) := by
  obtain ⟨hI, hI', hc⟩ := h
  obtain ⟨c, aux_sym_5952⟩ := AuxNs1997.aux_lem_27637 k hI
  obtain ⟨c', hJ'⟩ := AuxNs1997.aux_lem_27637 k hI'
  refine ⟨aux_sym_5952, hJ', fun s t => ?_⟩
  rcases le_or_gt s 0 with hs | hs
  · exact Or.inl (le_of_finset_lem_106 c hs c' hJ' t)
  rcases le_or_gt t 0 with ht | ht
  · exact Or.inr (le_of_finset_lem_106 c' ht c aux_sym_5952 s)
  rw [AuxNs1997.aux_eq_lem_14159 aux_sym_5952 hs, AuxNs1997.aux_eq_lem_14159 hJ' ht, comap_eq_lem_21 k hs, comap_eq_lem_21 k ht]
  have e := hc s t
  rw [AuxNs1997.aux_eq_lem_14159 hI hs, AuxNs1997.aux_eq_lem_14159 hI' ht] at e
  exact e.imp (fun e => AuxNs1997.aux_lem_427 _ e) (fun e => AuxNs1997.aux_lem_427 _ e)
theorem tendsto_nhds_lem_35 (hx : x.AuxNs423) (hx' : x'.AuxNs423) (h : AuxNs6159 I x x') :
    Tendsto (fun k => aux_sym_4755 (aux_sym_247.aux_decl_424 k I) (x.pull k) (x'.pull k)) atTop (𝓝 (aux_sym_4755 I x x')) :=
  AuxNs1997.tendsto_nhds_lem_35 hx hx' h.1 h.2.1
end aux_sym_1917

theorem AuxNs6375.aux_lem_16156 (m : AuxNs6375 auxDef_9505) {x : aux_sym_1917 aux_sym_247} (hx : x.AuxNs423) :
    CauchySeq fun k => m.F (x.pull k) := by
  obtain ⟨I, hI⟩ := hx.1
  refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hF⟩ := AuxNs1997.dist_le_lem_264 m hI (half_pos hε)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((∑ n ∈ I, AuxClass.size n : ℝ) / δ) one_lt_two
  refine ⟨k, fun n hn => ?_⟩
  have aux_sym_5952 : aux_sym_247.aux_decl_424 k I ⊆ aux_sym_247.aux_decl_424 n I := AuxNs1997.aux_subset_lem_156 hn subset_rfl
  rw [div_lt_iff₀ hδ] at hk
  rw [AuxNs1997.aux_eq_lem_641, AuxNs1997.aux_eq_lem_641, dist_comm]
  refine lt_of_le_of_lt (hF (aux_sym_247.aux_decl_424 n I) (aux_sym_247.approx k) (aux_sym_247.approx n)
    (AuxNs1997.comap_le_lem_2 aux_sym_5952) (AuxNs1997.comap_le_lem_2 subset_rfl)
    ((AuxNs1997.sum_le_lem_112 hn aux_sym_5952).trans ?_)) (half_lt_self hε)
  rw [div_le_iff₀ (by positivity)]
  linarith
theorem AuxNs6375.tendsto_nhds_exists_of_finset_lem (m : AuxNs6375 auxDef_9505) {I : Finset aux_sym_247} {g : Equiv.Perm (auxDef_77 aux_sym_247)}
    (hg : Renaming g I) : ∃ h : ℕ → Equiv.Perm (auxDef_77 auxDef_9505), (∀ k, AuxNs4763 (h k)) ∧
      ∀ x : aux_sym_1917 aux_sym_247, x.AuxNs423 → x.AuxNs6217 I →
        Tendsto (fun k => dist (m.F ((x.move g).pull k)) (m.F ((x.pull k).move (h k)))) atTop (𝓝 0) := by
  obtain ⟨h, hh, hlim⟩ := AuxNs1997.tendsto_nhds_exists_lem_14 hg
  refine ⟨h, fun k => ⟨_, hh k⟩, fun x _ hx => Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hF⟩ := AuxNs1997.dist_le_lem_264 m hx (half_pos hε)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hlim δ hδ
  refine ⟨K, fun k hk => ?_⟩
  have e₁ : (x.move g).pull k = AuxNs1997.comapDef_3 (g.symm ∘ aux_sym_247.approx k) x := rfl
  rw [e₁, AuxNs1997.aux_eq_lem_641, AuxNs1997.aux_eq_lem_15748, Real.dist_0_eq_abs,
    abs_of_nonneg dist_nonneg]
  refine lt_of_le_of_lt (hF (aux_sym_247.aux_decl_424 k I) _ _ (fun ω ω' hω => ?_) (fun ω ω' hω => ?_) ?_)
    (half_lt_self hε)
  · exact (Renaming.aux_decl_130 hg).2 _ _ (AuxNs1997.comap_le_lem_2 subset_rfl hω)
  · exact AuxNs1997.comap_le_lem_2 subset_rfl ((Renaming.aux_decl_130 (hh k)).2 _ _ hω)
  · exact (le_abs_self _).trans (by simpa using (hK k hk).le)

end aux_sym_4249
