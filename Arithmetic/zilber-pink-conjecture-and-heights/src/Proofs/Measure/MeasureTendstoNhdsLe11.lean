module
public import Proofs.Measure.MeasurePrimeTendsto2
import Proofs.Measure.MeasureFilterDistLe14
import Proofs.Topology.TendstoEventuallyNhds20
import Proofs.Topology.TendstoEventuallyNhdsLe16

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028

open aux_sym_10020 TendstoEventuallyNs4
namespace AuxStruct10
variable {R : AuxNs6363} (S : AuxStruct10 R)

theorem aux_le_lem_6301 {x : S.X} {y} (h : S.aux_sym_96 y x.1) : S.D x ≤ S.ht y :=
  csInf_le ⟨0, fun _ ⟨_, h', hr⟩ => hr ▸ (aux_sym_7570.tendsto_nhds_le_lem_24 h'.1).2⟩ ⟨y, h, rfl⟩
theorem aux_lem_9785 (x : S.X) : ∃ y, S.aux_sym_96 y x.1 ∧ S.ht y = S.D x := by
  obtain ⟨y, hy, le⟩ := le_of_dist_lem_26 (S.aux_lem_28598 x) (c := S.D x) fun ε hε => by
    obtain ⟨_, ⟨y', hy', rfl⟩, lt⟩ :=
      exists_lt_of_csInf_lt (s := {r | ∃ y, S.aux_sym_96 y x.1 ∧ r = S.ht y})
        ⟨_, S.rep x, S.aux_lem_28598 x, rfl⟩ (lt_add_of_pos_right (S.D x) hε)
    exact ⟨x.1, x.2, y', hy', by rwa [dist_self], lt⟩
  exact ⟨y, hy, le_antisymm le (S.aux_le_lem_6301 hy)⟩
theorem eq_of_nnreal_lem_419 {a : ℝ≥0} {x : S.X} (hx : x ∈ S.aux_decl_379 a) :
    ∃ y, S.aux_sym_96 y x.1 ∧ S.ht y = S.D x ∧ ∀ i, aux_sym_10033.AuxNs2652 (y i) ⌈(a : ℝ) * S.lam i⌉₊ := by
  obtain ⟨y, hy, hD⟩ := S.aux_lem_9785 x
  have range := AuxNs2793.filter_lem_6 (fun i => by positivity)
    ((AuxNs2793.filter_lem_14 S).const_mul_left (a : ℝ)) 0
  simp only [add_zero] at range
  obtain ⟨y', hy', le, aux_sym_5829⟩ := le_of_eventually_filter_lem_4 hy range fun ε hε =>
    ⟨a, x.1, hx, by rwa [dist_self], .of_forall fun _ => le_rfl⟩
  exact ⟨y', hy', le_antisymm (le.trans hD.le) (S.aux_le_lem_6301 hy'), aux_sym_5829⟩
theorem aux_sym_3481 (x : S.X) : 0 ≤ S.D x := by
  obtain ⟨y, hy, hD⟩ := S.aux_lem_9785 x
  exact hD ▸ (aux_sym_7570.tendsto_nhds_le_lem_24 hy.1).2
private theorem le_of_nnreal_lem_86 (t : ℝ≥0) (x : S.X) : S.D (t • x) ≤ t * S.D x := by
  obtain ⟨y, hy, hD⟩ := S.aux_lem_9785 x
  obtain ⟨y', hy', le, -⟩ := aux_sym_96.smul hy t
  exact (S.aux_le_lem_6301 (x := t • x) hy').trans (le.trans_eq (by rw [hD]))
theorem aux_sym_2338 (t : ℝ≥0) (x : S.X) : S.D (t • x) = t * S.D x := by
  refine le_antisymm (S.le_of_nnreal_lem_86 t x) ?_
  rcases eq_or_ne t 0 with rfl | ht
  · simpa using S.aux_sym_3481 (0 • x)
  · have back := S.le_of_nnreal_lem_86 t⁻¹ (t • x)
    rw [inv_smul_smul₀ ht, NNReal.coe_inv] at back
    have tpos : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    calc (t : ℝ) * S.D x ≤ t * ((t : ℝ)⁻¹ * S.D (t • x)) := by gcongr
      _ = S.D (t • x) := by rw [← mul_assoc, mul_inv_cancel₀ tpos.ne', one_mul]
private theorem aux_le_lem_8310 (g : aux_sym_7646) (x : S.X) : S.D (g • x) ≤ S.D x := by
  obtain ⟨y, hy, hD⟩ := S.aux_lem_9785 x
  obtain ⟨hy', e⟩ := aux_sym_96.aux_sym_192 hy g
  exact (S.aux_le_lem_6301 (x := g • x) hy').trans (e.trans hD).le
theorem aux_sym_1157 (g : aux_sym_7646) (x : S.X) : S.D (g • x) = S.D x :=
  le_antisymm (S.aux_le_lem_8310 g x) (by simpa using S.aux_le_lem_8310 g⁻¹ (g • x))
theorem aux_lem_14374 (x z : S.X) : S.D (x ⊞ z) ≤ S.D x + S.D z := by
  obtain ⟨y, hy, hD⟩ := S.aux_lem_9785 x
  obtain ⟨y', hy', hD'⟩ := S.aux_lem_9785 z
  obtain ⟨h, le⟩ := aux_sym_96.box hy hy'
  exact (S.aux_le_lem_6301 (x := x ⊞ z) h).trans (le.trans_eq (by rw [hD, hD']))
theorem aux_sym_5998 : LowerSemicontinuous S.D := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c =>
    isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨y, hy, le⟩ := le_of_dist_lem_26 (S.aux_lem_28598 x) (c := c) fun ε hε => by
    obtain ⟨x', hx', aux_sym_3679⟩ := Metric.mem_closure_iff.1 hx ε hε
    obtain ⟨y', hy', hD⟩ := S.aux_lem_9785 x'
    exact ⟨x'.1, x'.2, y', hy', aux_sym_3679, hD.trans_lt (lt_add_of_le_of_pos hx' hε)⟩
  exact (S.aux_le_lem_6301 hy).trans le
theorem aux_sym_1367 (a : ℝ≥0) (x : S.X) : S.D (S.aux_decl_133 a x) ≤ S.D x := by
  obtain ⟨y, hy, hD⟩ := S.aux_lem_9785 x
  obtain ⟨y', hy', le, -⟩ := aux_sym_96.aux_decl_133 hy a
  exact (S.aux_le_lem_6301 (x := S.aux_decl_133 a x) hy').trans (le.trans hD.le)
theorem aux_sym_5230 (a : ℝ≥0) (x : S.X) : aux_sym_2804 (S.aux_decl_133 a x) ≤ aux_sym_2804 x := by
  have fix : S.nnrealDef_37 a 0 = 0 :=
    eq_of_eventually_filter_lem_10 (aux_lem_22072 (S := S)) (.of_forall fun _ => AuxNs2793.of_nnreal_lem_143 _)
  have short := (of_nnreal_lem_98 S a).dist_le_mul x.1 0
  rw [fix, NNReal.coe_one, one_mul] at short
  exact short
theorem aux_sym_5583 (x : S.X) : Tendsto (fun a => S.aux_decl_133 a x) atTop (𝓝 x) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨x', hx', aux_sym_3679⟩ := Metric.mem_closure_iff.1 x.2.2 (ε / 2) (half_pos hε)
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx'
  refine ⟨a + 1, fun a' ha' => ?_⟩
  have short := (of_nnreal_lem_98 S a').dist_le_mul x.1 x'
  rw [eq_of_nnreal_lem_477 ha ha', NNReal.coe_one, one_mul] at short
  exact (dist_triangle _ x' _).trans_lt
    ((add_lt_add (short.trans_lt aux_sym_3679) (dist_comm x.1 x' ▸ aux_sym_3679)).trans_eq (add_halves ε))
theorem i_union_lem_10 : Dense (⋃ a, S.aux_decl_379 a) := fun x =>
  mem_closure_of_tendsto (S.aux_sym_5583 x)
    (.of_forall fun a => Set.mem_iUnion.2 ⟨2 * a, S.mem_of_nnreal_lem_6 a x.1 x.2⟩)
end AuxStruct10

end aux_sym_4249.AuxNs1028
