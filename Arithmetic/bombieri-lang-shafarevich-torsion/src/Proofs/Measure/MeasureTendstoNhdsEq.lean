module

public import Proofs.Measure.MeasurePrimeTendsto
import Proofs.Measure.MeasureFilterDistLe2
import Proofs.Topology.TendstoEventuallyNhds2
import Proofs.Topology.TendstoEventuallyNhdsLe

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028

open aux_sym_10020 TendstoEventuallyNs4
namespace AuxStruct10
variable {R : AuxNs6363} (S : AuxStruct10 R)
private theorem aux_eq_lem_8014 (x : S.X) : {r | ∃ y, S.aux_sym_96 y x.1 ∧ r = S.ht y}.Nonempty :=
  ⟨_, _, S.aux_lem_28598 x, rfl⟩
private theorem aux_le_lem_9148 (x : S.X) : ∀ r ∈ {r | ∃ y, S.aux_sym_96 y x.1 ∧ r = S.ht y}, 0 ≤ r := by
  rintro _ ⟨y, h, rfl⟩
  exact (aux_sym_7570.tendsto_nhds_le_lem_24 h.1).2

theorem aux_le_lem_6301 {x : S.X} {y} (h : S.aux_sym_96 y x.1) : S.D x ≤ S.ht y :=
  csInf_le ⟨0, S.aux_le_lem_9148 x⟩ ⟨y, h, rfl⟩
theorem aux_lem_9785 (x : S.X) : ∃ y, S.aux_sym_96 y x.1 ∧ S.ht y = S.D x := by
  obtain ⟨y, rep, le⟩ := le_of_dist_lem_26 (S.aux_lem_28598 x) (c := S.D x) fun ε hε => by
    obtain ⟨_, ⟨y, rep, rfl⟩, lt⟩ := exists_lt_of_csInf_lt (S.aux_eq_lem_8014 x) (lt_add_of_pos_right (S.D x) hε)
    exact ⟨x.1, x.2, y, rep, (dist_self _).trans_lt hε, lt⟩
  exact ⟨y, rep, le.antisymm (S.aux_le_lem_6301 rep)⟩
theorem eq_of_nnreal_lem_419 {a : ℝ≥0} {x : S.X} (hx : x ∈ S.aux_decl_379 a) :
    ∃ y, S.aux_sym_96 y x.1 ∧ S.ht y = S.D x ∧ ∀ i, aux_sym_10033.AuxNs2652 (y i) ⌈(a : ℝ) * S.lam i⌉₊ := by
  obtain ⟨y, rep, least⟩ := S.aux_lem_9785 x
  obtain ⟨y', aux_sym_2317, le, aux_sym_5829⟩ := le_of_eventually_filter_lem_4 rep (n := fun i => ⌈(a : ℝ) * S.lam i⌉₊)
    (AuxNs2793.filter_lem_6 (fun i => by positivity) ((AuxNs2793.filter_lem_14 S).const_mul_left a) 0)
    fun ε hε => ⟨a, x.1, hx, (dist_self _).trans_lt hε, .of_forall fun _ => le_rfl⟩
  exact ⟨y', aux_sym_2317, (le.trans_eq least).antisymm (S.aux_le_lem_6301 aux_sym_2317), aux_sym_5829⟩
theorem aux_sym_3481 (x : S.X) : 0 ≤ S.D x := le_csInf (S.aux_eq_lem_8014 x) (S.aux_le_lem_9148 x)
private theorem le_of_nnreal_lem_86 (t : ℝ≥0) (x : S.X) : S.D (t • x) ≤ t * S.D x := by
  obtain ⟨y, rep, least⟩ := S.aux_lem_9785 x
  obtain ⟨y', aux_sym_2317, le, -⟩ := rep.smul t
  exact (S.aux_le_lem_6301 (x := t • x) aux_sym_2317).trans (least ▸ le)
theorem aux_sym_2338 (t : ℝ≥0) (x : S.X) : S.D (t • x) = t * S.D x := by
  refine (S.le_of_nnreal_lem_86 t x).antisymm ?_
  obtain rfl | ht := eq_or_ne t 0
  · simpa only [NNReal.coe_zero, zero_mul] using S.aux_sym_3481 _
  · have back := S.le_of_nnreal_lem_86 t⁻¹ (t • x)
    rw [inv_smul_smul₀ ht, NNReal.coe_inv] at back
    exact (le_inv_mul_iff₀ (NNReal.coe_pos.2 ht.bot_lt)).1 back
private theorem aux_le_lem_8310 (g : aux_sym_7646) (x : S.X) : S.D (g • x) ≤ S.D x := by
  obtain ⟨y, rep, least⟩ := S.aux_lem_9785 x
  exact (S.aux_le_lem_6301 (x := g • x) (rep.aux_sym_192 g).1).trans_eq ((rep.aux_sym_192 g).2.trans least)
theorem aux_sym_1157 (g : aux_sym_7646) (x : S.X) : S.D (g • x) = S.D x :=
  (S.aux_le_lem_8310 g x).antisymm (by simpa only [inv_smul_smul] using S.aux_le_lem_8310 g⁻¹ (g • x))
theorem aux_lem_14374 (x z : S.X) : S.D (x ⊞ z) ≤ S.D x + S.D z := by
  obtain ⟨y, rep, least⟩ := S.aux_lem_9785 x
  obtain ⟨y', aux_sym_2317, h_step_42280⟩ := S.aux_lem_9785 z
  exact (S.aux_le_lem_6301 (x := x ⊞ z) (rep.box aux_sym_2317).1).trans (least ▸ h_step_42280 ▸ (rep.box aux_sym_2317).2)
theorem aux_sym_5998 : LowerSemicontinuous S.D := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c => isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨y, rep, le⟩ := le_of_dist_lem_26 (S.aux_lem_28598 x) (c := c) fun ε hε => by
    obtain ⟨z, hz, close⟩ := Metric.mem_closure_iff.1 hx ε hε
    obtain ⟨y, rep, least⟩ := S.aux_lem_9785 z
    exact ⟨z.1, z.2, y, rep, close, (least.trans_le hz).trans_lt (lt_add_of_pos_right c hε)⟩
  exact (S.aux_le_lem_6301 rep).trans le
theorem aux_sym_1367 (a : ℝ≥0) (x : S.X) : S.D (S.aux_decl_133 a x) ≤ S.D x := by
  obtain ⟨y, rep, least⟩ := S.aux_lem_9785 x
  obtain ⟨y', aux_sym_2317, le, -⟩ := rep.aux_decl_133 a
  exact (S.aux_le_lem_6301 (x := S.aux_decl_133 a x) aux_sym_2317).trans (le.trans_eq least)
theorem aux_sym_5230 (a : ℝ≥0) (x : S.X) : aux_sym_2804 (S.aux_decl_133 a x) ≤ aux_sym_2804 x := by
  have short := (of_nnreal_lem_98 S a).dist_le_mul x.1 0
  rwa [eq_of_eventually_filter_lem_10 aux_lem_22072 (.of_forall fun _ => AuxNs2793.of_nnreal_lem_143 _), NNReal.coe_one, one_mul] at short
theorem aux_sym_5583 (x : S.X) : Tendsto (fun a => S.aux_decl_133 a x) atTop (𝓝 x) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨x', hx', close⟩ := Metric.mem_closure_iff.1 x.2.2 (ε / 2) (half_pos hε)
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx'
  filter_upwards [eventually_ge_atTop (a + 1)] with a' ha'
  have short := (of_nnreal_lem_98 S a').dist_le_mul x.1 x'
  rw [eq_of_nnreal_lem_477 ha ha', NNReal.coe_one, one_mul] at short
  change dist (S.nnrealDef_37 a' x.1) x.1 < ε
  linarith [dist_triangle_right (S.nnrealDef_37 a' x.1) x.1 x']
theorem i_union_lem_10 : Dense (⋃ a, S.aux_decl_379 a) := fun x =>
  mem_closure_of_tendsto (S.aux_sym_5583 x)
    (.of_forall fun a => Set.mem_iUnion.2 ⟨2 * a, S.mem_of_nnreal_lem_6 a x.1 x.2⟩)
end AuxStruct10

end aux_sym_4249.AuxNs1028
