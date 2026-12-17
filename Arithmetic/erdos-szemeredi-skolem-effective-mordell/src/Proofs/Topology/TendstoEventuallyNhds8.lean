module

public import Proofs.Topology.TendstoEventuallyNhdsDefs
import Proofs.Topology.TendstoEventuallyNhds2
import Proofs.Measure.MeasureFilterDistLe2

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028.AuxNs472
open AuxNs2793

variable {R : AuxNs6363} {S : AuxStruct10 R} {T : ℕ → AuxNs3481 S.A}

private theorem tendsto_nhds_lem_268 (p q : AuxStruct28 S T) : Tendsto (fun i => dist (p.val i) (q.val i) / S.lam i)
    (R.U : Filter ℕ) (𝓝 (dist (aux_sym_8508.mk p) (aux_sym_8508.mk q))) :=
  (aux_sym_8508.tendsto_nhds_lem_268 p q).congr fun i => aux_eq_lem_4088 S i _

private theorem aux_lem_12714 (x : S.X) : ∃ y : auxDef_12053 S, S.aux_sym_96 y.val x.1 ∧ x.1 = aux_sym_8508.mk y := by
  obtain ⟨adm, b, e⟩ := S.aux_lem_28598 x
  exact ⟨⟨_, b⟩, ⟨adm, b, e⟩, e⟩

private theorem aux_eq_lem_14376 (g : aux_sym_7646) (x : S.X) :
    ∃ y y' : auxDef_12053 S, x.1 = aux_sym_8508.mk y ∧ (g • x).1 = aux_sym_8508.mk y' ∧ ∀ i, y'.val i = g i • y.val i := by
  obtain ⟨y, rep, e⟩ := aux_lem_12714 x
  obtain ⟨-, b, e'⟩ := (rep.aux_sym_192 g).1
  exact ⟨y, ⟨_, b⟩, e, e', fun _ => rfl⟩

private theorem tendsto_nhds_lem_71 {x z : S.auxDef_11078} {y y'} (h : S.aux_sym_96 y x) (h' : S.aux_sym_96 y' z) :
    Tendsto (fun i => aux_sym_10020.aux_sym_6129 (y i).aux_sym_2728 (y' i).aux_sym_2728 / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 (aux_sym_10020.aux_sym_6129 x z)) := by
  have lim := (h.tendsto_nhds_lem_260 h').sub (h.1.mean.tendsto_div_nhds_zero.mul h'.1.mean.tendsto_div_nhds_zero)
  rw [zero_mul, sub_zero] at lim
  refine lim.congr fun i => ?_
  rw [aux_sym_6440.aux_eq_lem_6867 (aux_sym_1852 S.A), sub_div, div_mul_div_comm, ← sq]

variable (H : ∀ᶠ i in (R.U : Filter ℕ), (T i).AuxNs263)
include H

private theorem aux_eq_lem_14254 (g : aux_sym_7646) (x : S.X) : auxDef_10354 H (g • x).1 = g • auxDef_10354 H x.1 := by
  obtain ⟨y, y', e, e', hy⟩ := aux_eq_lem_14376 g x
  rw [e, e', aux_eq_lem_3591, aux_eq_lem_3591, aux_eq_lem_191]
  exact aux_sym_8508.aux_eq_lem_217 (H.mono fun i hi => (congrArg (T i).ν (hy i)).trans (hi.fld_1903 _ _))

private theorem dist_eq_lem_122 (x : S.X) : dist (auxDef_10354 H x.1) (auxDef_10354 H 0) = aux_sym_10020.aux_sym_2804 x.1 := by
  obtain ⟨y, rep, e⟩ := aux_lem_12714 x
  refine tendsto_nhds_unique ?_ rep.tendsto_nhds_lem_254.2.1
  rw [e, aux_eq_lem_3591, aux_eq_lem_988]
  exact (tendsto_nhds_lem_268 _ _).congr' (H.mono fun i hi => congrArg (· / _) (hi.dist_fld_11 _))

private theorem aux_lem_19220 (x : S.auxDef_11078) : AuxNs355.auxDef_7301 (auxDef_10202 x : AuxNs6770 S T → ℝ) := fun p q t ht => by
  obtain ⟨y, rfl⟩ := aux_sym_8508.aux_sym_11 x
  obtain ⟨p, rfl⟩ := aux_sym_8508.aux_sym_11 p
  obtain ⟨q, rfl⟩ := aux_sym_8508.aux_sym_11 q
  obtain ⟨m, hm⟩ := aux_sym_8508.aux_lem_28189 p q ht
  rw [aux_sym_8508.aux_eq_lem_7311 p q m ht hm]
  refine le_of_tendsto_of_tendsto (((tendsto_nhds_lem_187 H y p).const_mul _).add ((tendsto_nhds_lem_187 H y q).const_mul _))
    (tendsto_nhds_lem_187 H y m) (H.mono fun i hi => ?_)
  simp only [← mul_div_assoc, ← add_div, hm]
  exact div_le_div_of_nonneg_right (hi.aux_sym_1938 _ _ _ t ht) (sq_nonneg _)

private theorem aux_eq_zero_lem_1681 (x : S.auxDef_11078) : auxDef_10202 x (auxDef_10354 H 0) = 0 := by
  obtain ⟨y, rfl⟩ := aux_sym_8508.aux_sym_11 x
  rw [aux_eq_lem_988]
  refine tendsto_nhds_unique (tendsto_nhds_lem_187 H y _) (tendsto_const_nhds.congr' (H.mono fun i hi => ?_))
  simp only [AuxStruct28.aux_sym_363, hi.aux_sym_5405, zero_div]

private theorem aux_eq_lem_14291 (t : ℝ≥0) (x : S.auxDef_11078) (p : AuxNs6770 S T) : auxDef_10202 (t • x) p = t * auxDef_10202 x p := by
  obtain ⟨y, rfl⟩ := aux_sym_8508.aux_sym_11 x
  obtain ⟨p, rfl⟩ := aux_sym_8508.aux_sym_11 p
  rw [aux_sym_8508.aux_eq_lem_191]
  refine tendsto_nhds_unique (tendsto_nhds_lem_187 H _ p) (((tendsto_nhds_lem_187 H y p).const_mul _).congr' (H.mono fun i hi => ?_))
  simp only [aux_sym_8508.nnrealDef_26, hi.aux_sym_1544, mul_div_assoc]

private theorem aux_eq_lem_15548 (g : aux_sym_7646) (x : S.X) (p : AuxNs6770 S T) : auxDef_10202 (g • x).1 (g • p) = auxDef_10202 x.1 p := by
  obtain ⟨y, y', e, e', hy⟩ := aux_eq_lem_14376 g x
  obtain ⟨p, rfl⟩ := aux_sym_8508.aux_sym_11 p
  rw [e, e', aux_eq_lem_191]
  refine tendsto_nhds_unique (tendsto_nhds_lem_187 H _ _) ((tendsto_nhds_lem_187 H y p).congr' (H.mono fun i hi => ?_))
  simp only [AuxStruct28.aux_sym_192, hy, hi.fld_1775]

private theorem dist_le_lem_37 (x z : S.auxDef_11078) (p q : AuxNs6770 S T) :
    (auxDef_10202 x p - auxDef_10202 z p) - (auxDef_10202 x q - auxDef_10202 z q) ≤ dist x z * dist p q := by
  obtain ⟨y, rfl⟩ := aux_sym_8508.aux_sym_11 x
  obtain ⟨y', rfl⟩ := aux_sym_8508.aux_sym_11 z
  obtain ⟨p, rfl⟩ := aux_sym_8508.aux_sym_11 p
  obtain ⟨q, rfl⟩ := aux_sym_8508.aux_sym_11 q
  refine le_of_tendsto_of_tendsto (((tendsto_nhds_lem_187 H y p).sub (tendsto_nhds_lem_187 H y' p)).sub
    ((tendsto_nhds_lem_187 H y q).sub (tendsto_nhds_lem_187 H y' q))) ((aux_sym_8508.tendsto_nhds_lem_268 y y').mul (tendsto_nhds_lem_268 p q))
    (H.mono fun i hi => ?_)
  simp only [← sub_div, aux_eq_lem_4088, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (hi.aux_sym_2541 _ _ _ _) (sq_nonneg _)

private theorem aux_le_lem_3772 (x z : S.X) : aux_sym_10020.aux_sym_6129 x.1 z.1 ≤ auxDef_10202 x.1 (auxDef_10354 H z.1) := by
  obtain ⟨y, rep, e⟩ := aux_lem_12714 x
  obtain ⟨y', aux_sym_2317, e'⟩ := aux_lem_12714 z
  refine le_of_tendsto_of_tendsto (tendsto_nhds_lem_71 rep aux_sym_2317) (b := R.U) (g := fun i =>
    (T i).b (y.val i) ((T i).ν (y'.val i)) / (S.lam i : ℝ) ^ 2) ?_ (H.mono fun i hi => ?_)
  · rw [e, e', aux_eq_lem_3591]
    exact tendsto_nhds_lem_187 H y (auxDef_12825 H y')
  · exact div_le_div_of_nonneg_right (hi.aux_sym_10076 _ _) (sq_nonneg _)

private theorem dist_le_lem_137 (x : S.auxDef_11078) (p : AuxNs6770 S T) :
    dist p (auxDef_10354 H x) ^ 2 ≤ dist p (auxDef_10354 H 0) ^ 2 + aux_sym_10020.aux_sym_2804 x ^ 2 - 2 * auxDef_10202 x p := by
  obtain ⟨y, rfl⟩ := aux_sym_8508.aux_sym_11 x
  obtain ⟨p, rfl⟩ := aux_sym_8508.aux_sym_11 p
  rw [aux_eq_lem_3591, aux_eq_lem_988]
  refine le_of_tendsto_of_tendsto ((tendsto_nhds_lem_268 p _).pow 2) ((((tendsto_nhds_lem_268 p AuxStruct28.aux_sym_363).pow 2).add
    ((aux_sym_8508.tendsto_nhds_lem_254 y).pow 2)).sub ((tendsto_nhds_lem_187 H y p).const_mul 2)) (H.mono fun i hi => ?_)
  simp only [aux_eq_lem_4088, div_pow, ← mul_div_assoc, ← add_div, ← sub_div]
  exact div_le_div_of_nonneg_right (hi.dist_fld_8 _ _) (sq_nonneg _)

theorem aux_lem_6347 : (auxDef_13732 H).AuxNs263 where
  fld_1903 := aux_eq_lem_14254 H
  dist_fld_9 x y := ((eventually_filter_eq_lem_8 H).choose_spec.1.dist_le_mul x.1 y.1).trans_eq (one_mul _)
  dist_fld_11 := dist_eq_lem_122 H
  aux_sym_1938 x := aux_lem_19220 H x.1
  aux_sym_5405 x := aux_eq_zero_lem_1681 H x.1
  aux_sym_1544 t x := aux_eq_lem_14291 H t x.1
  fld_1775 := aux_eq_lem_15548 H
  aux_sym_2541 x y := dist_le_lem_37 H x.1 y.1
  aux_sym_10076 := aux_le_lem_3772 H
  dist_fld_8 x := dist_le_lem_137 H x.1

end aux_sym_4249.AuxNs1028.AuxNs472
