module
public import Proofs.Topology.TendstoEventuallyNhdsDefs3
import Proofs.Topology.TendstoEventuallyNhds20
import Proofs.Measure.MeasureFilterDistLe14

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028.AuxNs472
open AuxNs2793

variable {R : AuxNs6363} {S : AuxStruct10 R} {T : ℕ → AuxNs3481 S.A}

private theorem aux_le_lem_5977 {a b c : ℝ} (i : ℕ) (h : a ≤ b * c) :
    a / (S.lam i : ℝ) ^ 2 ≤ |1 / (S.lam i : ℝ)| * b * (|1 / (S.lam i : ℝ)| * c) := by
  calc a / (S.lam i : ℝ) ^ 2 ≤ b * c / (S.lam i : ℝ) ^ 2 := div_le_div_of_nonneg_right h (sq_nonneg _)
    _ = _ := by rw [aux_eq_lem_4088, aux_eq_lem_4088]; ring

private theorem aux_lem_14695 {x : S.auxDef_11078} {y : ℕ → S.A.M.F} (h : S.aux_sym_96 y x) :
    ∃ c : auxDef_12053 S, (∀ i, c.val i = (y i).aux_sym_2728) ∧ aux_sym_8508.mk c = x := by
  have e := h.tendsto_nhds_lem_254.2.2
  obtain ⟨-, ⟨C, hC⟩, rfl⟩ := h
  refine ⟨⟨fun i => (y i).aux_sym_2728, C, hC.mono fun i hi => le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) hi⟩,
    fun _ => rfl, aux_sym_8508.aux_lem_77.2 (e.congr fun i => ?_)⟩
  · have d := aux_sym_6440.dist_le_lem_184 (aux_sym_1852 S.A) (y i) 0
    rwa [aux_sym_6440.aux_eq_zero_lem_1335] at d
  · rw [aux_eq_lem_4088, dist_comm]

private theorem tendsto_nhds_lem_71 {x z : S.auxDef_11078} {y y'} (h : S.aux_sym_96 y x) (h' : S.aux_sym_96 y' z) :
    Tendsto (fun i => aux_sym_10020.aux_sym_6129 (y i).aux_sym_2728 (y' i).aux_sym_2728 / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 (aux_sym_10020.aux_sym_6129 x z)) := by
  obtain ⟨c, hc, rfl⟩ := aux_lem_14695 h
  obtain ⟨c', hc', rfl⟩ := aux_lem_14695 h'
  refine (aux_sym_8508.tendsto_nhds_lem_260 c c').congr fun i => ?_
  rw [hc, hc']; ring

variable (H : ∀ᶠ i in (R.U : Filter ℕ), (T i).AuxNs263)
include H

private theorem aux_eq_lem_14254 (g : aux_sym_7646) (x : S.X) : auxDef_10354 H (g • x).1 = g • auxDef_10354 H x.1 := by
  obtain ⟨-, b, e⟩ := S.aux_lem_28598 x
  obtain ⟨-, b', e'⟩ := ((S.aux_lem_28598 x).aux_sym_192 g).1
  change auxDef_10354 H (S.auxDef_6148 g x.1) = _
  rw [e', e, aux_eq_lem_3591, aux_eq_lem_3591, aux_eq_lem_191]
  exact aux_sym_8508.aux_eq_lem_217 (H.mono fun i hi => hi.fld_1903 (g i) _)

private theorem dist_eq_lem_122 (x : S.X) : dist (auxDef_10354 H x.1) (auxDef_10354 H 0) = aux_sym_10020.aux_sym_2804 x.1 := by
  have h := S.aux_lem_28598 x
  have lim := h.tendsto_nhds_lem_254.2.1
  obtain ⟨-, b, e⟩ := h
  rw [e] at lim ⊢
  rw [aux_eq_lem_3591, aux_eq_lem_988]
  refine tendsto_nhds_unique (aux_sym_8508.tendsto_nhds_lem_268 _ _) (lim.congr' (H.mono fun i hi => ?_))
  simp only [auxDef_12825, AuxStruct28.aux_sym_363]
  rw [aux_eq_lem_4088, hi.dist_fld_11]

private theorem aux_lem_19220 (x : S.auxDef_11078) : AuxNs355.auxDef_7301 (auxDef_10202 x : AuxNs6770 S T → ℝ) := by
  intro p q t ht
  obtain ⟨y, rfl⟩ := aux_sym_8508.aux_sym_11 x
  obtain ⟨p, rfl⟩ := aux_sym_8508.aux_sym_11 p
  obtain ⟨q, rfl⟩ := aux_sym_8508.aux_sym_11 q
  obtain ⟨z, hz⟩ := aux_sym_8508.aux_lem_28189 p q ht
  rw [aux_sym_8508.aux_eq_lem_7311 p q z ht hz]
  refine le_of_tendsto_of_tendsto (((tendsto_nhds_lem_187 H y p).const_mul _).add ((tendsto_nhds_lem_187 H y q).const_mul _))
    (tendsto_nhds_lem_187 H y z) (H.mono fun i hi => ?_)
  dsimp only
  rw [hz, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (hi.aux_sym_1938 _ _ _ t ht) (sq_nonneg _)

private theorem aux_eq_zero_lem_1681 (x : S.auxDef_11078) : auxDef_10202 x (auxDef_10354 H 0) = 0 := by
  obtain ⟨y, rfl⟩ := aux_sym_8508.aux_sym_11 x
  rw [aux_eq_lem_988]
  exact tendsto_nhds_unique (tendsto_nhds_lem_187 H y AuxStruct28.aux_sym_363)
    (tendsto_const_nhds.congr' (H.mono fun i hi => by simp [AuxStruct28.aux_sym_363, hi.aux_sym_5405]))

private theorem aux_eq_lem_14291 (t : ℝ≥0) (x : S.auxDef_11078) (p : AuxNs6770 S T) : auxDef_10202 (t • x) p = t * auxDef_10202 x p := by
  obtain ⟨y, rfl⟩ := aux_sym_8508.aux_sym_11 x
  obtain ⟨q, rfl⟩ := aux_sym_8508.aux_sym_11 p
  rw [aux_sym_8508.aux_eq_lem_191]
  refine tendsto_nhds_unique (tendsto_nhds_lem_187 H _ q)
    (((tendsto_nhds_lem_187 H y q).const_mul (t : ℝ)).congr' (H.mono fun i hi => ?_))
  simp only [aux_sym_8508.nnrealDef_26, hi.aux_sym_1544, mul_div_assoc]

private theorem aux_eq_lem_15548 (g : aux_sym_7646) (x : S.X) (p : AuxNs6770 S T) : auxDef_10202 (g • x).1 (g • p) = auxDef_10202 x.1 p := by
  obtain ⟨-, b, e⟩ := S.aux_lem_28598 x
  obtain ⟨-, b', e'⟩ := ((S.aux_lem_28598 x).aux_sym_192 g).1
  obtain ⟨q, rfl⟩ := aux_sym_8508.aux_sym_11 p
  change auxDef_10202 (S.auxDef_6148 g x.1) _ = _
  rw [e', e, aux_eq_lem_191]
  exact tendsto_nhds_unique (tendsto_nhds_lem_187 H _ _)
    ((tendsto_nhds_lem_187 H _ q).congr' (H.mono fun i hi => congrArg (· / _) (hi.fld_1775 (g i) _ _).symm))

private theorem dist_le_lem_37 (x z : S.auxDef_11078) (p q : AuxNs6770 S T) :
    (auxDef_10202 x p - auxDef_10202 z p) - (auxDef_10202 x q - auxDef_10202 z q) ≤ dist x z * dist p q := by
  obtain ⟨y, rfl⟩ := aux_sym_8508.aux_sym_11 x
  obtain ⟨y', rfl⟩ := aux_sym_8508.aux_sym_11 z
  obtain ⟨p, rfl⟩ := aux_sym_8508.aux_sym_11 p
  obtain ⟨q, rfl⟩ := aux_sym_8508.aux_sym_11 q
  refine le_of_tendsto_of_tendsto
    (((tendsto_nhds_lem_187 H y p).sub (tendsto_nhds_lem_187 H y' p)).sub ((tendsto_nhds_lem_187 H y q).sub (tendsto_nhds_lem_187 H y' q)))
    ((aux_sym_8508.tendsto_nhds_lem_268 y y').mul (aux_sym_8508.tendsto_nhds_lem_268 p q)) (H.mono fun i hi => ?_)
  dsimp only
  rw [← sub_div, ← sub_div, ← sub_div]
  exact aux_le_lem_5977 i (hi.aux_sym_2541 _ _ _ _)

private theorem aux_le_lem_3772 (x z : S.X) : aux_sym_10020.aux_sym_6129 x.1 z.1 ≤ auxDef_10202 x.1 (auxDef_10354 H z.1) := by
  have hx := S.aux_lem_28598 x
  have hz := S.aux_lem_28598 z
  have lim := tendsto_nhds_lem_71 hx hz
  obtain ⟨-, b, e⟩ := hx
  obtain ⟨-, b', e'⟩ := hz
  rw [e, e'] at lim ⊢
  rw [aux_eq_lem_3591]
  exact le_of_tendsto_of_tendsto lim (tendsto_nhds_lem_187 H _ _)
    (H.mono fun i hi => div_le_div_of_nonneg_right (hi.aux_sym_10076 _ _) (sq_nonneg _))

private theorem dist_le_lem_137 (x : S.auxDef_11078) (p : AuxNs6770 S T) :
    dist p (auxDef_10354 H x) ^ 2 ≤ dist p (auxDef_10354 H 0) ^ 2 + aux_sym_10020.aux_sym_2804 x ^ 2 - 2 * auxDef_10202 x p := by
  obtain ⟨y, rfl⟩ := aux_sym_8508.aux_sym_11 x
  obtain ⟨q, rfl⟩ := aux_sym_8508.aux_sym_11 p
  rw [aux_eq_lem_3591, aux_eq_lem_988]
  refine le_of_tendsto_of_tendsto ((aux_sym_8508.tendsto_nhds_lem_268 q (auxDef_12825 H y)).pow 2)
    ((((aux_sym_8508.tendsto_nhds_lem_268 q AuxStruct28.aux_sym_363).pow 2).add ((aux_sym_8508.tendsto_nhds_lem_254 y).pow 2)).sub
      ((tendsto_nhds_lem_187 H y q).const_mul 2)) (H.mono fun i hi => ?_)
  have h := div_le_div_of_nonneg_right (hi.dist_fld_8 (y.val i) (q.val i)) (sq_nonneg (S.lam i : ℝ))
  have e : ∀ a : ℝ, (|1 / (S.lam i : ℝ)| * a) ^ 2 = a ^ 2 / (S.lam i : ℝ) ^ 2 := fun a => by
    rw [aux_eq_lem_4088]; ring
  simp only [auxDef_12825, AuxStruct28.aux_sym_363, e]
  rwa [sub_div, add_div, mul_div_assoc] at h

theorem aux_lem_6347 : (auxDef_13732 H).AuxNs263 where
  fld_1903 g x := aux_eq_lem_14254 H g x
  dist_fld_9 x z := by
    have h := (eventually_filter_eq_lem_8 H).choose_spec.1.dist_le_mul x.1 z.1
    rwa [NNReal.coe_one, one_mul] at h
  dist_fld_11 x := dist_eq_lem_122 H x
  aux_sym_1938 x := aux_lem_19220 H x.1
  aux_sym_5405 x := aux_eq_zero_lem_1681 H x.1
  aux_sym_1544 t x p := aux_eq_lem_14291 H t x.1 p
  fld_1775 g x p := aux_eq_lem_15548 H g x p
  aux_sym_2541 x z p q := dist_le_lem_37 H x.1 z.1 p q
  aux_sym_10076 x z := aux_le_lem_3772 H x z
  dist_fld_8 x p := dist_le_lem_137 H x.1 p

end aux_sym_4249.AuxNs1028.AuxNs472
