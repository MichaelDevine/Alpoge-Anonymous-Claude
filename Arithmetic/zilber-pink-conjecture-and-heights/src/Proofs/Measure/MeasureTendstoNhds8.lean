module

public import Proofs.Measure.MeasureTendstoNhds9
public import Proofs.Measure.MeasureMatrixSubgroup8

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs478
open aux_sym_10020 AuxNs355
variable {K : Type} [Field K] {G : Type} [Group G]

private theorem tendsto_nhds_lem_32 {M : aux_sym_3844.{0} K} {y u : ℕ → M.F} {v : M.F} {B : ℝ}
    (hy : ∀ n, aux_sym_2804 (y n) ≤ B) (hu : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun n => aux_sym_6129 (y n) (u n) - aux_sym_6129 (y n) v) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun n => ?_)
    (by simpa using (tendsto_iff_dist_tendsto_zero.1 hu).const_mul B)
  have h₁ := dist_le_lem_38 (y n) 0 (u n) v
  have h₂ := dist_le_lem_38 (y n) 0 v (u n)
  have hm := mul_le_mul_of_nonneg_right (show dist (y n) 0 ≤ B from hy n)
    (dist_nonneg (x := u n) (y := v))
  simp only [aux_eq_zero_lem_1076, dist_comm v] at h₁ h₂
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

section AuxNs3783
variable {M : aux_sym_3844.{0} K} {b b' : M.F} {c : ℕ → aux_sym_10033.AuxNs66 M}
  (hc : ∀ n, AuxNs1819 b b' (n + 1) (c n))
include hc
theorem tendsto_nhds_lem_154 :
    Tendsto (fun n : ℕ => dist (((n + 1 : ℕ) : ℝ≥0)⁻¹ • (c n).z) b) atTop (𝓝 0) := by
  have aux_sym_6938 := tendsto_natCast_atTop_atTop (R := ℝ≥0).comp (tendsto_add_atTop_nat 1)
  have lim := (tendsto_const_nhds (x := √M.aux_sym_127)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ).comp (tendsto_add_atTop_nat 1)) |>.add
    ((tendsto_const_nhds (x := b)).dist ((aux_sym_6440.tendsto_nhds_lem_256 b).comp aux_sym_6938))
  rw [dist_self, add_zero] at lim
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hc n).aux_le_lem_87 n.succ_ne_zero) lim
theorem tendsto_nhds_lem_164 (h : aux_sym_6440.aux_sym_9799 b b') (x : M.F) :
    Tendsto (fun n => aux_sym_6129 ((c n).aux_sym_10573.aux_sym_4638 x) b) atTop (𝓝 (aux_sym_6129 x b)) ∧
      Tendsto (fun n => aux_sym_6129 ((c n).aux_sym_10573.aux_sym_4638 x) b') atTop (𝓝 (-aux_sym_6129 x b)) := by
  have hw := tendsto_iff_dist_tendsto_zero.2 (tendsto_nhds_lem_154 hc)
  have hw' : Tendsto (fun n => ((n + 1 : ℕ) : ℝ≥0)⁻¹ • (c n).z') atTop (𝓝 b') :=
    tendsto_iff_dist_tendsto_zero.2 ((tendsto_nhds_lem_154 hc).congr fun n => ((hc n).dist_le' h).symm)
  have aux_sym_2926 n : aux_sym_2804 ((c n).aux_sym_10573.aux_sym_4638 x) ≤ aux_sym_2804 x := ((c n).aux_sym_10573.aux_eq_lem_13179 x).le
  have sum n := ((c n).aux_sym_2786.aux_sym_6701 _).1 (aux_lem_13120 (c n) x)
  have aux_sym_3679 := (tendsto_nhds_lem_32 (y := fun _ => x) (fun _ => le_rfl) hw).add_const (aux_sym_6129 x b)
  simp only [sub_add_cancel, zero_add] at aux_sym_3679
  have l₁ := aux_sym_3679.sub (tendsto_nhds_lem_32 aux_sym_2926 hw)
  have l₂ := aux_sym_3679.neg.sub (tendsto_nhds_lem_32 aux_sym_2926 hw')
  rw [sub_zero] at l₁ l₂
  refine ⟨l₁.congr fun n => ?_, l₂.congr fun n => ?_⟩ <;>
    simp only [eq_of_nnreal_lem_359, eq_neg_of_add_eq_zero_right (sum n), (c n).aux_eq_lem_11726] <;> ring
theorem dist_le_lem_218 (h : aux_sym_6440.aux_sym_9799 b b') {N : aux_sym_3844.{0} K} {g : aux_sym_3844.AuxStruct334 M N} {V' : N.F}
    (hg : aux_sym_3844.AuxNs2751 g b V') (n : ℕ) (x y : M.F) :
    dist (g.aux_sym_4638 x) (g.aux_sym_4638 y) ≤ dist ((c n).aux_sym_10573.aux_sym_4638 x) ((c n).aux_sym_10573.aux_sym_4638 y) := by
  have aux_sym_2786 := aux_lem_2215 g h (by rw [aux_sym_876, hg.aux_sym_4277, aux_sym_876])
  have aux_sym_1626 z : g.aux_sym_4638 ((c n).aux_sym_10573.aux_sym_4638 z) = g.aux_sym_4638 z := (hc n).aux_eq_lem_10121 n.succ_ne_zero g aux_sym_2786
    (hg.aux_sym_4277 z).le (aux_eq_lem_12471 hg.aux_sym_2786 aux_sym_2786 (hg.aux_sym_10934 b') ▸ hg.aux_sym_10934 z)
  simpa [aux_sym_1626] using g.aux_lem_6366.dist_le_mul ((c n).aux_sym_10573.aux_sym_4638 x) ((c n).aux_sym_10573.aux_sym_4638 y)

end AuxNs3783

theorem of_dist_lem_9 {M N P : aux_sym_3844.{0} K} {g : aux_sym_3844.AuxStruct334 M N} {D : aux_sym_3844.AuxStruct334 M P}
    {V : M.F} {V' : N.F} {W : P.F} (hg : aux_sym_3844.AuxNs2751 g V V') (aux_sym_2786 : aux_sym_6440.aux_sym_9799 (D.aux_sym_4638 V) W)
    (aux_sym_10934 : ∀ x, aux_sym_6440.AuxNs5301 (D.aux_sym_4638 V) W (D.aux_sym_4638 x)) (aux_sym_4277 : ∀ x, aux_sym_6129 (D.aux_sym_4638 x) (D.aux_sym_4638 V) = aux_sym_6129 x V)
    (le : ∀ x y, dist (g.aux_sym_4638 x) (g.aux_sym_4638 y) ≤ dist (D.aux_sym_4638 x) (D.aux_sym_4638 y)) :
    aux_sym_3844.AuxNs2751 D V W := by
  have shift (t : ℝ≥0) z : D.aux_sym_4638 (z ⊞₂ t • V) = D.aux_sym_4638 z ⊞₂ t • D.aux_sym_4638 V := by
    rw [D.aux_eq_lem_15705, D.eq_of_nnreal_lem_300]
    rw [D.eq_of_nnreal_lem_300, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, aux_sym_4277]
  have ge x y : dist (D.aux_sym_4638 x) (D.aux_sym_4638 y) ≤ dist (g.aux_sym_4638 x) (g.aux_sym_4638 y) := by
    refine hg.dist_nnreal_eq_lem_3 x y ▸ le_ciInf fun t => ?_
    rw [← (aux_sym_2786.smul t).dist_lem_19 (aux_sym_2786.of_nnreal_lem_149 (aux_sym_10934 x) t) (aux_sym_2786.of_nnreal_lem_149 (aux_sym_10934 y) t),
      ← shift, ← shift]
    simpa using D.aux_lem_6366.dist_le_mul (x ⊞₂ t • V) (y ⊞₂ t • V)
  exact ⟨aux_sym_2786, aux_sym_10934, aux_sym_4277, fun x y => le_antisymm (ge x y) (le x y) ▸ hg.dist_eq x y⟩
theorem aux_le_lem_7466 (S : AuxNs3481 K G) (b b' : S.src.M.F) (h : aux_sym_6440.aux_sym_9799 (S.d.aux_sym_4638 b) (S.d.aux_sym_4638 b'))
    (hb : ∀ g, S.src.a.aux_sym_4638 g b = b) (hb' : ∀ g, S.src.a.aux_sym_4638 g b' = b') :
    ∃ (T : AuxNs3481 K G) (E : Ext S T) (c : AuxNs1852 S.src.a T.src.a),
      aux_sym_3844.AuxNs2751 c.toAuxStruct334 b (E.i.aux_sym_4638 b') ∧ (∀ x, aux_sym_6440.AuxNs5301 b b' x → c.aux_sym_4638 x = E.i.aux_sym_4638 x) ∧
      ∀ x, aux_sym_6129 (S.d.aux_sym_4638 x) (S.d.aux_sym_4638 b) ≤ aux_sym_6129 x b → aux_sym_6440.AuxNs5301 (S.d.aux_sym_4638 b) (S.d.aux_sym_4638 b') (S.d.aux_sym_4638 x) →
        T.d.aux_sym_4638 (c.aux_sym_4638 x) = E.i'.aux_sym_4638 (S.d.aux_sym_4638 x) := by
  have aux_sym_9255 := aux_lem_12181 S.d.toAuxStruct334 h
  choose c hc using fun n : ℕ => aux_exists_lem_210 aux_sym_9255 n.succ_ne_zero
  have aux_sym_960 := (hyperfilter_le_cofinite (α := ℕ)).trans Nat.cofinite_eq_atTop.le
  obtain ⟨T, ⟨E⟩⟩ := aux_exists_lem_128 (hyperfilter ℕ) S
  have one : ∀ _ : ℕ, S.src.M.aux_sym_127 = 1 := fun _ => S.src.one
  obtain ⟨D, hgr, h_step_5932⟩ := E.U.aux_eq_lem_3795 one Set.univ univ_mem fun n _ => (c n).aux_sym_10573
  have lim x := h_step_5932 x _ fun _ _ => rfl
  have aux_sym_4773 x (hx : aux_sym_6440.AuxNs5301 b b' x) : D.aux_sym_4638 x = E.i.aux_sym_4638 x := by
    rw [(lim x).2, E.aux_eq_lem_9457]
    exact congrArg _ (funext fun n => aux_eq_lem_16593 (c n) ((hc n).aux_sym_10934 x hx))
  have h_step_13678 := aux_sym_4773 b aux_sym_9255.aux_sym_5519
  have aux_sym_5674 x : aux_sym_6129 (D.aux_sym_4638 x) (E.i.aux_sym_4638 b) = aux_sym_6129 x b ∧ aux_sym_6129 (D.aux_sym_4638 x) (E.i.aux_sym_4638 b') = -aux_sym_6129 x b := by
    have l := tendsto_nhds_lem_164 hc aux_sym_9255 x
    refine ⟨tendsto_nhds_unique ?_ (l.1.mono_left aux_sym_960),
      tendsto_nhds_unique ?_ (l.2.mono_left aux_sym_960)⟩ <;>
      rw [(lim x).2, E.aux_eq_lem_9457] <;> exact E.U.tendsto_nhds_lem_260 one (lim x).1 (AuxNs458.const _)
  obtain ⟨N, g, V', hg⟩ := aux_sym_3844.aux_exists_lem_313 S.src.M b
  have aux_sym_2786 : aux_sym_6440.aux_sym_9799 (D.aux_sym_4638 b) (E.i.aux_sym_4638 b') := h_step_13678 ▸ (aux_lem_8935 _ _).2 aux_sym_9255
  refine ⟨T, E.toExt, ⟨D, fun g ι _ A => ?_⟩,
    of_dist_lem_9 hg aux_sym_2786 (fun x => (aux_sym_2786.aux_sym_6701 _).2 ?_) (fun x => h_step_13678 ▸ (aux_sym_5674 x).1)
      (fun x y => ?_), aux_sym_4773, fun x hip hk => ?_⟩
  · rw [hgr ι _ _ fun _ _ => rfl, hgr ι A _ fun _ _ => rfl, E.act]
    refine congrArg _ (funext fun n => ?_)
    have fix := (hc n).aux_decl_66 aux_sym_9255 _ g (hb g) (hb' g)
    exact aux_eq_lem_10913 _ _ g fix.1 fix.2 ι A
  · rw [h_step_13678, (aux_sym_5674 x).1, (aux_sym_5674 x).2, add_neg_cancel]
  · rw [(lim x).2, (lim y).2]
    exact ge_of_tendsto (E.U.tendsto_nhds_lem_268 one (lim x).1 (lim y).1)
      (.of_forall fun n => dist_le_lem_218 hc aux_sym_9255 hg n x y)
  · show T.d.aux_sym_4638 (D.aux_sym_4638 x) = _
    rw [(lim x).2, E.aux_eq_lem_6384 (lim x).1, E.aux_eq_lem_2926]
    exact congrArg _ (funext fun n => (hc n).aux_eq_lem_10121 n.succ_ne_zero S.d.toAuxStruct334 h hip hk)
theorem aux_eq_lem_10699 (O : AuxNs12 K G) (V : O.M.F) (hV : ∀ g, O.a.aux_sym_4638 g V = V) :
    ∃ (O' : AuxNs12 K G) (c : AuxNs1852 O.a O'.a) (V' : O'.M.F),
      aux_sym_3844.AuxNs2751 c.toAuxStruct334 V V' ∧ ∀ g, O'.a.aux_sym_4638 g V' = V' := by
  obtain ⟨N, d, V', a', aux_sym_8744, aux_sym_2144, fix, -⟩ := aux_sym_3844.aux_eq_lem_1427 O.M V ⟨O.a.toAuxStruct247, O.a.aux_sym_6360⟩ hV
  exact ⟨⟨N, ⟨a'.toAuxStruct247, a'.aux_sym_6360⟩, (aux_eq_lem_13353 d).trans O.one⟩, ⟨d, aux_sym_2144⟩, V', aux_sym_8744, fix⟩

end aux_sym_4249.aux_sym_1256.AuxNs478
