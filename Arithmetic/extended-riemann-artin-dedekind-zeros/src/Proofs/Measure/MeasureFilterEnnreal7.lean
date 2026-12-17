module
public import Proofs.Measure.MeasureMatrixPrime
import Proofs.Measure.MeasurableMeasureIntegrable61

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355

namespace aux_sym_6440
variable {L : Type*} [aux_sym_7861 L]

theorem aux_lem_30296 (hm : aux_sym_127 L = 1) (x y : aux_sym_6440 L) : IsProbabilityMeasure (aux_decl_825 x y) :=
  ⟨by rw [← ofReal_measureReal (measure_ne_top _ _), aux_eq_lem_11026, hm, ENNReal.ofReal_one]⟩

theorem eq_of_nnreal_lem_379 {t : ℝ≥0} (ht : t ≠ 0) (x y : aux_sym_6440 L) :
    aux_decl_825 (t • x) (t • y) = (aux_decl_825 x y).map fun z => (t : ℝ) • z := by
  rw [aux_eq_lem_22, aux_eq_lem_22, eq_of_nnreal_lem_490]
  rfl

theorem measure_eq_lem_9 (hm : aux_sym_127 L = 1) : aux_decl_825 (0 : aux_sym_6440 L) 0 = Measure.dirac 0 :=
  eq_of_measure_lem_10 _ _ fun a b => by
    rw [Measure.real, Measure.dirac_apply' _ (measurableSet_Ici.prod measurableSet_Ici), aux_sym_8603, aux_sym_8603]
    by_cases h : a ≤ 0 ∧ b ≤ 0
    · rw [Set.indicator_of_mem (show (0 : ℝ × ℝ) ∈ Ici a ×ˢ Ici b from h)]
      simp only [h.1, h.2, ↓reduceIte, inf_idem, Pi.one_apply, ENNReal.toReal_one]
      exact hm.symm
    · rw [Set.indicator_of_notMem (show (0 : ℝ × ℝ) ∉ Ici a ×ˢ Ici b from h), ENNReal.toReal_zero]
      rcases not_and_or.1 h with h | h <;> simp [h, aux_sym_7861.val_bot]
end aux_sym_6440

private theorem of_finset_lem_267 {c c' : ℕ} (h : c ≠ c') (I : Finset aux_sym_247) :
    Disjoint (I.image (aux_sym_247.aux_sym_240 c)) (I.image (aux_sym_247.aux_sym_240 c')) :=
  Finset.disjoint_left.2 fun n hn hn' => by
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
    obtain ⟨m', -, e⟩ := Finset.mem_image.1 hn'
    exact h (aux_sym_247.aux_lem_20930 e).1.symm

namespace AuxNs5145
variable (P : AuxNs5145) {I : Finset aux_sym_247} {x x' : aux_sym_1917 aux_sym_247}

instance (x x' : aux_sym_1917 aux_sym_247) : IsProbabilityMeasure (aux_sym_6440.aux_decl_825 (P.F x) (P.F x')) :=
  aux_sym_6440.aux_lem_30296 (L := P.M.Sub Unit) P.rep.mass _ _

theorem aux_eq_lem_8672 (hx : x.AuxNs392) (hx' : x'.AuxNs392) (g : aux_sym_4202 aux_sym_247) :
    aux_sym_6440.aux_decl_825 (P.F (x.move g.1)) (P.F (x'.move g.1)) = aux_sym_6440.aux_decl_825 (P.F x) (P.F x') := by
  obtain ⟨a, hlg, ha⟩ := P.rep.aux_lem_23046 aux_sym_10855 P.model P.gen
  refine aux_sym_6440.eq_of_measure_lem_10 _ _ fun s t => ?_
  rw [aux_sym_6440.aux_eq_lem_1601, ← ha g x s hx, ← ha g x' t hx', ← map_inf ((a.hom g).app Unit)]
  exact (hlg g Unit _).symm

theorem aux_lem_32246 (hx : x.AuxNs6217 I) (hx' : x'.AuxNs6217 I) (c : ℕ) {w : ℝ} (hw : 0 < w) :
    aux_sym_6440.aux_decl_825 (P.F ((x.aux_decl_2 c).aux_sym_226 w)) (P.F ((x'.aux_decl_2 c).aux_sym_226 w)) =
      (aux_sym_6440.aux_decl_825 (P.F x) (P.F x')).map fun z => w • z := by
  obtain ⟨g, -, -, hg⟩ := eq_of_finset_lem_372 c I
  have ne : w.toNNReal ≠ 0 := (Real.toNNReal_pos.2 hw).ne'
  have aux_sym_4900 : ∀ y : aux_sym_1917 aux_sym_247, y.AuxNs6217 I → P.F ((y.aux_decl_2 c).aux_sym_226 w) = w.toNNReal • P.F (y.move g.1) :=
    fun y hy => by
      have h := P.rep.aux_sym_4900 aux_sym_10855 P.model (aux_sym_10855.move ⟨I, hy⟩ g.2) ne
      rw [hg y hy]
      rwa [Real.coe_toNNReal _ hw.le] at h
  rw [aux_sym_4900 x hx, aux_sym_4900 x' hx', aux_sym_6440.eq_of_nnreal_lem_379 ne, P.aux_eq_lem_8672 ⟨I, hx⟩ ⟨I, hx'⟩, Real.coe_toNNReal _ hw.le]

theorem prod_of_finset_lem_3 {I' : Finset aux_sym_247} {y y' : aux_sym_1917 aux_sym_247} (hx : x.AuxNs6217 I) (hx' : x'.AuxNs6217 I) (hy : y.AuxNs6217 I')
    (hy' : y'.AuxNs6217 I') (hd : Disjoint I I') : aux_sym_6440.aux_decl_825 (P.F (x.add y)) (P.F (x'.add y')) =
      ((aux_sym_6440.aux_decl_825 (P.F x) (P.F x')).prod (aux_sym_6440.aux_decl_825 (P.F y) (P.F y'))).map fun p => p.1 + p.2 := by
  have gen : ∀ {z : aux_sym_1917 aux_sym_247} {A : Finset aux_sym_247}, z.AuxNs6217 A → ∀ a,
      (P.F z).step a ∈ {S | AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 P.F A) Unit S} :=
    fun hz a => AuxStruct26.AuxNs457.gen ⟨_, a, ⟨_, hz⟩, hz, rfl⟩
  rw [P.add I I' x y hx hy hd, P.add I I' x' y' hx' hy' hd]
  exact aux_sym_3844.Indep.aux_eq_lem_11724 (P.prod.aux_lem_150 hd) (AuxStruct26.aux_lem_6871 _) (AuxStruct26.aux_lem_6871 _) P.rep.mass (gen hx) (gen hy) (gen hx')
    (gen hy')

theorem aux_lem_26793 (hx : x.AuxNs6217 I) (hx' : x'.AuxNs6217 I) {J : Type} [Fintype J] [DecidableEq J] {c : J → ℕ}
    (hc : Function.Injective c) {w : J → ℝ} (hw : ∀ k, 0 < w k) (s : Finset J) :
    aux_sym_6440.aux_decl_825 (P.F (aux_sym_1917.aux_sym_39 s fun k => (x.aux_decl_2 (c k)).aux_sym_226 (w k)))
        (P.F (aux_sym_1917.aux_sym_39 s fun k => (x'.aux_decl_2 (c k)).aux_sym_226 (w k))) =
      (Measure.pi fun _ : J => aux_sym_6440.aux_decl_825 (P.F x) (P.F x')).map fun ω => ∑ k ∈ s, w k • ω k := by
  have on : ∀ {z : aux_sym_1917 aux_sym_247}, z.AuxNs6217 I → ∀ t : Finset J,
      (aux_sym_1917.aux_sym_39 t fun k => (z.aux_decl_2 (c k)).aux_sym_226 (w k)).AuxNs6217 (t.biUnion fun k => I.image (aux_sym_247.aux_sym_240 (c k))) :=
    fun hz t => aux_sym_1917.i_union_of_finset_lem_4 _ _ _ (fun k _ => (hz.aux_decl_2 _).aux_sym_226 (hw k))
      fun k _ k' _ hk => of_finset_lem_267 (hc.ne hk) I
  induction s using Finset.induction_on with
  | empty =>
    rw [aux_sym_1917.aux_eq_lem_8, aux_sym_1917.aux_eq_lem_8, P.rep.zero, aux_sym_6440.measure_eq_lem_9 (L := P.M.Sub Unit) P.rep.mass]
    simp only [Finset.sum_empty]
    rw [Measure.map_const, measure_univ, one_smul]
  | insert k t hk ih =>
    rw [aux_sym_1917.eq_of_finset_lem_8, aux_sym_1917.eq_of_finset_lem_8, measure_sum_mem_of_finset_lem _ w hk, ← ih, ← P.aux_lem_32246 hx hx' (c k) (hw k)]
    refine P.prod_of_finset_lem_3 ((hx.aux_decl_2 _).aux_sym_226 (hw k)) ((hx'.aux_decl_2 _).aux_sym_226 (hw k)) (on hx t) (on hx' t) ?_
    refine (Finset.disjoint_biUnion_right _ _ _).2 fun k' hk' => of_finset_lem_267 (hc.ne ?_) I
    rintro rfl
    exact hk hk'
end AuxNs5145

theorem AuxNs5728.finset_eq_lem_79 (W : AuxNs5728) (x : aux_sym_1917 aux_sym_247) :
    W.AuxNs283 x = aux_sym_1917.aux_sym_39 Finset.univ fun c : W.s => (x.aux_decl_2 c).aux_sym_226 (W.w c) := by
  funext t
  simp only [AuxNs5728.AuxNs283, aux_sym_1917.aux_sym_39, Finset.univ_eq_attach]
  split_ifs
  · exact (Finset.sup_attach W.s fun c => aux_sym_1917.aux_sym_226 (W.w c) (aux_sym_1917.aux_decl_2 c x) t).symm
  · exact (Finset.inf_attach W.s fun c => aux_sym_1917.aux_sym_226 (W.w c) (aux_sym_1917.aux_decl_2 c x) t).symm

end aux_sym_4249
