module

public import Proofs.Measure.MeasureMatrixPrime
import Proofs.Measure.MeasurableMeasureIntegrableLe

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355

namespace aux_sym_6440
variable {L : Type*} [aux_sym_7861 L]

theorem aux_lem_30296 (hm : aux_sym_127 L = 1) (x y : aux_sym_6440 L) : IsProbabilityMeasure (aux_decl_825 x y) :=
  isProbabilityMeasure_iff_real.2 (by rw [aux_eq_lem_11026, hm])

theorem eq_of_nnreal_lem_379 {t : ℝ≥0} (ht : t ≠ 0) (x y : aux_sym_6440 L) :
    aux_decl_825 (t • x) (t • y) = (aux_decl_825 x y).map fun z => (t : ℝ) • z :=
  eq_of_measure_lem_10 _ _ fun a b => by
    have pos : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), aux_sym_10291 ht, aux_sym_10291 ht,
      ← aux_eq_lem_1601]
    congr 1
    ext z
    simp only [mem_preimage, mem_prod, mem_Ici, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, div_le_iff₀' pos]

theorem measure_eq_lem_9 (hm : aux_sym_127 L = 1) : aux_decl_825 (0 : aux_sym_6440 L) 0 = Measure.dirac 0 :=
  eq_of_measure_lem_10 _ _ fun a b => by
    rw [Measure.real, Measure.dirac_apply' _ (measurableSet_Ici.prod measurableSet_Ici), aux_sym_8603, aux_sym_8603]
    by_cases ha : a ≤ 0 <;> by_cases hb : b ≤ 0 <;>
      simp [indicator, ha, hb, aux_sym_7861.val_bot, Prod.le_def, ← hm, aux_sym_127]
end aux_sym_6440

namespace AuxNs5145
variable (P : AuxNs5145) {I : Finset aux_sym_247} {x x' : aux_sym_1917 aux_sym_247}

instance (x x' : aux_sym_1917 aux_sym_247) : IsProbabilityMeasure (aux_sym_6440.aux_decl_825 (P.F x) (P.F x')) :=
  aux_sym_6440.aux_lem_30296 (L := P.M.Sub Unit) P.rep.mass _ _

theorem aux_eq_lem_8672 (hx : x.AuxNs392) (hx' : x'.AuxNs392) (g : aux_sym_4202 aux_sym_247) :
    aux_sym_6440.aux_decl_825 (P.F (x.move g.1)) (P.F (x'.move g.1)) = aux_sym_6440.aux_decl_825 (P.F x) (P.F x') := by
  obtain ⟨act, aux_sym_6360, step⟩ := P.rep.aux_lem_23046 aux_sym_10855 P.model P.gen
  refine aux_sym_6440.eq_of_measure_lem_10 _ _ fun a b => ?_
  rw [aux_sym_6440.aux_eq_lem_1601, ← step g x a hx, ← step g x' b hx']
  exact (aux_sym_6360 g Unit _).symm.trans (congrArg aux_sym_3844.aux_sym_6360 ((act.hom g).aux_eq_lem_2067 _ _))

theorem aux_lem_32246 (hx : x.AuxNs6217 I) (hx' : x'.AuxNs6217 I) (c : ℕ) {w : ℝ} (hw : 0 < w) :
    aux_sym_6440.aux_decl_825 (P.F ((x.aux_decl_2 c).aux_sym_226 w)) (P.F ((x'.aux_decl_2 c).aux_sym_226 w)) =
      (aux_sym_6440.aux_decl_825 (P.F x) (P.F x')).map fun z => w • z := by
  lift w to ℝ≥0 using hw.le
  have ne : w ≠ 0 := (NNReal.coe_pos.1 hw).ne'
  obtain ⟨g, -, -, hg⟩ := eq_of_finset_lem_372 c I
  rw [P.rep.aux_sym_4900 aux_sym_10855 P.model ⟨_, hx.aux_decl_2 c⟩ ne, P.rep.aux_sym_4900 aux_sym_10855 P.model ⟨_, hx'.aux_decl_2 c⟩ ne,
    aux_sym_6440.eq_of_nnreal_lem_379 ne, hg x hx, hg x' hx', P.aux_eq_lem_8672 ⟨I, hx⟩ ⟨I, hx'⟩]

theorem prod_of_finset_lem_3 {I' : Finset aux_sym_247} {y y' : aux_sym_1917 aux_sym_247} (hx : x.AuxNs6217 I) (hx' : x'.AuxNs6217 I) (hy : y.AuxNs6217 I')
    (hy' : y'.AuxNs6217 I') (hd : Disjoint I I') : aux_sym_6440.aux_decl_825 (P.F (x.add y)) (P.F (x'.add y')) =
      ((aux_sym_6440.aux_decl_825 (P.F x) (P.F x')).prod (aux_sym_6440.aux_decl_825 (P.F y) (P.F y'))).map fun p => p.1 + p.2 := by
  have step : ∀ {A : Finset aux_sym_247} {z : aux_sym_1917 aux_sym_247}, z.AuxNs6217 A → ∀ a,
      AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 P.F A) Unit ((P.F z).step a) := fun hz a => .gen ⟨_, a, ⟨_, hz⟩, hz, rfl⟩
  rw [P.add _ _ _ _ hx hy hd, P.add _ _ _ _ hx' hy' hd]
  exact aux_sym_3844.Indep.aux_eq_lem_11724 (P.prod.aux_lem_150 hd) (AuxStruct26.aux_lem_6871 _) (AuxStruct26.aux_lem_6871 _) P.rep.mass (step hx) (step hy)
    (step hx') (step hy')

theorem aux_lem_26793 (hx : x.AuxNs6217 I) (hx' : x'.AuxNs6217 I) {J : Type} [Fintype J] [DecidableEq J] {c : J → ℕ}
    (hc : Function.Injective c) {w : J → ℝ} (hw : ∀ k, 0 < w k) (s : Finset J) :
    aux_sym_6440.aux_decl_825 (P.F (aux_sym_1917.aux_sym_39 s fun k => (x.aux_decl_2 (c k)).aux_sym_226 (w k)))
        (P.F (aux_sym_1917.aux_sym_39 s fun k => (x'.aux_decl_2 (c k)).aux_sym_226 (w k))) =
      (Measure.pi fun _ : J => aux_sym_6440.aux_decl_825 (P.F x) (P.F x')).map fun ω => ∑ k ∈ s, w k • ω k := by
  have aux_sym_9193 : ∀ {k k'}, k ≠ k' → Disjoint (I.image (aux_sym_247.aux_sym_240 (c k))) (I.image (aux_sym_247.aux_sym_240 (c k'))) := fun ne => by
    simp only [Finset.disjoint_left, Finset.mem_image]
    rintro _ ⟨n, -, rfl⟩ ⟨n', -, e⟩
    exact ne (hc (aux_sym_247.aux_lem_20930 e).1).symm
  have on : ∀ {z : aux_sym_1917 aux_sym_247}, z.AuxNs6217 I → ∀ s : Finset J, (aux_sym_1917.aux_sym_39 s fun k => (z.aux_decl_2 (c k)).aux_sym_226 (w k)).AuxNs6217
      (s.biUnion fun k => I.image (aux_sym_247.aux_sym_240 (c k))) := fun hz s =>
    aux_sym_1917.i_union_of_finset_lem_4 s _ _ (fun k _ => (hz.aux_decl_2 _).aux_sym_226 (hw k)) fun _ _ _ _ ne => aux_sym_9193 ne
  induction s using Finset.induction_on with
  | empty =>
    rw [aux_sym_1917.aux_eq_lem_8, aux_sym_1917.aux_eq_lem_8, P.rep.zero,
      aux_sym_6440.measure_eq_lem_9 (L := P.M.Sub Unit) P.rep.mass]
    simp
  | insert k s hk ih =>
    rw [aux_sym_1917.eq_of_finset_lem_8, aux_sym_1917.eq_of_finset_lem_8, measure_sum_mem_of_finset_lem _ w hk, ← ih, ← P.aux_lem_32246 hx hx' (c k) (hw k)]
    exact P.prod_of_finset_lem_3 ((hx.aux_decl_2 _).aux_sym_226 (hw k)) ((hx'.aux_decl_2 _).aux_sym_226 (hw k)) (on hx s) (on hx' s)
      ((Finset.disjoint_biUnion_right _ _ _).2 fun k' hk' => aux_sym_9193 fun e => hk (e ▸ hk'))
end AuxNs5145

theorem AuxNs5728.finset_eq_lem_79 (W : AuxNs5728) (x : aux_sym_1917 aux_sym_247) :
    W.AuxNs283 x = aux_sym_1917.aux_sym_39 Finset.univ fun c : W.s => (x.aux_decl_2 c).aux_sym_226 (W.w c) := by
  funext t
  simp only [AuxNs5728.AuxNs283, aux_sym_1917.aux_sym_39, Finset.univ_eq_attach]
  rw [Finset.sup_attach W.s fun c => (x.aux_decl_2 c).aux_sym_226 (W.w c) t,
    Finset.inf_attach W.s fun c => (x.aux_decl_2 c).aux_sym_226 (W.w c) t]

end aux_sym_4249
