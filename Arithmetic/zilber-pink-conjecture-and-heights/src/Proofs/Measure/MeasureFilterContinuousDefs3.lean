module

public import Proofs.Measure.MeasureTendstoEventually21

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028
open aux_sym_10020

structure AuxNs3146 {X Y : Type*} [AuxNs4291 X] [MetricSpace Y] [aux_sym_10020 Y] (ι : X → Y) : Prop where
  aux_sym_6129 : ∀ x z, aux_sym_10020.aux_sym_6129 (ι x) (ι z) = aux_sym_6129 x z

namespace AuxNs3146
variable {X Y : Type*} [AuxNs4291 X] [MetricSpace Y] [aux_sym_10020 Y] [AuxNs355 Y] {ι : X → Y}
  (h : AuxNs3146 ι)
include h

omit [AuxNs355 Y] in
theorem aux_sym_9005 (x : X) : aux_sym_10020.aux_sym_2804 (ι x) ^ 2 = AuxNs4291.aux_sym_6129 x x := by
  rw [← aux_sym_10020.aux_sym_2604, h.aux_sym_6129]
omit [AuxNs355 Y] in
theorem aux_sym_2804 (x : X) : aux_sym_10020.aux_sym_2804 (ι x) = aux_sym_2804 x := by
  rw [← sq_eq_sq₀ (aux_sym_10020.aux_sym_6881 _) dist_nonneg, h.aux_sym_9005, AuxNs4291.aux_sym_9005]
omit [AuxNs355 Y] in
theorem aux_sym_330 (x z : X) : dist (ι x) (ι z) = dist x z := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, aux_sym_10020.dist_lem, AuxNs4291.aux_sym_4449, h.aux_sym_9005,
    h.aux_sym_9005, h.aux_sym_6129]
omit [AuxNs355 Y] in
theorem aux_sym_256 : ι 0 = 0 := by
  rw [← aux_sym_10020.aux_iff_lem_479, h.aux_sym_2804]
  exact dist_self _
theorem smul (t : ℝ≥0) (x : X) : ι (t • x) = t • ι x := by
  rw [← dist_eq_zero, ← sq_eq_zero_iff, aux_sym_10020.dist_lem, aux_sym_10020.aux_eq_lem_14871, aux_sym_10020.eq_of_nnreal_lem_359]
  simp only [mul_pow, h.aux_sym_9005, h.aux_sym_6129, AuxNs4291.aux_sym_3973, AuxNs4291.eq_of_nnreal_lem_418]
  ring
theorem box (x z : X) : ι (x ⊞ z) = ι x ⊞₂ ι z := by
  have aux_sym_6544 : aux_sym_10020.aux_sym_2804 (ι x ⊞₂ ι z) ^ 2 = AuxNs4291.aux_sym_6129 (x ⊞ z) (x ⊞ z) := by
    rw [aux_sym_10020.aux_eq_lem_15214, h.aux_sym_9005, h.aux_sym_9005, h.aux_sym_6129, AuxNs4291.fld_2006]
  refine aux_sym_10020.aux_eq_lem_16131 ?_ ?_
  · exact (sq_le_sq₀ (aux_sym_10020.aux_sym_6881 _) (aux_sym_10020.aux_sym_6881 _)).1 (by rw [aux_sym_6544, h.aux_sym_9005])
  · rw [aux_sym_6544, h.aux_sym_6129, h.aux_sym_6129]
    linarith [AuxNs4291.fld_1384 x x z, AuxNs4291.fld_1384 z x z, AuxNs4291.fld_2006 x z,
      AuxNs4291.aux_sym_876 (x ⊞ z) x, AuxNs4291.aux_sym_876 (x ⊞ z) z, AuxNs4291.aux_sym_876 z x]
end AuxNs3146

namespace AuxStruct10
variable {R : AuxNs6363} {S : AuxStruct10 R} {u : ℕ → ℕ} (P : S.d.AuxNs1547 R.U u S.lam)

theorem dist_eq_lem_23 {x z : S.auxDef_11078} {c c' : ℕ} {y y' : ℕ → S.A.M.F} (h : S.aux_sym_96 y x) (h' : S.aux_sym_96 y' z)
    (sl : S.A.AuxNs3690 S.lam c y) (sl' : S.A.AuxNs3690 S.lam c' y') :
    dist (P.cls y) (P.cls y') = dist x z := by
  refine tendsto_nhds_unique ?_ (h.tendsto_nhds_lem_268 h')
  simpa using P.aux_sym_8151 _ y y' 1 (MeasureTendstoNs.aux_lem_24710 sl (le_max_left c c'))
    (MeasureTendstoNs.aux_lem_24710 sl' (le_max_right c c'))
theorem aux_eq_lem_8598 : ∃ ι : S.X → aux_sym_6440 P.𝔏, AuxNs3146 ι ∧ (∀ x, (ι x).aux_sym_2728 = ι x) ∧
    ∀ (x : S.X) c y, S.aux_sym_96 y x.1 → S.A.AuxNs3690 S.lam c y → ι x = P.cls y := by
  set D : Set S.X := ⋃ a, S.aux_decl_379 a
  have ex : ∀ d : D, ∃ c y, S.aux_sym_96 y d.1.1 ∧ S.A.AuxNs3690 S.lam c y := fun d =>
    let ⟨c, y, _, _, hy, _, _, _, sl, _⟩ := le_of_i_union_lem d.2 d.2; ⟨c, y, hy, sl⟩
  choose c q hq aux_sym_8119 using ex
  have hu : UniformContinuous fun d : D => P.cls (q d) := (Isometry.of_dist_eq fun d d' : D =>
    dist_eq_lem_23 P (hq d) (hq d') (aux_sym_8119 d) (aux_sym_8119 d')).uniformContinuous
  have hi := isUniformInducing_val D
  have hr := S.i_union_lem_10.denseRange_val
  obtain ⟨ι, hc, hι⟩ : ∃ ι : S.X → aux_sym_6440 P.𝔏, Continuous ι ∧ ∀ d : D, ι d = P.cls (q d) :=
    ⟨_, (uniformContinuous_uniformly_extend hi hr hu).continuous, uniformly_extend_of_ind hi hr hu⟩
  have key : ∀ (x : S.X) c y, S.aux_sym_96 y x.1 → S.A.AuxNs3690 S.lam c y → ι x = P.cls y :=
    fun x c y hy sl => (hι ⟨x, i_union_mem_lem hy sl⟩).trans
      (dist_eq_zero.1 ((dist_eq_lem_23 P (hq _) hy (aux_sym_8119 _) sl).trans (dist_self _)))
  refine ⟨ι, ⟨fun x z => ?_⟩, fun x => ?_, key⟩
  · refine eq_of_continuous_lem_6 (f := fun w : S.X × S.X => aux_sym_10020.aux_sym_6129 (ι w.1) (ι w.2)) ?_
      AuxNs4291.continuous_lem_125 ?_ x z
    · exact aux_sym_10020.continuous_lem_125.comp ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd))
    · intro x z c y y' hy hy' sl sl'
      simp only [key x c y hy sl, key z c y' hy' sl']
      exact tendsto_nhds_unique (P.aux_sym_9132 c y y' sl sl') (hy.tendsto_nhds_lem_260 hy')
  · have hm : (ι x).aux_sym_181 = 0 := by
      refine eq_of_continuous_lem_3 (f := fun w => (ι w).aux_sym_181) ?_ continuous_const ?_ x
      · exact (aux_sym_10020.continuous_lem_125.comp (continuous_const.prodMk hc)).congr fun w =>
          (aux_sym_6440.aux_eq_lem_2372 1 _).trans (one_mul _)
      · intro x c y hy sl
        simp only [key x c y hy sl]
        exact tendsto_nhds_unique (P.aux_sym_6837 c y sl) hy.1.mean.tendsto_div_nhds_zero
    rw [aux_sym_6440.aux_sym_2728, hm, neg_zero, aux_sym_6440.aux_eq_lem_6083]
end AuxStruct10

end aux_sym_4249.AuxNs1028
