module

public import Proofs.Measure.MeasureTendstoEventually

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028
open aux_sym_10020

structure AuxNs3146 {X Y : Type*} [AuxNs4291 X] [MetricSpace Y] [aux_sym_10020 Y] (ι : X → Y) : Prop where
  aux_sym_6129 : ∀ x z, aux_sym_10020.aux_sym_6129 (ι x) (ι z) = aux_sym_6129 x z

namespace AuxNs3146
variable {X Y : Type*} [AuxNs4291 X] [MetricSpace Y] [aux_sym_10020 Y] [AuxNs355 Y] {ι : X → Y} (h : AuxNs3146 ι)
include h

omit [AuxNs355 Y] in
theorem aux_sym_9005 (x : X) : aux_sym_10020.aux_sym_2804 (ι x) ^ 2 = AuxNs4291.aux_sym_6129 x x := by rw [← aux_sym_2604, h.aux_sym_6129]

omit [AuxNs355 Y] in
theorem aux_sym_2804 (x : X) : aux_sym_10020.aux_sym_2804 (ι x) = aux_sym_2804 x := by
  rw [← sq_eq_sq₀ (aux_sym_6881 _) dist_nonneg, h.aux_sym_9005, AuxNs4291.aux_sym_9005]

omit [AuxNs355 Y] in
theorem aux_sym_330 (x z : X) : dist (ι x) (ι z) = dist x z := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_lem, h.aux_sym_9005, h.aux_sym_9005, h.aux_sym_6129, AuxNs4291.aux_sym_4449]

omit [AuxNs355 Y] in
theorem aux_sym_256 : ι 0 = 0 := aux_iff_lem_479.1 (by rw [h.aux_sym_2804, AuxNs1028.aux_sym_2804, dist_self])

theorem smul (t : ℝ≥0) (x : X) : ι (t • x) = t • ι x := by
  rw [← dist_eq_zero, ← pow_eq_zero_iff two_ne_zero, dist_lem, aux_eq_lem_14871, mul_pow, eq_of_nnreal_lem_359, h.aux_sym_9005,
    h.aux_sym_9005, h.aux_sym_6129, AuxNs4291.eq_of_nnreal_lem_418, AuxNs4291.aux_sym_3973]
  ring

theorem box (x z : X) : ι (x ⊞ z) = ι x ⊞₂ ι z := by
  have e : aux_sym_10020.aux_sym_2804 (ι x ⊞₂ ι z) ^ 2 = AuxNs4291.aux_sym_6129 (x ⊞ z) (x ⊞ z) := by
    rw [aux_eq_lem_15214, h.aux_sym_9005, h.aux_sym_9005, h.aux_sym_6129, AuxNs4291.fld_2006]
  refine aux_eq_lem_16131 ((sq_le_sq₀ (aux_sym_6881 _) (aux_sym_6881 _)).1 (by rw [e, h.aux_sym_9005])) ?_
  rw [e, h.aux_sym_6129, h.aux_sym_6129, AuxNs4291.fld_2006, AuxNs4291.aux_sym_876 (x ⊞ z), AuxNs4291.aux_sym_876 (x ⊞ z)]
  linarith [AuxNs4291.fld_1384 x x z, AuxNs4291.fld_1384 z x z, AuxNs4291.aux_sym_876 x z]
end AuxNs3146

namespace AuxStruct10
variable {R : AuxNs6363} {S : AuxStruct10 R} {u : ℕ → ℕ} (P : S.d.AuxNs1547 R.U u S.lam)

theorem dist_eq_lem_23 {x z : S.auxDef_11078} {c c' : ℕ} {y y' : ℕ → S.A.M.F} (h : S.aux_sym_96 y x) (h' : S.aux_sym_96 y' z)
    (sl : S.A.AuxNs3690 S.lam c y) (sl' : S.A.AuxNs3690 S.lam c' y') : dist (P.cls y) (P.cls y') = dist x z := by
  have lim := P.aux_sym_8151 (max c c') y y' 1 (MeasureTendstoNs.aux_lem_24710 sl (le_max_left _ _))
    (MeasureTendstoNs.aux_lem_24710 sl' (le_max_right _ _))
  simp only [one_smul] at lim
  exact tendsto_nhds_unique lim (h.tendsto_nhds_lem_268 h')

theorem aux_eq_lem_8598 : ∃ ι : S.X → aux_sym_6440 P.𝔏, AuxNs3146 ι ∧ (∀ x, (ι x).aux_sym_2728 = ι x) ∧
    ∀ (x : S.X) c y, S.aux_sym_96 y x.1 → S.A.AuxNs3690 S.lam c y → ι x = P.cls y := by
  have rep : ∀ x : (⋃ a, S.aux_decl_379 a), ∃ y c, S.aux_sym_96 y x.1.1 ∧ S.A.AuxNs3690 S.lam c y := fun x => by
    obtain ⟨c, y, -, -, hy, -, -, -, sl, -⟩ := le_of_i_union_lem x.2 x.2
    exact ⟨y, c, hy, sl⟩
  choose r c hr sl using rep
  have aux_sym_10973 : LipschitzWith 1 fun x => P.cls (r x) := .mk_one fun x z =>
    (dist_eq_lem_23 P (hr x) (hr z) (sl x) (sl z)).le
  have cont := (S.i_union_lem_10.lipschitzWith_extend aux_sym_10973).continuous
  have val : ∀ (x : S.X) c y, S.aux_sym_96 y x.1 → S.A.AuxNs3690 S.lam c y →
      S.i_union_lem_10.extend (fun x => P.cls (r x)) x = P.cls y := fun x c y h sl' => by
    have mem := i_union_mem_lem h sl'
    rw [S.i_union_lem_10.extend_eq aux_sym_10973.continuous ⟨x, mem⟩, ← dist_eq_zero, dist_eq_lem_23 P (hr _) h (sl _) sl', dist_self]
  refine ⟨_, ⟨fun x z => ?_⟩, fun x => ?_, val⟩
  · refine eq_of_continuous_lem_6 (f := fun p => aux_sym_10020.aux_sym_6129 (S.i_union_lem_10.extend _ p.1) (S.i_union_lem_10.extend _ p.2))
      (g := fun p => aux_sym_6129 p.1 p.2) (continuous_lem_125.comp (cont.prodMap cont)) AuxNs4291.continuous_lem_125
      (fun x z c y y' h h' sl sl' => ?_) x z
    simp only [val x c y h sl, val z c y' h' sl']
    exact tendsto_nhds_unique (P.aux_sym_9132 c y y' sl sl') (h.tendsto_nhds_lem_260 h')
  · have mean : Continuous (aux_sym_6440.aux_sym_181 : aux_sym_6440 P.𝔏 → ℝ) :=
      (LipschitzWith.of_dist_le' (K := 1) fun a b => by
        rw [one_mul, Real.dist_eq, ← sq_le_sq₀ (abs_nonneg _) dist_nonneg, sq_abs, aux_sym_6440.dist_eq_lem_100 P.v.aux_sym_1852 a b]
        exact le_add_of_nonneg_left (sq_nonneg _)).continuous
    have zero : (S.i_union_lem_10.extend (fun x => P.cls (r x)) x).aux_sym_181 = 0 := by
      refine eq_of_continuous_lem_3 (mean.comp cont) (g := fun _ => 0) continuous_const (fun x c y h sl => ?_) x
      rw [Function.comp, val x c y h sl]
      exact tendsto_nhds_unique (P.aux_sym_6837 c y sl) h.1.mean.tendsto_div_nhds_zero
    rw [aux_sym_6440.aux_sym_2728, zero, neg_zero, aux_sym_6440.aux_eq_lem_6083]
end AuxStruct10

end aux_sym_4249.AuxNs1028
