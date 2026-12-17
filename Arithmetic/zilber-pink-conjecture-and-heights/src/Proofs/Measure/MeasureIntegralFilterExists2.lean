module
public import Proofs.Measure.MeasureMatrixFilterDefs8
public import Proofs.Measure.MeasureFilterEnnrealNonempty10
public import Proofs.Measure.MeasureMatrixZmodDefs3
public import Proofs.Measure.MeasureMatrixTendsto15
import Proofs.Measure.MeasurableMeasureIntegrableEq39

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
set_option warn.classDefReducibility false
universe u

theorem aux_sym_223.continuous_exists_lem (T : aux_sym_223) {𝔏 : Type} [aux_sym_7861 𝔏] (hm : aux_sym_127 𝔏 = 1) (aux_sym_2528 : 𝔏 →o T.toAuxStruct26.Sub Unit)
    (pure : ∀ S, T.AuxNs94 (aux_sym_2528 S)) (aux_sym_3865 : ∀ S, T.aux_sym_332 (aux_sym_2528 S) = val S) :
    ∃ fld_2693 : aux_sym_6440 𝔏 → T.toAuxStruct262.X, Continuous fld_2693 ∧ ∀ y : aux_sym_6440 𝔏, (Set.range y.step).Finite →
      IsLUB (Set.range fun β : ℝ => T.aux_sym_9569 (-β) (aux_sym_2528 (y.step β))) (fld_2693 y).pt.1 :=
  aux_sym_223.AuxNs2376.continuous_exists_lem ⟨hm, aux_sym_2528, pure, aux_sym_3865⟩

structure aux_sym_9762 (𝔏 : Type) [aux_sym_7861 𝔏] where
  T : aux_sym_223
  aux_sym_1852 : aux_sym_127 𝔏 = 1
  aux_sym_2528 : 𝔏 →o T.toAuxStruct26.Sub Unit
  pure : ∀ S, T.AuxNs94 (aux_sym_2528 S)
  aux_sym_3865 : ∀ S, T.aux_sym_332 (aux_sym_2528 S) = val S
  B : Set T.toAuxStruct262.X
  aux_sym_571 : AuxNs2133 B
  fld_2693 : aux_sym_6440 𝔏 → T.toAuxStruct262.X
  aux_sym_7501 : ∀ y, fld_2693 y ∈ B
  continuous_fld : Continuous fld_2693
  fld_791 : ∀ y : aux_sym_6440 𝔏, (Set.range y.step).Finite →
    IsLUB (Set.range fun β : ℝ => T.aux_sym_9569 (-β) (aux_sym_2528 (y.step β))) (fld_2693 y).pt.1

namespace aux_sym_9762
variable {𝔏 : Type} [aux_sym_7861 𝔏] (v : aux_sym_9762 𝔏)
def aux_sym_10069 (n : v.T.toAuxStruct262.X) : ℝ := v.T.toAuxStruct262.aux_sym_10069 n.pt.1
def aux_sym_344 (y : aux_sym_6440 𝔏) : v.T.toAuxStruct262.X := v.fld_2693 y.aux_sym_2728
def b (y : aux_sym_6440 𝔏) (n : v.T.toAuxStruct262.X) : ℝ := aux_sym_5047 (fun ξ : ℝ≥0 => v.aux_sym_344 (ξ • y)) n
def auxDef_4783 (T : aux_sym_223) (hm : aux_sym_127 𝔏 = 1) (aux_sym_2528 : 𝔏 →o T.toAuxStruct26.Sub Unit)
    (pure : ∀ S, T.AuxNs94 (aux_sym_2528 S)) (aux_sym_3865 : ∀ S, T.aux_sym_332 (aux_sym_2528 S) = val S) : aux_sym_9762 𝔏 where
  T := T
  aux_sym_1852 := hm
  aux_sym_2528 := aux_sym_2528
  pure := pure
  aux_sym_3865 := aux_sym_3865
  B := Set.univ
  aux_sym_571 := ⟨isClosed_univ, fun _ _ _ _ _ _ => trivial, ⟨AuxNs423.o, trivial⟩⟩
  fld_2693 := (T.continuous_exists_lem hm aux_sym_2528 pure aux_sym_3865).choose
  aux_sym_7501 _ := trivial
  continuous_fld := (T.continuous_exists_lem hm aux_sym_2528 pure aux_sym_3865).choose_spec.1
  fld_791 := (T.continuous_exists_lem hm aux_sym_2528 pure aux_sym_3865).choose_spec.2

open aux_sym_223.AuxNs2376

private def pre : v.T.AuxNs2376 𝔏 := ⟨v.aux_sym_1852, v.aux_sym_2528, v.pure, v.aux_sym_3865⟩

private theorem aux_lem_928 {y : aux_sym_6440 𝔏} (hy : (Set.range y.step).Finite) : v.pre.AuxNs6560 y.step (v.fld_2693 y).pt.1 :=
  v.fld_791 y hy

private theorem eq_of_continuous_lem_11 {Y : Type} [MetricSpace Y] {f g : aux_sym_6440 𝔏 → Y} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ y : aux_sym_6440 𝔏, (Set.range y.step).Finite → f y = g y) (y : aux_sym_6440 𝔏) : f y = g y :=
  congrFun (hf.ext_on aux_sym_6440.aux_lem_17952 hg h) y

theorem aux_eq_lem_9487 : v.aux_sym_2528 ⊤ = v.T.o := aux_sym_223.AuxNs2376.aux_eq_lem_9487 v.pre
theorem aux_eq_lem_7196 : v.aux_sym_2528 ⊥ = ⊥ := aux_sym_223.AuxNs2376.aux_eq_lem_7196 v.pre

theorem aux_lem_30343 : LipschitzWith 1 v.fld_2693 :=
  LipschitzWith.mk_one <| isClosed_property2 (p := fun a a' => dist (v.fld_2693 a) (v.fld_2693 a') ≤ dist a a')
    aux_sym_6440.aux_lem_17952.denseRange_val
    (isClosed_le ((v.continuous_fld.comp continuous_fst).dist (v.continuous_fld.comp continuous_snd)) continuous_dist)
    fun a a' => (v.aux_lem_928 a.2).aux_le_lem_87 (v.aux_lem_928 a'.2) (aux_sym_6440.aux_lem_14077 a.2) (aux_sym_6440.aux_lem_14077 a'.2)

private theorem aux_lem_356 (a b : aux_sym_6440 𝔏) : dist (v.fld_2693 a) (v.fld_2693 b) ≤ dist a b := by
  simpa using v.aux_lem_30343.dist_le_mul a b

private theorem aux_eq_lem_612 : v.fld_2693 0 = AuxNs423.o :=
  aux_eq_lem_16591 ((IsLUB.unique (v.aux_lem_928 aux_sym_6440.aux_lem_573) aux_lem_11418).trans aux_eq_lem_14206.symm)

private theorem dist_eq_lem_32 (y : aux_sym_6440 𝔏) : dist (v.fld_2693 y) AuxNs423.o = aux_sym_2804 y :=
  eq_of_continuous_lem_11 (v.continuous_fld.dist continuous_const)
    (continuous_id.dist continuous_const) (fun _ hy => (v.aux_lem_928 hy).dist_eq_lem_142 (aux_sym_6440.aux_lem_14077 hy)) y

private theorem nnreal_lem_5 (y : aux_sym_6440 𝔏) : AuxNs2942 (fun ξ : ℝ≥0 => v.fld_2693 (ξ • y)) (aux_sym_2804 y) := fun s t => by
  refine le_antisymm ((v.aux_lem_356 _ _).trans_eq (aux_sym_10020.nnreal_lem_31 y s t)) ?_
  have h := abs_dist_sub_le (v.fld_2693 (s • y)) (v.fld_2693 (t • y)) AuxNs423.o
  rwa [v.dist_eq_lem_32, v.dist_eq_lem_32, aux_sym_10020.aux_eq_lem_14871, aux_sym_10020.aux_eq_lem_14871, ← sub_mul, abs_mul,
    abs_of_nonneg (aux_sym_10020.aux_sym_6881 y), mul_comm] at h

private theorem aux_eq_lem_8588 (ξ : ℝ≥0) (y : aux_sym_6440 𝔏) : v.aux_sym_344 (ξ • y) = v.fld_2693 (ξ • y.aux_sym_2728) :=
  congrArg v.fld_2693 (aux_sym_6440.eq_of_nnreal_lem_268 ξ y)

private theorem nnreal_lem_67 (y : aux_sym_6440 𝔏) : AuxNs2942 (fun ξ : ℝ≥0 => v.aux_sym_344 (ξ • y)) (aux_sym_2804 y.aux_sym_2728) := by
  simpa only [v.aux_eq_lem_8588] using v.nnreal_lem_5 y.aux_sym_2728

private theorem nnreal_eq_lem_46 (y : aux_sym_6440 𝔏) : v.aux_sym_344 ((0 : ℝ≥0) • y) = AuxNs423.o := by
  rw [v.aux_eq_lem_8588, aux_sym_10020.zero_smul', v.aux_eq_lem_612]

private theorem nnreal_eq_lem_47 (y : aux_sym_6440 𝔏) (n : v.T.toAuxStruct262.X) :
    v.b y n = aux_sym_5047 (fun ξ : ℝ≥0 => v.fld_2693 (ξ • y.aux_sym_2728)) n :=
  congrArg (aux_sym_5047 · n) (funext fun ξ => v.aux_eq_lem_8588 ξ y)

theorem aux_eq_lem_679 (y : aux_sym_6440 𝔏) : v.aux_sym_10069 (v.fld_2693 y) = y.aux_sym_181 :=
  eq_of_continuous_lem_11 (f := fun y => v.aux_sym_10069 (v.fld_2693 y)) (AuxNs423.continuous_lem_89.comp v.continuous_fld) aux_sym_6440.continuous_lem_94
    (fun y hy => by rw [aux_sym_10069, (v.aux_lem_928 hy).aux_sym_10069 (aux_sym_6440.aux_lem_14077 hy), (aux_sym_6440.aux_lem_14077 hy).aux_sym_5814]) y

theorem aux_eq_lem_8442 (y : aux_sym_6440 𝔏) (c : ℝ) : (v.fld_2693 (y.aux_sym_366 c)).pt.1 = v.T.aux_sym_9569 (-c) (v.fld_2693 y).pt.1 := by
  have e : v.fld_2693 (y.aux_sym_366 c) = (v.fld_2693 y).shift c := by
    refine eq_of_continuous_lem_11 (f := fun y => v.fld_2693 (y.aux_sym_366 c)) (g := fun y => (v.fld_2693 y).shift c)
      (v.continuous_fld.comp (aux_sym_6440.aux_lem_28296 c).continuous)
      ((Isometry.of_dist_eq fun F G => AuxNs423.dist_eq_lem_11 c F G).continuous.comp v.continuous_fld) (fun y hy => ?_) y
    refine aux_eq_lem_16591 (IsLUB.unique (v.aux_lem_928 (aux_sym_6440.aux_lem_3373 hy c)) ?_)
    rw [AuxNs423.aux_eq_lem_8339, aux_eq_lem_6536]
    exact (v.aux_lem_928 hy).aux_sym_9569 (aux_sym_6440.aux_lem_14077 hy) c
  rw [e, AuxNs423.aux_eq_lem_8339, aux_eq_lem_6536]

theorem aux_eq_lem_4658 (y : aux_sym_6440 𝔏) : (v.aux_sym_344 y).pt.1 = v.T.aux_sym_9569 y.aux_sym_181 (v.fld_2693 y).pt.1 := by
  show (v.fld_2693 (y.aux_sym_366 (-y.aux_sym_181))).pt.1 = _
  rw [aux_eq_lem_8442, neg_neg]

theorem aux_lem_1131 : v.aux_sym_344 0 = AuxNs423.o := (congrArg v.fld_2693 aux_sym_6440.aux_eq_zero_lem_1335).trans v.aux_eq_lem_612

theorem aux_sym_9694 (y : aux_sym_6440 𝔏) : v.aux_sym_344 y ∈ v.B := v.aux_sym_7501 _

theorem aux_eq_zero_lem_1065 : v.aux_sym_10069 AuxNs423.o = 0 := by rw [← v.aux_eq_lem_612, aux_eq_lem_679, aux_sym_6440.aux_sym_8397]

theorem integral_eq_lem_105 (y : aux_sym_6440 𝔏) (hy : (Set.range y.step).Finite) (n) (h0 : v.aux_sym_10069 n = 0) :
    v.b y n = ∫ β, v.T.aux_sym_6907 (v.aux_sym_2528 (y.step β)) n.pt.1 := by
  have hc : (Set.range y.aux_sym_2728.step).Finite := aux_sym_6440.aux_lem_3373 hy _
  have h_step_51736 : v.T.toAuxStruct262.aux_sym_10069 n.pt.1 = 0 := h0
  rw [v.nnreal_eq_lem_47, integral_eq_lem_84 (P := v.pre) hc (fun ξ => v.aux_lem_928 (aux_sym_6440.of_nnreal_lem_266 hc ξ))
    (v.nnreal_lem_5 y.aux_sym_2728) (by rw [aux_sym_10020.zero_smul', v.aux_eq_lem_612]) n]
  simp only [auxDef_13493, aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_sym_3903, h_step_51736, ite_self, sub_zero]
  exact integral_sub_right_eq_self (fun β => v.T.aux_sym_6907 (v.aux_sym_2528 (y.step β)) n.pt.1) (-y.aux_sym_181)

theorem dist_nnreal_eq_zero_lem (y y' : aux_sym_6440 𝔏) : dist (v.aux_sym_344 y) (v.aux_sym_344 y') ≤ dist y.aux_sym_2728 y'.aux_sym_2728 ∧ v.aux_sym_10069 (v.aux_sym_344 y) = 0 ∧
    AuxNs2942 (fun ξ : ℝ≥0 => v.aux_sym_344 (ξ • y)) (aux_sym_2804 y.aux_sym_2728) ∧ v.aux_sym_344 ((0 : ℝ≥0) • y) = AuxNs423.o ∧
    ∀ n n', v.aux_sym_10069 n = 0 → v.aux_sym_10069 n' = 0 →
      |(v.b y n - v.b y' n) - (v.b y n' - v.b y' n')| ≤ dist y.aux_sym_2728 y'.aux_sym_2728 * dist n n' := by
  refine ⟨v.aux_lem_356 _ _, (v.aux_eq_lem_679 _).trans (aux_sym_6440.aux_eq_zero_lem_991 v.aux_sym_1852 _), v.nnreal_lem_67 y, v.nnreal_eq_lem_46 y,
    fun n n' _ _ => (v.nnreal_lem_67 y).dist_le_lem_296 (v.nnreal_lem_67 y') (fun t => ?_) n n'⟩
  rw [v.aux_eq_lem_8588, v.aux_eq_lem_8588, mul_comm, ← aux_sym_10020.aux_sym_9889]
  exact v.aux_lem_356 _ _

theorem aux_eq_zero_lem_492 (y : aux_sym_6440 𝔏) : v.b y AuxNs423.o = 0 := by
  rw [b, ← v.nnreal_eq_lem_46 y]
  exact aux_eq_zero_lem_1681 _

theorem aux_sym_1544 (ξ : ℝ≥0) (c : ℝ) (y : aux_sym_6440 𝔏) (n) : v.b ((ξ • y).aux_sym_366 c) n = ξ * v.b y n := by
  rw [v.nnreal_eq_lem_47, v.nnreal_eq_lem_47, aux_sym_6440.aux_eq_lem_14391 v.aux_sym_1852, aux_sym_6440.eq_of_nnreal_lem_268,
    ← AuxNs2942.eq_of_nnreal_lem_307 (v.nnreal_lem_5 y.aux_sym_2728) ξ n]
  simp only [mul_smul]

theorem aux_sym_1938 (y : aux_sym_6440 𝔏) : auxDef_7301 (v.b y) := by
  unfold b
  exact aux_lem_19220 (v.nnreal_lem_67 y)

theorem dist_le_lem_175 (y : aux_sym_6440 𝔏) (n) : |v.b y n| ≤ aux_sym_2804 y.aux_sym_2728 * dist n AuxNs423.o := by
  simpa only [← b.eq_1, aux_eq_zero_lem_492, sub_zero] using (v.nnreal_lem_67 y).dist_le_lem_211 n AuxNs423.o

theorem dist_eq_lem_21 (y : aux_sym_6440 𝔏) : dist (v.aux_sym_344 y) AuxNs423.o = aux_sym_2804 y.aux_sym_2728 := v.dist_eq_lem_32 y.aux_sym_2728

theorem aux_lem_15692 : AuxNs2133 {n ∈ v.B | v.aux_sym_10069 n = 0} :=
  v.aux_sym_571.aux_lem_4 (AuxNs423.aux_lem_15692 ⟨AuxNs423.o, v.aux_eq_zero_lem_1065⟩)
    ⟨AuxNs423.o, v.aux_lem_1131 ▸ v.aux_sym_9694 0, v.aux_eq_zero_lem_1065⟩

private theorem aux_le_lem_3772 (u w : aux_sym_6440 𝔏) : aux_sym_6129 u w ≤ aux_sym_5047 (fun ξ : ℝ≥0 => v.fld_2693 (ξ • u)) (v.fld_2693 w) := by
  have aux_sym_7026 := v.nnreal_lem_5 u
  have lim := (tendsto_nhds_lem_255 (aux_sym_2804 w ^ 2)).const_sub (aux_sym_6129 u w)
  rw [sub_zero] at lim
  refine le_of_tendsto_of_tendsto lim (aux_sym_7026.tendsto_nhds_lem_40 _) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ht' : (0 : ℝ) < t := ht
  have sq := pow_le_pow_left₀ dist_nonneg (v.aux_lem_356 w (t • u)) 2
  rw [aux_sym_10020.dist_lem w, aux_sym_10020.aux_eq_lem_14871, aux_sym_10020.eq_of_nnreal_lem_359, aux_sym_10020.aux_sym_876 w u] at sq
  rw [distNnrealDef_3, AuxNs2942.dist_eq_lem_109 aux_sym_7026, le_div_iff₀ (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
  nlinarith

theorem dist_eq_zero_lem_4 (y z : aux_sym_6440 𝔏) : aux_sym_6129 y.aux_sym_2728 z.aux_sym_2728 ≤ v.b y (v.aux_sym_344 z) ∧ ∀ n, v.aux_sym_10069 n = 0 →
    dist n (v.aux_sym_344 y) ^ 2 ≤ dist n AuxNs423.o ^ 2 + aux_sym_2804 y.aux_sym_2728 ^ 2 - 2 * v.b y n :=
  ⟨v.nnreal_eq_lem_47 y _ ▸ v.aux_le_lem_3772 _ _, fun n _ => by
    simpa only [one_smul, v.nnreal_eq_lem_46, ← b.eq_1] using (v.nnreal_lem_67 y).dist_le_lem_152 n⟩

theorem aux_sym_7223 (g : v.T.toAuxStruct262.X → v.T.toAuxStruct262.X) (hg : Isometry g) (γ : aux_sym_6440 𝔏 → aux_sym_6440 𝔏)
    (hγ : Continuous γ) (hs : ∀ (ξ : ℝ≥0) y, γ (ξ • y) = ξ • γ y) (hc : ∀ y, γ y.aux_sym_2728 = (γ y).aux_sym_2728)
    (h : ∀ y, (Set.range y.step).Finite → v.fld_2693 (γ y) = g (v.fld_2693 y)) (y : aux_sym_6440 𝔏) (n) :
    v.aux_sym_344 (γ y) = g (v.aux_sym_344 y) ∧ v.b (γ y) (g n) = v.b y n := by
  have hu : ∀ w, v.aux_sym_344 (γ w) = g (v.aux_sym_344 w) := fun w => (congrArg v.fld_2693 (hc w)).symm.trans
    (eq_of_continuous_lem_11 (v.continuous_fld.comp hγ) (hg.continuous.comp v.continuous_fld) h _)
  refine ⟨hu y, ?_⟩
  simp only [b, ← hs, hu]
  exact eq_of_nnreal_lem_15 hg _ n
end aux_sym_9762

end aux_sym_4249
