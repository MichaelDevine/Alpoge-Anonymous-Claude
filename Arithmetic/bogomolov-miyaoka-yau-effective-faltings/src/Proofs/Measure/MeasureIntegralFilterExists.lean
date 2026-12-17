module

public import Proofs.Measure.MeasureMatrixFilterDefs3
public import Proofs.Measure.MeasureFilterEnnrealNonempty4
public import Proofs.Measure.MeasureMatrixZmodDefs
public import Proofs.Measure.MeasureMatrixTendsto7
import Proofs.Measure.MeasurableMeasureIntegrableEq8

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

theorem aux_eq_lem_9487 : v.aux_sym_2528 ⊤ = v.T.o := v.pre.aux_eq_lem_9487
theorem aux_eq_lem_7196 : v.aux_sym_2528 ⊥ = ⊥ := v.pre.aux_eq_lem_7196
theorem aux_lem_30343 : LipschitzWith 1 v.fld_2693 := by
  refine LipschitzWith.mk_one fun y y' => ?_
  have closed : IsClosed {p : aux_sym_6440 𝔏 × aux_sym_6440 𝔏 | dist (v.fld_2693 p.1) (v.fld_2693 p.2) ≤ dist p.1 p.2} :=
    isClosed_le ((v.continuous_fld.comp continuous_fst).dist (v.continuous_fld.comp continuous_snd)) continuous_dist
  refine closure_minimal (fun p hp => ?_) closed (aux_sym_6440.aux_lem_17952.prod aux_sym_6440.aux_lem_17952 (y, y'))
  exact (v.aux_lem_928 hp.1).aux_le_lem_87 (v.aux_lem_928 hp.2) (aux_sym_6440.aux_lem_14077 hp.1) (aux_sym_6440.aux_lem_14077 hp.2)
theorem aux_eq_lem_679 (y : aux_sym_6440 𝔏) : v.aux_sym_10069 (v.fld_2693 y) = y.aux_sym_181 :=
  eq_of_continuous_lem_11 (AuxNs423.continuous_lem_89.comp v.continuous_fld) aux_sym_6440.continuous_lem_94 (fun _ hz =>
    ((v.aux_lem_928 hz).aux_sym_10069 (aux_sym_6440.aux_lem_14077 hz)).trans (aux_sym_6440.aux_lem_14077 hz).aux_sym_5814.symm) y
theorem aux_eq_lem_8442 (y : aux_sym_6440 𝔏) (c : ℝ) : (v.fld_2693 (y.aux_sym_366 c)).pt.1 = v.T.aux_sym_9569 (-c) (v.fld_2693 y).pt.1 := by
  have iso : Isometry (AuxNs423.shift c : v.T.toAuxStruct262.X → _) := Isometry.of_dist_eq (AuxNs423.dist_eq_lem_11 c)
  have e : v.fld_2693 (y.aux_sym_366 c) = (v.fld_2693 y).shift c := by
    refine eq_of_continuous_lem_11 (v.continuous_fld.comp (aux_sym_6440.aux_lem_28296 c).continuous) (iso.continuous.comp v.continuous_fld)
      (fun z hz => aux_eq_lem_16591 ?_) y
    exact ((v.aux_lem_928 (aux_sym_6440.aux_lem_3373 hz c)).unique ((v.aux_lem_928 hz).aux_sym_9569 (aux_sym_6440.aux_lem_14077 hz) c)).trans
      (aux_eq_lem_6536 c _).symm
  rw [e, AuxNs423.aux_eq_lem_8339, aux_eq_lem_6536]
theorem aux_eq_lem_4658 (y : aux_sym_6440 𝔏) : (v.aux_sym_344 y).pt.1 = v.T.aux_sym_9569 y.aux_sym_181 (v.fld_2693 y).pt.1 := by
  rw [aux_sym_344, aux_sym_6440.aux_sym_2728, aux_eq_lem_8442, neg_neg]
private theorem aux_eq_lem_612 : v.fld_2693 0 = AuxNs423.o :=
  aux_eq_lem_16591 (((v.aux_lem_928 aux_sym_6440.aux_lem_573).unique aux_lem_11418).trans aux_eq_lem_14206.symm)
theorem aux_lem_1131 : v.aux_sym_344 0 = AuxNs423.o := by rw [aux_sym_344, aux_sym_6440.aux_eq_zero_lem_1335, aux_eq_lem_612]
theorem aux_sym_9694 (y : aux_sym_6440 𝔏) : v.aux_sym_344 y ∈ v.B := v.aux_sym_7501 _
theorem aux_eq_zero_lem_1065 : v.aux_sym_10069 AuxNs423.o = 0 := v.T.toAuxStruct262.aux_eq_zero_lem_1065 Unit

private theorem dist_eq_lem_32 (y : aux_sym_6440 𝔏) : dist (v.fld_2693 y) AuxNs423.o = aux_sym_2804 y :=
  eq_of_continuous_lem_11 (v.continuous_fld.dist continuous_const) (continuous_id.dist continuous_const)
    (fun _ hz => (v.aux_lem_928 hz).dist_eq_lem_142 (aux_sym_6440.aux_lem_14077 hz)) y
private theorem nnreal_lem_5 (y : aux_sym_6440 𝔏) : AuxNs2942 (fun ξ : ℝ≥0 => v.fld_2693 (ξ • y)) (aux_sym_2804 y) := fun s t => by
  refine le_antisymm ((v.aux_lem_30343.dist_le_mul _ _).trans_eq ?_) ?_
  · rw [NNReal.coe_one, one_mul, nnreal_lem_31 y s t]
  · have := abs_dist_sub_le (v.fld_2693 (s • y)) (v.fld_2693 (t • y)) AuxNs423.o
    rwa [dist_eq_lem_32, dist_eq_lem_32, aux_eq_lem_14871, aux_eq_lem_14871, ← sub_mul, abs_mul, abs_of_nonneg (aux_sym_6881 y),
      mul_comm] at this
private theorem aux_eq_lem_8588 (ξ : ℝ≥0) (y : aux_sym_6440 𝔏) : v.aux_sym_344 (ξ • y) = v.fld_2693 (ξ • y.aux_sym_2728) := by rw [aux_sym_344, aux_sym_6440.eq_of_nnreal_lem_268]
private theorem nnreal_lem_67 (y : aux_sym_6440 𝔏) : AuxNs2942 (fun ξ : ℝ≥0 => v.aux_sym_344 (ξ • y)) (aux_sym_2804 y.aux_sym_2728) := by
  simp only [aux_eq_lem_8588]
  exact v.nnreal_lem_5 y.aux_sym_2728
private theorem nnreal_eq_lem_46 (y : aux_sym_6440 𝔏) : v.aux_sym_344 ((0 : ℝ≥0) • y) = AuxNs423.o := by rw [aux_sym_10020.nnreal_eq_zero_lem_2, aux_lem_1131]

theorem integral_eq_lem_105 (y : aux_sym_6440 𝔏) (hy : (Set.range y.step).Finite) (n) (h0 : v.aux_sym_10069 n = 0) :
    v.b y n = ∫ β, v.T.aux_sym_6907 (v.aux_sym_2528 (y.step β)) n.pt.1 := by
  have hy' : (Set.range y.aux_sym_2728.step).Finite := aux_sym_6440.aux_lem_3373 hy _
  rw [b, integral_eq_lem_84 (P := v.pre) hy' (fun ξ => ?_) (v.nnreal_lem_67 y) (v.nnreal_eq_lem_46 y),
    ← integral_sub_right_eq_self (fun β => v.T.aux_sym_6907 (v.aux_sym_2528 (y.step β)) n.pt.1) (-y.aux_sym_181)]
  · refine integral_congr_ae (.of_forall fun β => ?_)
    rw [auxDef_13493, show v.T.toAuxStruct262.aux_sym_10069 n.pt.1 = 0 from h0, ite_self, sub_zero]
    rfl
  · rw [aux_eq_lem_8588]
    exact v.aux_lem_928 (aux_sym_6440.of_nnreal_lem_266 hy' ξ)
theorem dist_nnreal_eq_zero_lem (y y' : aux_sym_6440 𝔏) : dist (v.aux_sym_344 y) (v.aux_sym_344 y') ≤ dist y.aux_sym_2728 y'.aux_sym_2728 ∧ v.aux_sym_10069 (v.aux_sym_344 y) = 0 ∧
    AuxNs2942 (fun ξ : ℝ≥0 => v.aux_sym_344 (ξ • y)) (aux_sym_2804 y.aux_sym_2728) ∧ v.aux_sym_344 ((0 : ℝ≥0) • y) = AuxNs423.o ∧
    ∀ n n', v.aux_sym_10069 n = 0 → v.aux_sym_10069 n' = 0 →
      |(v.b y n - v.b y' n) - (v.b y n' - v.b y' n')| ≤ dist y.aux_sym_2728 y'.aux_sym_2728 * dist n n' := by
  refine ⟨by simpa [aux_sym_344] using v.aux_lem_30343.dist_le_mul y.aux_sym_2728 y'.aux_sym_2728, by rw [aux_sym_344, aux_eq_lem_679, aux_sym_6440.aux_eq_zero_lem_991 v.aux_sym_1852],
    v.nnreal_lem_67 y, v.nnreal_eq_lem_46 y, fun n n' _ _ => ?_⟩
  refine (v.nnreal_lem_67 y).dist_le_lem_296 (v.nnreal_lem_67 y') (fun t => ?_) n n'
  refine (v.aux_lem_30343.dist_le_mul _ _).trans_eq ?_
  rw [aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_10020.dist_eq_of_nnreal_lem, NNReal.coe_one, one_mul, mul_comm]
theorem aux_eq_zero_lem_492 (y : aux_sym_6440 𝔏) : v.b y AuxNs423.o = 0 := by
  rw [← v.nnreal_eq_lem_46 y]
  exact aux_eq_zero_lem_1681 fun ξ : ℝ≥0 => v.aux_sym_344 (ξ • y)
theorem aux_sym_1544 (ξ : ℝ≥0) (c : ℝ) (y : aux_sym_6440 𝔏) (n) : v.b ((ξ • y).aux_sym_366 c) n = ξ * v.b y n := by
  have e : (fun t : ℝ≥0 => v.aux_sym_344 (t • (ξ • y).aux_sym_366 c)) = fun t : ℝ≥0 => v.aux_sym_344 ((t * ξ) • y) := funext fun t => by
    rw [v.aux_eq_lem_8588 t, v.aux_eq_lem_8588 (t * ξ), aux_sym_6440.aux_eq_lem_14391 v.aux_sym_1852, aux_sym_6440.eq_of_nnreal_lem_268 ξ, mul_smul t ξ]
  rw [b, e]
  exact (v.nnreal_lem_67 y).eq_of_nnreal_lem_307 ξ n
theorem aux_sym_1938 (y : aux_sym_6440 𝔏) : auxDef_7301 (v.b y) := fun n n' t ht => by
  simp only [b]
  exact aux_lem_19220 (v.nnreal_lem_67 y) n n' t ht
theorem dist_le_lem_175 (y : aux_sym_6440 𝔏) (n) : |v.b y n| ≤ aux_sym_2804 y.aux_sym_2728 * dist n AuxNs423.o := by
  have := (v.nnreal_lem_67 y).dist_le_lem_211 n AuxNs423.o
  rwa [show aux_sym_5047 (fun ξ : ℝ≥0 => v.aux_sym_344 (ξ • y)) AuxNs423.o = 0 from v.aux_eq_zero_lem_492 y, sub_zero] at this
theorem dist_eq_lem_21 (y : aux_sym_6440 𝔏) : dist (v.aux_sym_344 y) AuxNs423.o = aux_sym_2804 y.aux_sym_2728 := v.dist_eq_lem_32 y.aux_sym_2728
theorem aux_lem_15692 : AuxNs2133 {n ∈ v.B | v.aux_sym_10069 n = 0} :=
  v.aux_sym_571.aux_lem_4 (AuxNs423.aux_lem_15692 ⟨AuxNs423.o, v.aux_eq_zero_lem_1065⟩) ⟨v.aux_sym_344 0, v.aux_sym_9694 0, v.aux_lem_1131 ▸ v.aux_eq_zero_lem_1065⟩
theorem dist_eq_zero_lem_4 (y z : aux_sym_6440 𝔏) : aux_sym_6129 y.aux_sym_2728 z.aux_sym_2728 ≤ v.b y (v.aux_sym_344 z) ∧ ∀ n, v.aux_sym_10069 n = 0 →
    dist n (v.aux_sym_344 y) ^ 2 ≤ dist n AuxNs423.o ^ 2 + aux_sym_2804 y.aux_sym_2728 ^ 2 - 2 * v.b y n := by
  constructor
  · rw [← aux_eq_lem_14291]
    refine le_of_tendsto_of_tendsto' ((nnreal_lem_31 y.aux_sym_2728).tendsto_nhds_lem_40 z.aux_sym_2728) ((v.nnreal_lem_67 y).tendsto_nhds_lem_40 (v.aux_sym_344 z))
      fun t => ?_
    have short : dist (v.aux_sym_344 z) (v.aux_sym_344 (t • y)) ≤ dist z.aux_sym_2728 (t • y.aux_sym_2728) := aux_sym_6440.eq_of_nnreal_lem_268 t y ▸ (v.dist_nnreal_eq_zero_lem z (t • y)).1
    rw [distNnrealDef_3, distNnrealDef_3, (nnreal_lem_31 y.aux_sym_2728).dist_eq_lem_109, (v.nnreal_lem_67 y).dist_eq_lem_109]
    gcongr
  · intro n _
    have := (v.nnreal_lem_67 y).dist_le_lem_152 n
    rwa [one_smul, nnreal_eq_lem_46] at this
theorem aux_sym_7223 (g : v.T.toAuxStruct262.X → v.T.toAuxStruct262.X) (hg : Isometry g) (γ : aux_sym_6440 𝔏 → aux_sym_6440 𝔏)
    (hγ : Continuous γ) (hs : ∀ (ξ : ℝ≥0) y, γ (ξ • y) = ξ • γ y) (hc : ∀ y, γ y.aux_sym_2728 = (γ y).aux_sym_2728)
    (h : ∀ y, (Set.range y.step).Finite → v.fld_2693 (γ y) = g (v.fld_2693 y)) (y : aux_sym_6440 𝔏) (n) :
    v.aux_sym_344 (γ y) = g (v.aux_sym_344 y) ∧ v.b (γ y) (g n) = v.b y n := by
  have aux_sym_4219 : ∀ z, v.aux_sym_344 (γ z) = g (v.aux_sym_344 z) := fun z => by
    rw [aux_sym_344, ← hc]
    exact eq_of_continuous_lem_11 (v.continuous_fld.comp hγ) (hg.continuous.comp v.continuous_fld) h z.aux_sym_2728
  refine ⟨aux_sym_4219 y, ?_⟩
  simp only [b, ← hs, aux_sym_4219]
  exact eq_of_nnreal_lem_15 hg _ n
end aux_sym_9762

end aux_sym_4249
