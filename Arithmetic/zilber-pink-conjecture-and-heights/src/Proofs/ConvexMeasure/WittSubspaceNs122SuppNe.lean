module

public import Proofs.MatrixLinear.WittSubspaceNs122MatrixLinear1870

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122
export _root_.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122 (mvpoly_poly_eq_lem_14)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370

open CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ}

namespace MatrixLinearNs2036
open _root_.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2036

private def IsSuppNePred (D : ConvexMeasureNs90 W) (η l : ℝ) (G : ConvexMeasureNs1340 W j) (g : MatrixLinearNs806 p j) (i : ℕ) (t : Finset ℕ) :
    W.M.F :=
  (core_arithmetic_prop_lem_1546 t (fun a => IsConvexMeasureExistsPred2 G (a ≠ i) (artinGaloisDef_1418 (matrix_linear_exists_lem g a))) ⊞₂ core_arithmetic_prop_lem_1546 t fun a => LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 (matrix_linear_exists_lem 1 a))) ⊞₂
    convexMeasureDef_424 W (injDef_114 (p ^ (j + 1)) convexMeasureDef_470 t)

variable [W.IsDense] {D : ConvexMeasureNs90 W} {η l : ℝ} (h : ConvexMeasureNs1122 p η l) {G : ConvexMeasureNs1340 W j}
  (hG : CoreArithmeticNs3170 D η l j G) {g : MatrixLinearNs806 p j} {i : ℕ} {t : Finset ℕ}

include h hG

private theorem convex_measure_ne_of_supp_lem_2 (hi : i ∈ t) (hsupp : ∀ m, (matrix_linear_exists_lem g m).support ⊆ {m, i}) :
    ConvexMeasureConeNs2 (IsPrimeLePred116 (injDef_114 (p ^ (j + 1)) convexMeasureDef_470 t)) (core_arithmetic_prop_lem_1546 t fun m => IsConvexMeasureExistsPred2 G (m ≠ i) (artinGaloisDef_1418 (matrix_linear_exists_lem g m))) ∧
      ConvexMeasureConeNs2 (IsPrimeLePred116 (injDef_114 (p ^ (j + 1)) convexMeasureDef_470 t)) (core_arithmetic_prop_lem_1546 t fun m => LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 (matrix_linear_exists_lem (1 : MatrixLinearNs806 p j) m))) :=
  ⟨(matrix_linear_eq_of_supp_lem_8 h hG g t (fun m => m ≠ i) fun m hm =>
      (hsupp m).trans (Finset.insert_subset hm (Finset.singleton_subset_iff.2 hi))).2,
    (matrix_linear_eq_of_supp_lem_16 h hG (1 : MatrixLinearNs806 p j) t (t := t) fun m hm =>
      Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 hm)).2⟩

private theorem convex_measure_eq_of_supp_lem (hi : i ∈ t) (hsupp : ∀ m, (matrix_linear_exists_lem g m).support ⊆ {m, i}) {a : ℕ}
    (ha : a ∉ t) (hfr : matrix_linear_exists_lem g a = convexMeasureDef_40 a) : IsSuppNePred D η l G g i (insert a t) = IsSuppNePred D η l G g i t := by
  have hai : a ≠ i := fun e => ha (e ▸ hi)
  obtain ⟨h_step_hyp_420, h_step_hyp_13070⟩ := convex_measure_ne_of_supp_lem_2 h hG hi hsupp
  have h_step_hyp_40784 : MatrixLinearNs1134 (artinGaloisDef_1418 (convexMeasureDef_40 a : IsSubmoduleIffPred42 p j)) := by simpa [matrix_linear_exists_lem] using matrix_linear_eq_lem_2208 (1 : MatrixLinearNs806 p j) a
  have h_step_hyp_45158 : IsMvpolyPolyIdealEqZeroPred12 W (artinGaloisDef_1418 (convexMeasureDef_40 a : IsSubmoduleIffPred42 p j)) = IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 {val_iff_lem_8 (p ^ (j + 1)) (convexMeasureDef_470 a)}) := by
    have e := matrix_linear_eq_lem_4274 (W := W) convexMeasureDef_470 (1 : MatrixLinearNs806 p j) a
    rwa [show convexMeasureDef_594 convexMeasureDef_470 (1 : MatrixLinearNs806 p j) a = WittSubspaceNs122.core_arithmetic_le_lem_6 {val_iff_lem_8 (p ^ (j + 1)) (convexMeasureDef_470 a)} by
      unfold convexMeasureDef_594 WittSubspaceNs122.core_arithmetic_le_lem_6; rw [map_one], matrix_linear_eq_lem_13914, eq_comm] at e
  have hdis : Disjoint (injDef_114 (p ^ (j + 1)) convexMeasureDef_470 t) {val_iff_lem_8 (p ^ (j + 1)) (convexMeasureDef_470 a)} := by
    rw [Finset.disjoint_singleton_right, injDef_114, Finset.mem_image]
    rintro ⟨m, hm, e⟩
    exact ha ((convexMeasureDef_470.injective (by simpa [val_iff_lem_8] using congrArg Prod.snd e) : m = a) ▸ hm)
  have hsub : injDef_114 (p ^ (j + 1)) convexMeasureDef_470 t ⊆ injDef_114 (p ^ (j + 1)) convexMeasureDef_470 (insert a t) :=
    Finset.image_subset_image (Finset.subset_insert a t)
  have hf := hG.convex_measure_eq_lem_4822 h
  unfold IsSuppNePred
  rw [(matrix_linear_eq_lem_14068 h hG g (insert a t) (fun m => m ≠ i)).matrix_linear_prop_lem_14 ha, matrix_linear_eq_lem_11336 G hai, hfr,
    (convex_measure_eq_lem_4064 (lin_indep_zmod_eq_lem_8 (1 : MatrixLinearNs806 p j) (insert a t))
      fun m _ => zmod_eq_lem_932 h hG (matrix_linear_eq_lem_2208 1 m)).matrix_linear_prop_lem_14 ha, show matrix_linear_exists_lem (1 : MatrixLinearNs806 p j) a = convexMeasureDef_40 a from rfl,
    convex_measure_eq_of_disjoint_lem_68 hdis,
    show injDef_114 (p ^ (j + 1)) convexMeasureDef_470 t ∪ {val_iff_lem_8 (p ^ (j + 1)) (convexMeasureDef_470 a)} = injDef_114 (p ^ (j + 1)) convexMeasureDef_470 (insert a t) by
      rw [injDef_114, injDef_114, Finset.image_insert, Finset.union_comm, ← Finset.insert_eq],
    matrix_linear_eq_lem_3702 ((closed_disjoint_abs_exists_lem _).1.box _ ((h_step_hyp_420.convex_measure_prop_lem_1182 (convex_measure_eq_lem_6710 _)).mono hsub) _
      ((h_step_hyp_13070.convex_measure_prop_lem_1182 (convex_measure_eq_lem_6710 _)).mono hsub)) (by
      rw [← h_step_hyp_45158]
      exact (convex_measure_eq_lem_1964.eqv.polynomial_rings_exists_lem h_step_hyp_40784).convex_measure_prop_lem_1182 (matrix_linear_prop_of_supp_zmod_lem convexMeasureDef_470 (Finsupp.support_single_subset.trans
        (Finset.singleton_subset_iff.2 (Finset.mem_insert_self a t)))))]
  congr 1
  rw [(convex_measure_eq_lem_7626 (matrix_linear_eq_lem_13872 ha) (hf.coreArithmeticDef_824 _ h_step_hyp_40784) (zmod_eq_lem_932 h hG h_step_hyp_40784).1
      (by rw [hG.convex_measure_eq_lem_3322 h h_step_hyp_40784]; exact convex_measure_eq_lem_1964.coreArithmeticDef_824 _ h_step_hyp_40784)
      (hf.eqv.polynomial_rings_exists_lem h_step_hyp_40784) (zmod_eq_lem_932 h hG h_step_hyp_40784).2 h_step_hyp_420 h_step_hyp_13070).2.2, hG.convex_measure_eq_lem_3322 h h_step_hyp_40784, h_step_hyp_45158, convex_measure_eq_lem_5090]

private theorem convex_measure_eq_of_disjoint_supp_lem (hi : i ∈ t) (hsupp : ∀ m, (matrix_linear_exists_lem g m).support ⊆ {m, i})
    (hoff : ∀ m ∉ t, matrix_linear_exists_lem g m = convexMeasureDef_40 m) (u : Finset ℕ) (hu : Disjoint u t) :
    IsSuppNePred D η l G g i (t ∪ u) = IsSuppNePred D η l G g i t := by
  induction u using Finset.induction_on with
  | empty => rw [Finset.union_empty]
  | insert a u ha ih =>
    have hat : a ∉ t := Finset.disjoint_left.1 hu (Finset.mem_insert_self a u)
    rw [Finset.union_insert, convex_measure_eq_of_supp_lem h hG (Finset.mem_union_left u hi) hsupp
      (fun hm => (Finset.mem_union.1 hm).elim hat ha) (hoff a hat),
      ih (Finset.disjoint_of_subset_left (Finset.subset_insert a u) hu)]

private theorem convex_measure_eq_of_supp_lem_4 {φ : PolynomialRingsNs232 p} (hi : i ∈ t) (hsupp : ∀ m, (matrix_linear_exists_lem g m).support ⊆ {m, i})
    (hoff : ∀ m ∉ t, matrix_linear_exists_lem g m = convexMeasureDef_40 m)
    (matrix_det_le_of_cont_lem : ∀ d, t ⊆ Finset.range d →
      CombinatoricsGraphNs42 g ((Finset.range d).erase i) d (LinearMap.ker φ ⊓ MatrixLinearNs2008 p d))
    {d : ℕ} (ht : t ⊆ Finset.range d) : matrixLinearDef_254 D η l G 1 φ d = IsSuppNePred D η l G g i t := by
  have hz : zmodZmodDef_114 G (LinearMap.ker φ ⊓ MatrixLinearNs2008 p d) d =
      core_arithmetic_prop_lem_1546 (Finset.range d) fun a => IsConvexMeasureExistsPred2 G (a ≠ i) (artinGaloisDef_1418 (matrix_linear_exists_lem g a)) := by
    rw [matrix_linear_exists_lem_874 h hG (matrix_det_le_of_cont_lem d ht), matrix_linear_mem_lem_286]
    refine convex_measure_eq_lem_5068 fun m hm => ?_
    by_cases e : m = i
    · rw [matrix_linear_eq_lem_232 G (by simp [e]), matrix_linear_eq_lem_232 G (by simp [e])]
    · rw [matrix_linear_eq_lem_11336 G (Finset.mem_erase.2 ⟨e, hm⟩), matrix_linear_eq_lem_11336 G e]
  have hy : matrixLinearDef_254 D η l G 1 φ d = IsSuppNePred D η l G g i (Finset.range d) := by
    show zmodZmodDef_114 G _ d ⊞₂ (_ ⊞₂ _) = _
    rw [matrix_linear_eq_lem_3702 (matrix_linear_prop_of_submodule_zmod_lem h hG inf_le_right)
      ((convex_measure_ne_of_supp_lem_2 h hG (ht hi) hsupp).2.convex_measure_prop_lem_1182 (convex_measure_eq_lem_6710 _)), hz]
    rfl
  rw [hy, ← Finset.union_sdiff_of_subset ht, convex_measure_eq_of_disjoint_supp_lem h hG hi hsupp hoff _ Finset.sdiff_disjoint]

end MatrixLinearNs2036

open MatrixLinearNs2036

variable [W.IsDense] {D : ConvexMeasureNs90 W} {η l : ℝ} (h : ConvexMeasureNs1122 p η l) {G : ConvexMeasureNs1340 W j}
  (hG : CoreArithmeticNs3170 D η l j G) {d : ℕ}

include h hG

variable {φ : PolynomialRingsNs232 p} (hφ : MatrixLinearNs2146 p φ)

include hφ

theorem convex_measure_eq_lem_4614 (hd : ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0) :
    IsMatrixLinearExistsPred62 D η l G φ = matrixLinearDef_254 D η l G 1 φ d := by
  obtain ⟨g, i, t, hi, ht, hoff, -, hsupp, matrix_det_le_of_cont_lem⟩ := supp_iff_lem_28 (j := j) hφ
  have key : ∀ e, (∀ i, e ≤ i → φ (Finsupp.single i 1) = 0) →
      matrixLinearDef_254 D η l G 1 φ e = IsSuppNePred D η l G g i t := fun e he => convex_measure_eq_of_supp_lem_4 h hG hi hsupp hoff matrix_det_le_of_cont_lem
    fun m hm => Finset.mem_range.2 (lt_of_not_ge fun hle => (ht m).1 hm (he m hle))
  have hex : ∃ d, ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0 := ⟨d, hd⟩
  rw [IsMatrixLinearExistsPred62, dite_eq_left_of_eq_true (eq_true hex), key _ hex.choose_spec, key d hd]

theorem convex_measure_eq_zero_lem_294 : ConvexMeasureConeNs14 (IsMatrixLinearExistsPred62 D η l G φ) ∧ ∀ s : Finset ℕ, (∀ i ∉ s, φ (Finsupp.single i 1) = 0) →
    ConvexMeasureConeNs26 (s.image fun i => val_iff_lem_8 (p ^ (j + 1)) (convexMeasureDef_470 i)) (IsMatrixLinearExistsPred62 D η l G φ) := by
  obtain ⟨d, hd⟩ := eventually_atTop.1 hφ.2
  obtain ⟨g, i, t, hi, ht, hoff, -, hsupp, matrix_det_le_of_cont_lem⟩ := supp_iff_lem_28 (j := j) hφ
  have htd : t ⊆ Finset.range d :=
    fun m hm => Finset.mem_range.2 (lt_of_not_ge fun hle => (ht m).1 hm (hd m hle))
  rw [convex_measure_eq_lem_4614 h hG hφ hd]
  refine ⟨?_, fun s hs => ?_⟩
  · have core_arithmetic_eq_lem_15176 := supp_ne_zero_lem_6 h hG (matrix_linear_le_lem_66 d : MatrixLinearDigitsNs.ArtinGaloisNs846 (1 : MatrixLinearNs806 p j) d)
    have hK : LinearMap.ker φ ⊓ MatrixLinearNs2008 p d ≤ MatrixLinearNs2008 p d := inf_le_right
    have := (convex_measure_prop_lem_938 core_arithmetic_eq_lem_15176.1 ⟨(matrix_linear_le_lem_966 h hG le_rfl).1, _, matrix_linear_prop_of_submodule_zmod_lem h hG le_rfl⟩
      ⟨core_arithmetic_eq_lem_15176.2.1, _, core_arithmetic_eq_lem_15176.2.2.1⟩ (matrix_linear_le_lem_966 h hG hK).1 (core_arithmetic_eq_lem_15176.2.2.2.1 _ d hK le_rfl) 1).2
    rwa [one_smul] at this
  · obtain ⟨h_step_hyp_420, h_step_hyp_13070⟩ := MatrixLinearNs2036.convex_measure_ne_of_supp_lem_2 h hG hi hsupp
    have hc := (closed_disjoint_abs_exists_lem (X := W.M.F) (injDef_114 (p ^ (j + 1)) convexMeasureDef_470 t)).1
    rw [convex_measure_eq_of_supp_lem_4 h hG hi hsupp hoff matrix_det_le_of_cont_lem htd]
    exact (hc.box _ (hc.box _ (h_step_hyp_420.convex_measure_prop_lem_1182 (convex_measure_eq_lem_6710 _)) _ (h_step_hyp_13070.convex_measure_prop_lem_1182 (convex_measure_eq_lem_6710 _))) _
      (ConvexMeasureNs524.matrix_linear_eq_lem_10510 _)).mono
      (Finset.image_subset_image fun m hm => not_not.1 fun hms => (ht m).1 hm (hs m hms))

theorem convex_measure_eventually_lem_18 : ∀ᶠ d in atTop, tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (IsMatrixLinearExistsPred62 D η l G φ) = 0 := by
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 hφ.2
  filter_upwards [eventually_ge_atTop d₀] with d hd
  rw [convex_measure_eq_lem_4614 h hG hφ fun i hi => hd₀ i (hd.trans hi)]
  have core_arithmetic_eq_lem_15176 := supp_ne_zero_lem_6 h hG (matrix_linear_le_lem_66 d : MatrixLinearDigitsNs.ArtinGaloisNs846 (1 : MatrixLinearNs806 p j) d)
  have h_mem_hyp_1920 : FilteredRingGrading.WittSubspacePointsNs4 (matrixLinearDef_644 G d) (matrixLinearDef_200 D η l (1 : MatrixLinearNs806 p j) d) (convexMeasureDef_100 G d) := by
    rw [← matrix_linear_le_lem_1788 h hG]; exact core_arithmetic_eq_lem_15176.2.2.2.1 ⊥ d bot_le le_rfl
  have hp := core_arithmetic_eq_lem_15176.1.convex_measure_iff_lem_44.1 h_mem_hyp_1920
  unfold CoreArithmeticNs3666.ConvexMeasureNs1122 at hp
  show tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (zmodZmodDef_114 G _ d ⊞₂ matrixLinearDef_200 D η l (1 : MatrixLinearNs806 p j) d) = 0
  rw [core_arithmetic_eq_lem_15176.1.symm.convex_measure_le_lem_3684 (core_arithmetic_eq_lem_15176.2.2.2.1 _ d inf_le_right le_rfl).symm h_mem_hyp_1920.symm, ← hp, matrixLinearDef_644, ← matrix_linear_le_lem_1788 h hG,
    (finrank_submodule_log_eq_lem h hG bot_le inf_le_right).1, (finrank_submodule_log_eq_lem h hG bot_le le_rfl).1, bot_inf_eq, bot_inf_eq]

omit hφ in
theorem convex_measure_eq_lem_7048 (i : ℕ) : IsMatrixLinearExistsPred62 D η l G (Finsupp.lapply i) =
    G.up (j + 1) (artinGaloisDef_1418 (convexMeasureDef_40 i)) ⊞₂ (LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 (convexMeasureDef_40 i)) ⊞₂ (convexMeasureDef_594 convexMeasureDef_470 (1 : MatrixLinearNs806 p j) i).mvpoly_poly_eq_lem_14 W) := by
  have hφ : MatrixLinearNs2146 p (Finsupp.lapply i : PolynomialRingsNs232 p) :=
    ⟨fun e => by simpa using LinearMap.congr_fun e (Finsupp.single i 1),
      eventually_atTop.2 ⟨i + 1, fun n hn => by simp [e, show n ≠ i by omega]⟩⟩
  obtain ⟨g, i', t, hi', ht, hoff, hfr, hsupp, matrix_det_le_of_cont_lem⟩ := supp_iff_lem_28 (j := j) hφ
  obtain rfl : t = {i} := by
    ext m; rw [ht m, Finset.mem_singleton]; simp [Finsupp.single_apply, eq_comm]
  obtain rfl : i = i' := (Finset.mem_singleton.1 hi').symm
  rw [convex_measure_eq_lem_4614 h hG hφ (d := i + 1) fun n hn => by simp [show n ≠ i by omega],
    convex_measure_eq_of_supp_lem_4 h hG hi' hsupp hoff matrix_det_le_of_cont_lem
      (Finset.singleton_subset_iff.2 (Finset.self_mem_range_succ i))]
  have hU : MatrixLinearNs1134 (artinGaloisDef_1418 (convexMeasureDef_40 i : IsSubmoduleIffPred42 p j)) := by simpa [matrix_linear_exists_lem] using matrix_linear_eq_lem_2208 (1 : MatrixLinearNs806 p j) i
  have h_lin_indep_not_hyp : DependsOn (artinGaloisDef_1418 (convexMeasureDef_40 i : IsSubmoduleIffPred42 p j)) (injDef_114 (p ^ (j + 1)) convexMeasureDef_470 {i} : Set CombinatoricsGraphNs16) :=
    matrix_linear_prop_of_supp_zmod_lem convexMeasureDef_470 Finsupp.support_single_subset
  rw [show (convexMeasureDef_594 convexMeasureDef_470 (1 : MatrixLinearNs806 p j) i).mvpoly_poly_eq_lem_14 W = convexMeasureDef_424 W (injDef_114 (p ^ (j + 1)) convexMeasureDef_470 {i}) by
      rw [WittSubspaceNs122.mvpoly_poly_eq_lem_14, convexMeasureDef_594, map_one, one_smul, injDef_114, Finset.image_singleton],
    matrix_linear_eq_lem_3702 ((hG.zmod_lt_lem_36 h j.le_succ).1.eqv.polynomial_rings_exists_lem hU |>.convex_measure_prop_lem_1182 h_lin_indep_not_hyp)
      ((zmod_eq_lem_932 h hG hU).2.convex_measure_prop_lem_1182 h_lin_indep_not_hyp),
    IsSuppNePred, convex_measure_mem_lem_64, convex_measure_mem_lem_64, matrix_linear_eq_lem_232 G (not_not.2 rfl), hfr]
  rfl

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
