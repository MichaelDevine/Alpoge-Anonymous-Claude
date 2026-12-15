module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleTensorLiouvilleEq
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart57
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart75
import Proofs.MatrixLinear.PlacedTensorLiouvilleCoreArithmeticIff
import Proofs.MatrixLinear.PlacedTensorLiouvilleCoreArithmeticEqPart2
import Proofs.CoreArithmetic.ConvexMeasureShiftNsWittSubspaceEqPart2
import Proofs.ConvexMeasure.ConvexMeasureNs186ConvexMeasureIffPart2

@[expose] public section

open Filter Topology

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticProdNs

open CoreArithmeticNs3666 ConvexMeasureNs826 CoreArithmeticNs170 CoreArithmeticNs170.Sub

variable {K : Type} [Field K] {M N : ConvexMeasureNs826.{0} K} {ι : Type} [Fintype ι] {a b : M.F}

def IsMatrixLinearLePred94 (a b : M.F) (e : M.toCoreArithmeticNs170.matrixLinearDef_1282) : Prop :=
  e * e = e ∧ ∀ U, FilteredRingGrading.ConvexMeasureShiftNs2 a b U → U.matrixLinearDef_58 e ≤ U

def ConvexMeasureNs98 (a b : M.F) (S : M.Sub ι) : Prop := ∀ e, IsMatrixLinearLePred94 a b e → S.matrixLinearDef_58 e ≤ S

theorem matrix_linear_eq_lem_4010 : ConvexMeasureNs98 a b (⊥ : M.Sub ι) := fun e _ => by rw [core_arithmetic_le_lem_1906]

theorem ConvexMeasureNs98.abs_eq_lem_14 {S T : M.Sub ι} (hS : ConvexMeasureNs98 a b S) (hT : ConvexMeasureNs98 a b T) : ConvexMeasureNs98 a b (S ⊔ T) :=
  fun e he => by rw [core_arithmetic_eq_lem_20124]; exact sup_le_sup (hS e he) (hT e he)

theorem matrix_linear_exists_lem_1392 (v : ι → K) {U : M.Sub Unit} (hU : FilteredRingGrading.ConvexMeasureShiftNs2 a b U) : ConvexMeasureNs98 a b (U.suppSumDef v) :=
  fun e he => by rw [CoreArithmeticNs170.Sub.suppSumDef, Sub.matrix_linear_eq_of_matrix_lem_478]; exact matrix_le_lem_6 _ (he.2 U hU)

theorem matrix_linear_exists_lem_962 (h : FilteredRingGrading.ConvexMeasureShiftNs a b) (t : ℝ) :
    ∃ e, IsMatrixLinearLePred94 a b e ∧ matrixLinearDef_58 e ⊤ = a.step t := by
  obtain ⟨e, he, hA, hB⟩ := matrix_linear_eq_lem_374 (h.convex_measure_mem_lem_280 t)
  refine ⟨e, ⟨he, fun U hU => ?_⟩, hA⟩
  set B' := ⨆ s ∈ Set.Ioi (-t), b.step s
  have h_step_hyp_6684 : ∀ w : Unit → M.W, (fun i => e.1 (w i)) ∈ (a.step t).1 :=
    fun w => hA ▸ ⟨w, trivial, rfl⟩
  have h_step_hyp_10374 : ∀ w : Unit → M.W, (fun i => (1 - e).1 (w i)) ∈ B'.1 := fun w => hB ▸ ⟨w, trivial, rfl⟩
  have kill : ∀ w : Unit → M.W, w ∈ B'.1 → (fun i => e.1 (w i)) = 0 := fun w hw =>
      funext fun i => by
    simpa [show (1 - e).1 = 1 - e.1 from rfl] using (core_arithmetic_iff_lem_362
      (IsIdempotentElem.one_sub (show IsIdempotentElem e from he))).1 (hB ▸ hw) i
  have bound : ∀ r < t, a.schemes_curves_eq_lem_2 {r} = 0 → matrixLinearDef_900 (U ⊔ U.matrixLinearDef_58 e) ≤ matrixLinearDef_900 U +
      (matrixLinearDef_900 (a.step r) - matrixLinearDef_900 (a.step t)) := by
    intro r hr hr0
    have log_height_finrank_eq_zero_of_mvpoly_poly_lem : a.step t ≤ a.step r := a.anti hr.le
    have h_le_hyp_3448 : b.step (-r) ≤ B' := le_iSup₂_of_le (-r) (neg_lt_neg hr) le_rfl
    have sub : U.matrixLinearDef_58 e ≤ U ⊔ (a.step r ⊓ B') := by
      rintro _ ⟨u, hu, rfl⟩
      rw [(h.convex_measure_iff_lem_22 U).1 hU r hr0] at hu
      obtain ⟨u1, hu1, core_arithmetic_eq_lem_20322, hu2, rfl⟩ := Submodule.mem_sup.1 hu
      have linear_recurrence_eq_lem_500 := congrFun (kill core_arithmetic_eq_lem_20322 (h_le_hyp_3448 hu2.2))
      have e1 : (fun i => e.1 ((u1 + core_arithmetic_eq_lem_20322) i)) = u1 - (u1 - fun i => e.1 (u1 i)) := funext fun i => by
        have := linear_recurrence_eq_lem_500 i; simp only [Pi.add_apply, map_add, Pi.sub_apply, Pi.zero_apply] at this ⊢
        rw [this]; abel
      show (fun i => e.1 ((u1 + core_arithmetic_eq_lem_20322) i)) ∈ (U ⊔ a.step r ⊓ B').1
      rw [e1]
      exact Submodule.sub_mem_sup hu1.1
        ⟨Submodule.sub_mem _ hu1.2 (log_height_finrank_eq_zero_of_mvpoly_poly_lem (h_step_hyp_6684 u1)), by convert h_step_hyp_10374 u1 using 1⟩
    have hs : a.step t ⊔ a.step r ⊓ B' = a.step r := by
      rw [inf_comm, ← sup_inf_assoc_of_le _ log_height_finrank_eq_zero_of_mvpoly_poly_lem, (h.convex_measure_mem_lem_280 t).sup_eq_top, top_inf_eq]
    have m := convex_measure_eq_lem_6674 (a.step t) (a.step r ⊓ B')
    rw [← inf_assoc, inf_eq_left.2 log_height_finrank_eq_zero_of_mvpoly_poly_lem, (h.convex_measure_mem_lem_280 t).inf_eq_bot, convex_measure_eq_zero_lem_754, hs] at m
    linarith [core_arithmetic_le_lem_4348 U (a.step r ⊓ B'), tendsto_mono_exists_lem_2.monotone (sup_le le_sup_left sub)]
  have sumDef_184 : ∃ᶠ r in 𝓝[<] t, a.schemes_curves_eq_lem_2 {r} = 0 := Filter.frequently_iff.2 fun hV => by
    obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hV
    obtain ⟨r, hr, hlr, log_height_finrank_eq_zero_of_mvpoly_poly_lem⟩ :=
      (MeasureTheory.Measure.dense_of_ae (FilteredRingGrading.ConvexMeasureNs186.abs_eq_zero_lem_200 a)).exists_between hl
    exact ⟨r, hsub ⟨hlr, log_height_finrank_eq_zero_of_mvpoly_poly_lem⟩, hr⟩
  suffices hle : matrixLinearDef_900 (U ⊔ U.matrixLinearDef_58 e) ≤ matrixLinearDef_900 U from
    le_sup_right.trans (core_arithmetic_le_lem_3452 le_sup_left hle).symm.le
  by_contra! hlt
  have ev := ((FilteredRingGrading.tendsto_lt_lem_12 a t).sub_const (val (a.step t))).eventually
    (Iio_mem_nhds (show _ < matrixLinearDef_900 (U ⊔ U.matrixLinearDef_58 e) - matrixLinearDef_900 U by rw [sub_self]; exact sub_pos.2 hlt))
  obtain ⟨r, hr0, h_sum_eq_hyp_28, hr⟩ := (sumDef_184.and_eventually (ev.and self_mem_nhdsWithin)).exists
  simp only [convex_measure_eq_lem_1920] at h_sum_eq_hyp_28
  linarith [bound r hr hr0]

theorem matrix_linear_eq_lem_12352 {c c' : M.Sub Unit} (h : c' ≤ c) {e : M.toCoreArithmeticNs170.matrixLinearDef_1282} (he : e * e = e)
    (image : matrixLinearDef_58 e ⊤ = c') {S T : M.Sub ι} (hS : S.matrixLinearDef_58 e ≤ S) (hT : T.matrixLinearDef_58 e ≤ T) :
    convexMeasureDef_906 h ι S ⊓ convexMeasureDef_906 h ι T = convexMeasureDef_906 h ι (S ⊓ T) := by
  have hE : (⊤ : M.Sub ι).matrixLinearDef_58 e = c'.pow ι := by rw [← matrix_linear_le_lem_1510, Sub.matrix_eq_lem_1242, image]
  have fix : ∀ x : ι → M.W, x ∈ (c'.pow ι).1 → (fun i => e.1 (x i)) = x := fun x hx =>
    funext ((core_arithmetic_iff_lem_362 he).1 (hE ▸ hx))
  have matrix_linear_mem_lem_1142 : ∀ x : ι → M.W, (fun i => e.1 (x i)) ∈ (c'.pow ι).1 := fun x => hE ▸ ⟨x, trivial, rfl⟩
  have part : ∀ X : M.Sub ι, X.matrixLinearDef_58 e ≤ X → ∀ z : ι → M.W, z ∈ (X ⊓ c.pow ι ⊔ c'.pow ι).1 →
      (z - fun i => e.1 (z i)) ∈ (X ⊓ c.pow ι).1 := by
    intro X hX z hz
    obtain ⟨s, hs, b, hb, rfl⟩ := Submodule.mem_sup.1 hz
    have finrank_le_lem_260 : ((s + b) - fun i => e.1 ((s + b) i)) = s - fun i => e.1 (s i) := funext fun i => by
      have hi := congrFun (fix b hb) i
      simp only [Pi.add_apply, Pi.sub_apply, map_add] at hi ⊢; rw [hi]; abel
    rw [finrank_le_lem_260]
    exact Submodule.sub_mem _ hs ⟨hX ⟨s, hs.1, rfl⟩, matrix_linear_le_lem_1692 h (matrix_linear_mem_lem_1142 s)⟩
  have norm : ∀ X : M.Sub ι, convexMeasureDef_906 h ι X = convexMeasureDef_906 h ι (X ⊓ c.pow ι ⊔ c'.pow ι) := fun X =>
    le_antisymm ((convex_measure_iff_lem_56 h).2 (le_sup_of_le_left (le_inf le_sup_left inf_le_right)))
      ((convex_measure_iff_lem_56 h).2 inf_le_left)
  refine le_antisymm ?_ (le_inf ((convexMeasureDef_906 h ι).monotone inf_le_left)
      ((convexMeasureDef_906 h ι).monotone inf_le_right))
  rw [norm S, norm T, ← convex_measure_eq_lem_7474 h le_sup_right, convex_measure_iff_lem_56]
  intro z hz
  have h1 := part S hS z hz.1.1
  rw [← sub_add_cancel z fun i => e.1 (z i)]
  exact Submodule.add_mem_sup ⟨⟨h1.1, (part T hT z hz.1.2).1⟩, h1.2⟩ (matrix_linear_mem_lem_1142 z)

theorem matrix_linear_eq_lem_11376 (h : FilteredRingGrading.ConvexMeasureShiftNs a b) (C : M.ConvexMeasureClassesNs)
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ t, C.c j = a.step t)
    {S T : M.Sub ι} (hS : ConvexMeasureNs98 a b S) (hT : ConvexMeasureNs98 a b T) : matrixLinearDef_900 (C.convexMeasureDef_832 ι S ⊓ C.convexMeasureDef_832 ι T) =
        matrixLinearDef_900 (S ⊓ T) := by
  have abs_exists_lem_108 : ∀ j : Fin C.n, convexMeasureDef_906 (C.submodule_le_of_witt_mvpoly_lem j) ι S ⊓ convexMeasureDef_906 (C.submodule_le_of_witt_mvpoly_lem j) ι T =
      convexMeasureDef_906 (C.submodule_le_of_witt_mvpoly_lem j) ι (S ⊓ T) := fun j => by
    rcases hC j.succ with e | e | ⟨t, e⟩
    · exact matrix_linear_eq_lem_12352 _ (mul_one 1) (by rw [Sub.matrix_linear_eq_lem_11784, e]) (Sub.matrix_linear_eq_lem_11784 S).le
        (Sub.matrix_linear_eq_lem_11784 T).le
    · exact matrix_linear_eq_lem_12352 _ (mul_zero 0) (by rw [Sub.matrix_linear_le_lem_1668, e])
        ((Sub.matrix_linear_le_lem_1668 S).trans_le bot_le) ((Sub.matrix_linear_le_lem_1668 T).trans_le bot_le)
    · obtain ⟨f, hf, im⟩ := matrix_linear_exists_lem_962 h t
      exact matrix_linear_eq_lem_12352 _ hf.1 (im.trans e.symm) (hS f hf) (hT f hf)
  have := C.matrix_linear_eq_lem_11376 (S ⊓ T) (S ⊓ T)
  simp only [inf_idem] at this
  rw [C.matrix_linear_eq_lem_11376, Finset.sum_congr rfl fun j _ => by rw [abs_exists_lem_108 j], ← this]
  exact C.core_arithmetic_le_of_poly_lem_2.matrix_linear_eq_lem_8036 ι (S ⊓ T)

theorem matrix_linear_exists_lem_190 (a : M.F) :
    ∃ (N : ConvexMeasureNs826.{0} K) (d : ConvexMeasureNs2184 M N) (a' : N.F), TensorLiouvilleNs98 d a a' ∧
    ∀ b, FilteredRingGrading.ConvexMeasureShiftNs a b → ∀ (ι : Type) [Fintype ι] (S T : M.Sub ι), ConvexMeasureNs98 a b S → ConvexMeasureNs98 a b T →
      d.matrixLinearDef_1292 ι (S ⊔ T) = d.matrixLinearDef_1292 ι S ⊔ d.matrixLinearDef_1292 ι T := by
  obtain ⟨C, 𝒰, N, U, a', -, hC, -, matrixLinearDef_1292, -⟩ := tensor_liouville_exists_lem_80 M a
      (ConvexMeasureNs1594.triv Unit M) fun _ => rfl
  refine ⟨N, _, a', matrixLinearDef_1292, fun b h ι _ S T hS hT => ?_⟩
  rw [U.tensor_liouville_eq_lem_260, U.tensor_liouville_eq_lem_260, U.tensor_liouville_eq_lem_260, ← U.convex_measure_eq_lem_4752]
  congr 1; funext i
  show (C i).convexMeasureDef_832 ι (S ⊔ T) = (C i).convexMeasureDef_832 ι S ⊔ (C i).convexMeasureDef_832 ι T
  have l := fun X => (C i).core_arithmetic_le_of_poly_lem_2.matrix_linear_eq_lem_8036 ι X
  refine (core_arithmetic_le_lem_3452 (sup_le ((C i).convexMeasureDef_832 ι |>.mono le_sup_left)
    ((C i).convexMeasureDef_832 ι |>.mono le_sup_right)) ?_).symm
  have := convex_measure_eq_lem_6674 ((C i).convexMeasureDef_832 ι S) ((C i).convexMeasureDef_832 ι T); have := convex_measure_eq_lem_6674 S T
  have := l (S ⊔ T); have := l S; have := l T; have := matrix_linear_eq_lem_11376 h (C i) (hC i) hS hT
  change matrixLinearDef_900 ((C i).convexMeasureDef_832 ι (S ⊔ T)) ≤ _
  simp only [ConvexMeasureClassesNs.core_arithmetic_le_of_poly_lem_2] at *
  linarith

theorem matrix_linear_exists_lem_1148 {v : ι → K} (core_arithmetic_eq_lem_15176 : v ≠ 0) (U : M.Sub Unit) : matrixLinearDef_900 (M := M) (U.suppSumDef v) = matrixLinearDef_900 U := by
  refine core_arithmetic_prop_of_matrix_lem_88 (bot_unique fun x hx => ?_) U
  obtain ⟨i, hi⟩ := Function.ne_iff.1 core_arithmetic_eq_lem_15176
  have h := congrFun (show arithmeticAction M.W _ x = 0 from hx) i
  simp [matrix_sum_iff_lem_12] at h; show x = 0; funext u; exact h.resolve_left hi

theorem matrix_linear_eq_lem_9936 (d : ConvexMeasureNs2184 M N) (v : ι → K) (U : M.Sub Unit) : d.matrixLinearDef_1292 ι (U.suppSumDef v) =
    (d.matrixLinearDef_1292 Unit U).suppSumDef v := by
  by_cases core_arithmetic_eq_lem_15176 : v = 0
  · have h0 : ∀ {P : ConvexMeasureNs826.{0} K} (W : P.Sub Unit), W.suppSumDef v = ⊥ := fun W => bot_unique fun x hx => by
      obtain ⟨w, -, rfl⟩ := matrix_linear_iff_lem_1240.1 hx; show _ = 0; funext i; simp [core_arithmetic_eq_lem_15176]
    rw [h0, h0, d.matrix_eq_lem_420]
  exact (core_arithmetic_le_lem_3452 (d.map_le _ U)
      ((le_of_eq (by rw [← suppSumDef, ← suppSumDef, matrix_linear_exists_lem_1148 core_arithmetic_eq_lem_15176, d.matrix_linear_eq_lem_8036, d.matrix_linear_eq_lem_8036, matrix_linear_exists_lem_1148 core_arithmetic_eq_lem_15176])))).symm

section Sum

variable {d : ConvexMeasureNs2184 M N}
  (sup : ∀ S T : M.Sub ι, ConvexMeasureNs98 a b S → ConvexMeasureNs98 a b T → d.matrixLinearDef_1292 ι (S ⊔ T) = d.matrixLinearDef_1292 ι S ⊔ d.matrixLinearDef_1292 ι T)

include sup

theorem matrix_linear_eq_lem_11644 {κ : Type} [Fintype κ] (v : κ → ι → K) {U : κ → M.Sub Unit}
    (hU : ∀ i, FilteredRingGrading.ConvexMeasureShiftNs2 a b (U i)) :
    ConvexMeasureNs98 a b (⨆ i, (U i).suppSumDef (v i) : M.Sub ι) ∧
      d.matrixLinearDef_1292 ι (⨆ i, (U i).suppSumDef (v i)) = ⨆ i, ((d.matrixLinearDef_1292 Unit (U i)).suppSumDef (v i) : N.Sub ι) := by
  classical
  have key : ∀ s : Finset κ, ConvexMeasureNs98 a b (s.sup fun i => (U i).suppSumDef (v i)) ∧
      d.matrixLinearDef_1292 ι (s.sup fun i => (U i).suppSumDef (v i)) = s.sup fun i =>
          ((d.matrixLinearDef_1292 Unit (U i)).suppSumDef (v i) : N.Sub ι) := by
    intro s; induction s using Finset.induction_on with
    | empty => exact ⟨matrix_linear_eq_lem_4010, d.matrix_eq_lem_420⟩
    | insert j s hj ih =>
      rw [Finset.sup_insert, Finset.sup_insert]
      exact ⟨(matrix_linear_exists_lem_1392 _ (hU j)).abs_eq_lem_14 ih.1, by rw [sup _ _ (matrix_linear_exists_lem_1392 _ (hU j)) ih.1, ih.2, matrix_linear_eq_lem_9936]⟩
  simpa only [← Finset.sup_univ_eq_iSup] using key Finset.univ

end Sum

section PolynomialRingsNs712

variable {d : ConvexMeasureNs2184 M N} {a' : N.F} (matrixLinearDef_1292 : TensorLiouvilleNs98 d a a') (h : FilteredRingGrading.ConvexMeasureShiftNs a b)

include matrixLinearDef_1292 h

theorem matrix_linear_eq_lem_13728 : d.convexMeasureDef_370 b = a' := by
  have h' := d.convex_measure_prop_lem_1818 h (matrixLinearDef_1292.convex_measure_eq_lem_4656 (by
    rw [show a ⊞₂ b = 0 from h, convex_measure_eq_zero_lem_128, h.core_arithmetic_eq_lem_22350 (FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_eq_lem_3640 h)]; ring))
  exact matrixLinearDef_1292.matrix_linear_eq_lem_3368.witt_subspace_prop_lem_2 (matrixLinearDef_1292.polynomial_rings_prop_lem_2038 b) matrixLinearDef_1292.matrix_linear_eq_lem_3368.convex_measure_eq_lem_1652 (Eq.trans h'.symm (Eq.symm matrixLinearDef_1292.matrix_linear_eq_lem_3368.symm))

theorem matrix_linear_eq_lem_10934 {y : M.F} (hy : FilteredRingGrading.WittSubspacePointsNs4 a b y) : d.convexMeasureDef_370 (y ⊞₂ b) = d.convexMeasureDef_370 y ⊞₂ a' := by
  rw [d.core_arithmetic_eq_lem_24402 (by rw [matrix_linear_eq_lem_13728 matrixLinearDef_1292 h, matrixLinearDef_1292.matrix_linear_eq_lem_3368.core_arithmetic_eq_lem_22350 (matrixLinearDef_1292.polynomial_rings_prop_lem_2038 y), matrixLinearDef_1292.integral_eq_lem_164, h.core_arithmetic_eq_lem_22350 hy]),
    matrix_linear_eq_lem_13728 matrixLinearDef_1292 h]

end PolynomialRingsNs712

theorem convex_measure_prop_of_matrix_lem_34 {a b b' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs a b) (h' : FilteredRingGrading.ConvexMeasureShiftNs a b')
    {ρ κ κ' : Type} [Fintype ρ] [Fintype κ]
    [Fintype κ'] (x : κ → M.F) (y : κ' → M.F) (hx : ∀ i, FilteredRingGrading.WittSubspacePointsNs4 a b (x i) ∧ FilteredRingGrading.WittSubspacePointsNs4 a b' (x i))
    (hy : ∀ k, FilteredRingGrading.WittSubspacePointsNs4 a b (y k) ∧ FilteredRingGrading.WittSubspacePointsNs4 a b' (y k)) (v : κ → ρ → K) (v' : κ' → ρ → K)
    (α : κ → ℝ) (β : κ' → ℝ) :
    matrixLinearDef_900 (M := M) ((⨆ i, suppSumDef (v i) ((x i).step (α i))) ⊔ (⨆ k, suppSumDef (v' k) ((y k ⊞₂ b).step (β k)))) =
    matrixLinearDef_900 (M := M) ((⨆ i, suppSumDef (v i) ((x i).step (α i))) ⊔
             (⨆ k, suppSumDef (v' k) ((y k ⊞₂ b').step (β k)))) := by
  obtain ⟨N, d, a', matrixLinearDef_1292, sup⟩ := matrix_linear_exists_lem_190 a
  have side : ∀ c, FilteredRingGrading.ConvexMeasureShiftNs a c → (∀ i, FilteredRingGrading.WittSubspacePointsNs4 a c (x i)) → (∀ k, FilteredRingGrading.WittSubspacePointsNs4 a c (y k)) →
      matrixLinearDef_900 (M := M) ((⨆ i, suppSumDef (v i) ((x i).step (α i))) ⊔
               (⨆ k, suppSumDef (v' k) ((y k ⊞₂ c).step (β k)))) =
      matrixLinearDef_900 (M := N) ((⨆ i, suppSumDef (v i) ((d.convexMeasureDef_370 (x i)).step (α i))) ⊔
        (⨆ k, suppSumDef (v' k) ((d.convexMeasureDef_370 (y k) ⊞₂ a').step (β k)))) := by
    intro c hc hxc hyc
    have hX := matrix_linear_eq_lem_11644 (sup c hc ρ) v (U := fun i => (x i).step (α i)) fun i => hxc i _
    have hY := matrix_linear_eq_lem_11644 (sup c hc ρ) v' (U := fun k => (y k ⊞₂ c).step (β k))
      fun k => hc.convex_measure_eq_lem_6714 (hyc k) hc.convex_measure_eq_lem_1652 _
    rw [← d.matrix_linear_eq_lem_8036, sup c hc ρ _ _ hX.1 hY.1, hX.2, hY.2]
    congr 2; exact iSup_congr fun k => by rw [← matrix_linear_eq_lem_10934 matrixLinearDef_1292 hc (hyc k), ConvexMeasureNs2184.convex_measure_eq_lem_1106]
  rw [side b h (fun i => (hx i).1) (fun k => (hy k).1), side b' h' (fun i => (hx i).2)
      (fun k => (hy k).2)]

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticProdNs
