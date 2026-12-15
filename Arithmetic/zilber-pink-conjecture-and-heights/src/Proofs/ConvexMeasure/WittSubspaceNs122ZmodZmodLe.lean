module

public import Proofs.ConvexMeasure.IndepFramesSurjective

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122
export _root_.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122 (coreArithmeticDef_824)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (disjoint_eq_zero_lem_6 convex_measure_prop_of_surj_lem_8 convex_measure_eq_lem_5068 card_eq_lem_654)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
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

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {σ : Type} [Fintype σ] {n : ℕ}

abbrev IsZmodZmodLePred (i : ℕ) (E : σ → towerBound → ZMod (p ^ n)) : towerBound → σ → ZMod (p ^ i) := fun ω α => zmodZmodDef p i (E α ω)

abbrev IsZmodZmodLePred12 (i : ℕ) (E : σ → towerBound → ZMod (p ^ n)) : towerBound → {a : σ × Fin n // i ≤ a.2} → ZMod p :=
  fun ω a => zmodZmodDef_58 p a.1.2 (E a.1.1 ω)

structure ConvexMeasureNs612 (D : ConvexMeasureNs90 W) (E : σ → towerBound → ZMod (p ^ n)) (𝒦 : Set W.M.F) : Prop where
  flat : CoreArithmeticNs488 𝒦
  zmod_eq_of_measurable_lem_2 : ∀ {γ}, ConvexMeasureNs1140 p γ → ∀ α, ∀ i < n, D.zmod_eq_of_measurable_lem_2 γ (zmodZmodDef_58 p i ∘ E α) ∈ 𝒦
  coreArithmeticDef_824 : ∀ x ∈ 𝒦, ConvexMeasureConeNs14 x
  fix : ∀ x ∈ 𝒦, ConvexMeasureConeNs2 (fun ω α => E α ω) x
  coreArithmeticDef_2316 : ∀ {Δ : Type} (Z : towerBound → Δ) (P : σ → ℕ → Prop),
    (∀ ω ω', Z ω = Z ω' ↔ ∀ α, ∀ i < n, P α i → zmodZmodDef_58 p i (E α ω) = zmodZmodDef_58 p i (E α ω')) → IsMvpolyPolyIdealEqZeroPred12 W Z ∈ 𝒦

namespace ConvexMeasureNs612

variable {D : ConvexMeasureNs90 W} {E : σ → towerBound → ZMod (p ^ n)} {𝒦 : Set W.M.F} (h : ConvexMeasureNs612 D E 𝒦)

include h

omit [Fintype σ] in
theorem zmodZmodDef (α : σ) {i : ℕ} (hi : i ≤ n) : IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef p i ∘ E α) ∈ 𝒦 := by
  refine h.coreArithmeticDef_2316 _ (fun β k => β = α ∧ k < i) fun ω ω' => ?_
  rw [Function.comp_apply, Function.comp_apply, convex_measure_iff_of_zmod_lem_2 hi]
  exact ⟨fun hd => by rintro β k - ⟨rfl, hk⟩; exact hd k hk, fun hd k hk => hd α k (hk.trans_le hi) ⟨rfl, hk⟩⟩

omit [Fintype σ] in
theorem low {i : ℕ} (hi : i ≤ n) : IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLePred i E) ∈ 𝒦 := by
  refine h.coreArithmeticDef_2316 _ (fun _ k => k < i) fun ω ω' => ?_
  simp only [IsZmodZmodLePred, funext_iff, convex_measure_iff_of_zmod_lem_2 hi]
  exact ⟨fun hd β k _ hk => hd β k hk, fun hd β k hk => hd β k (hk.trans_le hi) hk⟩

omit [Fintype σ] in
theorem high (i : ℕ) : IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLePred12 i E) ∈ 𝒦 := by
  refine h.coreArithmeticDef_2316 _ (fun _ k => i ≤ k) fun ω ω' => ?_
  simp only [IsZmodZmodLePred12, funext_iff, Subtype.forall, Prod.forall, Fin.forall_iff]

omit [Fintype σ] in
theorem IsMvpolyPolyMvpolyLePred2 (α : σ) : matrixDerivDef_4 W n (E α) ∈ 𝒦 := by
  exact h.flat.core_arithmetic_mem_lem_430 fun i hi => h.zmodZmodDef α (Finset.mem_range.1 hi).le

theorem mvpolyPolyDef_418 : zmodDef_30 W n E ∈ 𝒦 := by
  exact h.flat.core_arithmetic_mem_lem_430 fun α _ => h.IsMvpolyPolyMvpolyLePred2 α

omit [Fintype σ] in
theorem convexMeasureDef_818 {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, ConvexMeasureNs1140 p (γ i)) (α : σ) : convexMeasureDef_818 D n γ (E α) ∈ 𝒦 := by
  exact h.flat.core_arithmetic_mem_lem_430 fun i hi => h.zmod_eq_of_measurable_lem_2 (hγ i) α i (Finset.mem_range.1 hi)

end ConvexMeasureNs612

variable [W.IsDense] [DecidableEq σ] {E L : σ → towerBound → ZMod (p ^ n)}

theorem convex_measure_exists_lem_508 (D : ConvexMeasureNs90 W) (hE : MatrixLinearNs1134 fun ω α => E α ω) : ∃ 𝒦, ConvexMeasureNs612 D E 𝒦 := by
  classical
  have hF := combinatorics_graph_lt_lem_636 hE
  obtain ⟨𝒦, matrix_linear_exists_of_mvpoly_poly_lem_80, h_step_hyp_50300, hfix, -⟩ := ConvexMeasureNs90.flat D hF
  refine ⟨𝒦, matrix_linear_exists_of_mvpoly_poly_lem_80, fun hγ α i hi => h_step_hyp_50300 _ (α, ⟨i, hi⟩) hγ, fun x hx => (hfix x hx).1,
    fun x hx => (hfix x hx).2.mono fun ω ω' hw => funext fun q => congrArg (zmodZmodDef_58 p q.2) (congrFun hw q.1),
    fun Z P IsConvexMeasureExistsPred82 => ?_⟩
  rw [convex_measure_eq_lem_6542 hF (Finset.univ.filter fun q : σ × Fin n => P q.1 q.2) fun ω ω' => by
    rw [IsConvexMeasureExistsPred82]; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.forall, Fin.forall_iff, Function.comp_apply]]
  refine matrix_linear_exists_of_mvpoly_poly_lem_80.core_arithmetic_mem_lem_430 fun q _ => ?_
  rw [← D.one (zmodZmodDef_58 p q.2 ∘ E q.1) ((convex_measure_iff_lem_316.1 hF).1 q)]
  exact h_step_hyp_50300 1 q ConvexMeasureNs524.convex_measure_eq_lem_5646

omit [W.IsDense] in
theorem convex_measure_eq_lem_3032 (hE : MatrixLinearNs1134 fun ω α => E α ω) {i : ℕ} (hi : i ≤ n) : MatrixLinearNs1134 (IsZmodZmodLePred i E) := by
  let c := ZMod.castHom (pow_dvd_pow p hi) (ZMod (p ^ i))
  have hf : Function.Surjective (AddMonoidHom.compLeft c.toAddMonoidHom σ) := fun v =>
    ⟨fun α => (ZMod.ringHom_surjective c (v α)).choose,
      funext fun α => (ZMod.ringHom_surjective c (v α)).choose_spec⟩
  convert hE.comp (convex_measure_prop_of_surj_lem_8 _ hf) using 1
  funext ω α
  exact zmod_eq_lem_752 hi (E α ω)

theorem convex_measure_eq_lem_4892 (hE : MatrixLinearNs1134 fun ω α => E α ω) : zmodDef_30 W n E = core_arithmetic_prop_lem_1546 (Finset.range n) fun i => IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLePred i E) := by
  obtain ⟨D⟩ := convex_measure_eq_lem_3700 (W := W)
  obtain ⟨𝒦, h⟩ := convex_measure_exists_lem_508 D hE
  unfold zmodDef_30 matrixDerivDef_4
  rw [h.flat.core_arithmetic_eq_lem_3778 (u := fun α i => IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef p i ∘ E α)) fun α _ i hi => h.zmodZmodDef α (Finset.mem_range.1 hi).le]
  exact convex_measure_eq_lem_5068 fun i hi => (convex_measure_eq_lem_6542 (e := fun α => zmodZmodDef p i ∘ E α) (convex_measure_eq_lem_3032 hE (Finset.mem_range.1 hi).le)
    Finset.univ fun ω ω' => by simp [funext_iff]).symm

omit [W.IsDense] [Fintype σ] [DecidableEq σ] in
theorem ConvexMeasureFramesNs2.convex_measure_eq_lem_4638 (h : ConvexMeasureFramesNs2 E L) {i : ℕ} (hi : i ≤ n) : IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLePred i L) = IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLePred i E) := by
  exact convex_measure_eq_lem_5488 (fun ω ω' hw => funext ((h i hi ω ω').1 (congrFun hw)))
    fun ω ω' hw => funext ((h i hi ω ω').2 (congrFun hw))

theorem ConvexMeasureFramesNs2.mvpolyPolyDef_418 (h : ConvexMeasureFramesNs2 E L) (hE : MatrixLinearNs1134 fun ω α => E α ω) : zmodDef_30 W n L = zmodDef_30 W n E := by
  rw [convex_measure_eq_lem_4892 (h.deriv_norm_eventually_lem hE), convex_measure_eq_lem_4892 hE]
  exact convex_measure_eq_lem_5068 fun i hi => h.convex_measure_eq_lem_4638 (Finset.mem_range.1 hi).le

omit [W.IsDense] in
theorem convex_measure_le_lem_2128 (hE : MatrixLinearNs1134 fun ω α => E α ω) {i : ℕ} (hi : i ≤ n) : Indep (IsZmodZmodLePred i E) (IsZmodZmodLePred12 i E) := by
  exact core_arithmetic_eq_of_zmod_lem_44 (combinatorics_graph_lt_lem_636 hE) (fun q : σ × Fin n => (q.2 : ℕ) < i)
    (fun ω ω' hd => funext fun α => (convex_measure_iff_of_zmod_lem_2 hi _ _).2 fun k hk => hd (α, ⟨k, hk.trans_le hi⟩) hk)
    fun ω ω' hd => funext fun a => hd a.1 (not_lt.2 a.2)

omit [W.IsDense] [Fintype σ] [DecidableEq σ] in
theorem abs_eq_lem_180 {i : ℕ} (hi : i ≤ n) : IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (IsZmodZmodLePred i E) (IsZmodZmodLePred12 i E)) = IsMvpolyPolyIdealEqZeroPred12 W fun ω α => E α ω := by
  refine convex_measure_eq_lem_5488 (fun ω ω' hw => Prod.ext (funext fun α => congrArg (zmodZmodDef p i) (congrFun hw α))
    (funext fun a => congrArg (zmodZmodDef_58 p a.1.2) (congrFun hw a.1.1))) fun ω ω' hw => funext fun α => ?_
  have h2 := (convex_measure_iff_of_zmod_lem_2 le_rfl (E α ω) (E α ω')).2 fun k hk => by
    by_cases hki : k < i
    · exact (convex_measure_iff_of_zmod_lem_2 hi _ _).1 (congrFun (congrArg Prod.fst hw) α) k hki
    · exact congrFun (congrArg Prod.snd hw) ⟨(α, ⟨k, hk⟩), not_lt.1 hki⟩
  rwa [zmod_le_lem_66, zmod_le_lem_66] at h2

private theorem convex_measure_eq_lem_2524 (B : WittSubspaceNs122) {q : W.M.F} (hq : ConvexMeasureConeNs18 q) : B.MatrixLinearNs2764 W q :=
  ConvexMeasureConeNs26.IsTensorLiouvilleLtPred (I := ∅) (fun g _ _ _ => by rw [hq B.g⁻¹, hq g]) (Finset.disjoint_empty_right _)

omit [W.IsDense] in
private theorem sum_le_lem_834 {B : WittSubspaceNs122} {y : W.M.F} (hy : B.ArtinGaloisNs2186 y) (c : ℝ≥0) : B.ArtinGaloisNs2186 (c • y) := by
  show ConvexMeasureConeNs26 B.I (B.g⁻¹ • c • y)
  rw [smul_comm]
  exact fun g I' hr hd => by rw [smul_comm, hy g I' hr hd]

omit [W.IsDense] in
private theorem sum_le_lem_934 (y : W.M.F) {τ : Type} (s : Finset τ) (u : τ → W.M.F) :
    ∑ j ∈ s, tensorLiouvilleDef_126 y (u j) ≤ tensorLiouvilleDef_126 y (core_arithmetic_prop_lem_1546 s u) := by
  rw [core_arithmetic_prop_lem_1546, ← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, List.sum_cons]; linarith [convex_measure_le_lem_3684 y (u a) (l.map u |>.foldr (· ⊞₂ ·) 0)]

theorem convex_measure_le_lem_1380 {B : WittSubspaceNs122} {x wittSubspaceDef_1026 : W.M.F} (hxc : ConvexMeasureConeNs14 wittSubspaceDef_1026 ∧ B.ArtinGaloisNs2186 wittSubspaceDef_1026) (hx : B.ArtinGaloisNs2186 x) {ϱ : ℝ≥0}
    (h : x ⊞₂ wittSubspaceDef_1026 = ϱ • B.top W) : FilteredRingGrading.ConvexMeasureShiftNs x (wittSubspaceDef_1026 ⊞₂ ϱ • B.mvpoly_poly_eq_lem_14 W) ∧ ConvexMeasureConeNs14 (wittSubspaceDef_1026 ⊞₂ ϱ • B.mvpoly_poly_eq_lem_14 W) ∧
      B.ArtinGaloisNs2186 (wittSubspaceDef_1026 ⊞₂ ϱ • B.mvpoly_poly_eq_lem_14 W) ∧
      ∀ u, B.ArtinGaloisNs2186 u → ϱ * tensorLiouvilleDef_126 u (B.top W) ≤ tensorLiouvilleDef_126 u x + tensorLiouvilleDef_126 u wittSubspaceDef_1026 → FilteredRingGrading.WittSubspacePointsNs4 x (wittSubspaceDef_1026 ⊞₂ ϱ • B.mvpoly_poly_eq_lem_14 W) u := by
  have h_step_hyp_16150 : ConvexMeasureConeNs14 x := fun q hq => by
    have h1 := convex_measure_le_lem_3684 q x wittSubspaceDef_1026
    rw [h, convex_measure_eq_lem_5064, convex_measure_eq_lem_500 q x, convex_measure_eq_lem_500 q wittSubspaceDef_1026, disjoint_eq_zero_lem_6 hxc.1 hxc.2 (convex_measure_eq_lem_2524 B hq), convex_measure_eq_lem_500 q] at h1
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ϱ.coe_nonneg ((WittSubspaceNs122.coreArithmeticDef_824 B).1 q hq)]
  rcases eq_or_ne ϱ 0 with rfl | h_lt_hyp_82
  · rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22] at h
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, convex_measure_eq_lem_2852]
    refine ⟨h, hxc.1, hxc.2, fun u _ hu => (FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_iff_lem_44 h).2 ?_⟩
    have h1 := convex_measure_le_lem_3684 u x wittSubspaceDef_1026
    rw [h, convex_measure_eq_zero_lem_128] at h1
    show tensorLiouvilleDef_126 u x + tensorLiouvilleDef_126 u wittSubspaceDef_1026 = 0
    simp only [NNReal.coe_zero, zero_mul] at hu
    linarith
  have h_step_hyp_16948 : ∀ y : W.M.F, ϱ • ϱ⁻¹ • y = y := fun y => by rw [smul_smul, mul_inv_cancel₀ h_lt_hyp_82, one_smul]
  have h1 : ϱ⁻¹ • x ⊞₂ ϱ⁻¹ • wittSubspaceDef_1026 = B.top W := by rw [← convex_measure_eq_lem_5054, h, smul_smul, inv_mul_cancel₀ h_lt_hyp_82, one_smul]
  obtain ⟨h_eq_hyp_3362, hN, hon, hk⟩ := val_mem_lem ⟨h_step_hyp_16150.smul _, sum_le_lem_834 hx _⟩ ⟨hxc.1.smul _, sum_le_lem_834 hxc.2 _⟩ h1
  have matrix_linear_exists_lem_288 : ϱ • (ϱ⁻¹ • wittSubspaceDef_1026 ⊞₂ B.mvpoly_poly_eq_lem_14 W) = wittSubspaceDef_1026 ⊞₂ ϱ • B.mvpoly_poly_eq_lem_14 W := by rw [convex_measure_eq_lem_5054, h_step_hyp_16948]
  refine ⟨by simpa only [h_step_hyp_16948, matrix_linear_exists_lem_288] using h_eq_hyp_3362.smul ϱ, matrix_linear_exists_lem_288 ▸ hN.smul ϱ, matrix_linear_exists_lem_288 ▸ sum_le_lem_834 hon ϱ, fun u hu hle => ?_⟩
  have hk := (hk u hu).2 (by
    rw [convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, ← mul_add]
    calc tensorLiouvilleDef_126 u (B.top W) = ((ϱ⁻¹ : ℝ≥0) : ℝ) * (ϱ * tensorLiouvilleDef_126 u (B.top W)) := by
          rw [← mul_assoc, ← NNReal.coe_mul, inv_mul_cancel₀ h_lt_hyp_82, NNReal.coe_one, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hle (ϱ⁻¹).coe_nonneg)
  simpa only [h_step_hyp_16948, matrix_linear_exists_lem_288] using h_eq_hyp_3362.convex_measure_eq_lem_2440 hk ϱ

theorem convex_measure_exists_lem_414 (hE : MatrixLinearNs1134 fun ω α => E α ω) {B : WittSubspaceNs122} (hB : B.Is fun ω α => E α ω) :
    ∃ h_step_hyp_16826, FilteredRingGrading.ConvexMeasureShiftNs (zmodDef_30 W n E) h_step_hyp_16826 ∧ (ConvexMeasureConeNs14 (zmodDef_30 W n E) ∧ B.ArtinGaloisNs2186 (zmodDef_30 W n E)) ∧
      (ConvexMeasureConeNs14 h_step_hyp_16826 ∧ B.ArtinGaloisNs2186 h_step_hyp_16826) ∧ (∀ y, B.MatrixLinearNs2764 W y → FilteredRingGrading.WittSubspacePointsNs4 (zmodDef_30 W n E) h_step_hyp_16826 y) ∧
      ∀ i < n, ∀ y, ConvexMeasureConeNs2 (fun ω α => zmodZmodDef_58 p i (E α ω)) y → FilteredRingGrading.WittSubspacePointsNs4 (zmodDef_30 W n E) h_step_hyp_16826 y := by
  obtain ⟨D⟩ := convex_measure_eq_lem_3700 (W := W)
  obtain ⟨𝒦, h⟩ := convex_measure_exists_lem_508 D hE
  have hon : ∀ x ∈ 𝒦, ConvexMeasureConeNs14 x ∧ B.ArtinGaloisNs2186 x := fun x hx => ⟨h.coreArithmeticDef_824 x hx, (h.fix x hx).on hB.ge⟩
  have hm : ∀ i ∈ Finset.range n, IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLePred i E) ∈ 𝒦 := fun i hi => h.low (Finset.mem_range.1 hi).le
  have hm' : ∀ i ∈ Finset.range n, IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLePred12 i E) ∈ 𝒦 := fun i _ => h.high i
  have hmm : ∀ i ∈ Finset.range n, IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLePred i E) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLePred12 i E) ∈ 𝒦 :=
    fun i hi => h.flat.box _ (hm i hi) _ (hm' i hi)
  have hT : ∀ i ≤ n, B.top W = IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (IsZmodZmodLePred i E) (IsZmodZmodLePred12 i E)) := fun i hi => by rw [hB.top, abs_eq_lem_180 hi]
  have hsum : zmodDef_30 W n E ⊞₂ core_arithmetic_prop_lem_1546 (Finset.range n) (fun i => IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLePred12 i E)) = (n : ℝ≥0) • B.top W := by
    rw [convex_measure_eq_lem_4892 hE, show (n : ℝ≥0) = ((Finset.range n).card : ℝ≥0) by simp, ← card_eq_lem_654,
      convex_measure_eq_lem_5068 fun i hi => (hT i (Finset.mem_range.1 hi).le).trans (convex_measure_eq_zero_lem_1022 (convex_measure_le_lem_2128 hE (Finset.mem_range.1 hi).le)).1]
    refine h.flat.ext (h.flat.box _ (h.flat.core_arithmetic_mem_lem_430 hm) _ (h.flat.core_arithmetic_mem_lem_430 hm')) (h.flat.core_arithmetic_mem_lem_430 hmm) fun z hz => ?_
    rw [h.flat.add _ (h.flat.core_arithmetic_mem_lem_430 hm) _ (h.flat.core_arithmetic_mem_lem_430 hm') _ hz, h.flat.abs_sum_le_lem_160 hz hm, h.flat.abs_sum_le_lem_160 hz hm',
      h.flat.abs_sum_le_lem_160 hz hmm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => (h.flat.add _ (hm i hi) _ (hm' i hi) _ hz).symm
  have hx := hon _ h.mvpolyPolyDef_418
  obtain ⟨h_eq_hyp_3362, hN, h_mem_hyp_1824, hk⟩ := convex_measure_le_lem_1380 (hon _ (h.flat.core_arithmetic_mem_lem_430 hm')) hx.2 hsum
  refine ⟨_, h_eq_hyp_3362, hx, ⟨hN, h_mem_hyp_1824⟩, fun y hy => (h_eq_hyp_3362.polynomial_rings_iff_lem_330 y).2 ?_, fun i hi y hy => ?_⟩
  · rw [convex_measure_eq_lem_500 y, convex_measure_eq_lem_500 y, disjoint_eq_zero_lem_6 hx.1 hx.2 hy, disjoint_eq_zero_lem_6 hN h_mem_hyp_1824 hy, add_zero]
  have h_submodule_mem_hyp_62 : ConvexMeasureConeNs2 (fun ω α => E α ω) y := hy.mono fun ω ω' hw => funext fun α => congrArg (zmodZmodDef_58 p i) (congrFun hw α)
  refine hk y (h_submodule_mem_hyp_62.on hB.ge) ?_
  have key : ∀ j ∈ Finset.range n, tensorLiouvilleDef_126 y (B.top W) = tensorLiouvilleDef_126 y (IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLePred j E)) + tensorLiouvilleDef_126 y (IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLePred12 j E)) := by
    intro j hj
    have hjn := (Finset.mem_range.1 hj).le
    rcases lt_or_ge i j with hij | hji
    · have hl : ConvexMeasureConeNs2 (IsZmodZmodLePred j E) y := hy.mono fun ω ω' hw => funext fun α =>
        (convex_measure_iff_of_zmod_lem_2 hjn _ _).1 (congrFun hw α) i hij
      obtain ⟨e1, e2⟩ := convex_measure_eq_zero_lem_106 (convex_measure_le_lem_2128 hE hjn) hl
      rw [hT j hjn, e1, e2, add_zero]
    · have hh : ConvexMeasureConeNs2 (IsZmodZmodLePred12 j E) y := hy.mono fun ω ω' hw => funext fun α => congrFun hw ⟨(α, ⟨i, hi⟩), hji⟩
      obtain ⟨e1, e2⟩ := convex_measure_eq_zero_lem_106 (convex_measure_le_lem_2128 hE hjn).symm hh
      rw [hT j hjn, convex_measure_eq_lem_5488 (Z' := mvpoly_poly_eq_lem_28 (IsZmodZmodLePred12 j E) (IsZmodZmodLePred j E)) (fun ω ω' hw => Prod.ext (congrArg Prod.snd hw)
        (congrArg Prod.fst hw)) (fun ω ω' hw => Prod.ext (congrArg Prod.snd hw) (congrArg Prod.fst hw)), e1, e2, zero_add]
  have hs := Finset.sum_congr rfl key
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  rw [convex_measure_eq_lem_4892 hE, NNReal.coe_natCast, hs]
  linarith [sum_le_lem_934 y (Finset.range n) fun j => IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLePred j E), sum_le_lem_934 y (Finset.range n) fun j => IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLePred12 j E)]

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
