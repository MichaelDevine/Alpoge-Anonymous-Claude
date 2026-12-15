module

public import Proofs.ConvexMeasure.MatrixLinearNs370FramesSurjective

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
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
theorem zmodZmodDef (α : σ) {i : ℕ} (hi : i ≤ n) : IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef p i ∘ E α) ∈ 𝒦 :=
  h.coreArithmeticDef_2316 _ (fun β k => β = α ∧ k < i) fun _ _ => (convex_measure_iff_of_zmod_lem_2 hi _ _).trans
    ⟨fun e _ k _ hk => hk.1 ▸ e k hk.2, fun e k hk => e α k (hk.trans_le hi) ⟨rfl, hk⟩⟩
omit [Fintype σ] in
theorem low {i : ℕ} (hi : i ≤ n) : IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLePred i E) ∈ 𝒦 :=
  h.coreArithmeticDef_2316 _ (fun _ k => k < i) fun _ _ => funext_iff.trans (forall_congr' fun _ => (convex_measure_iff_of_zmod_lem_2 hi _ _).trans
    ⟨fun e k _ hk => e k hk, fun e k hk => e k (hk.trans_le hi) hk⟩)
omit [Fintype σ] in
theorem high (i : ℕ) : IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLePred12 i E) ∈ 𝒦 :=
  h.coreArithmeticDef_2316 _ (fun _ k => i ≤ k) fun _ _ => funext_iff.trans
    ⟨fun e α k hk hi => e ⟨(α, ⟨k, hk⟩), hi⟩, fun e a => e _ _ a.1.2.2 a.2⟩
omit [Fintype σ] in
theorem IsMvpolyPolyMvpolyLePred2 (α : σ) : matrixDerivDef_4 W n (E α) ∈ 𝒦 := h.flat.core_arithmetic_mem_lem_430 fun _ hi => h.zmodZmodDef α (Finset.mem_range.1 hi).le
theorem mvpolyPolyDef_418 : zmodDef_30 W n E ∈ 𝒦 := h.flat.core_arithmetic_mem_lem_430 fun α _ => h.IsMvpolyPolyMvpolyLePred2 α
omit [Fintype σ] in
theorem convexMeasureDef_818 {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, ConvexMeasureNs1140 p (γ i)) (α : σ) : convexMeasureDef_818 D n γ (E α) ∈ 𝒦 :=
  h.flat.core_arithmetic_mem_lem_430 fun i hi => h.zmod_eq_of_measurable_lem_2 (hγ i) α i (Finset.mem_range.1 hi)
end ConvexMeasureNs612

variable [W.IsDense] [DecidableEq σ] {E L : σ → towerBound → ZMod (p ^ n)}
theorem convex_measure_exists_lem_508 (D : ConvexMeasureNs90 W) (hE : MatrixLinearNs1134 fun ω α => E α ω) : ∃ 𝒦, ConvexMeasureNs612 D E 𝒦 := by
  classical
  have hd := combinatorics_graph_lt_lem_636 hE
  obtain ⟨𝒦, flat, zmod_eq_of_measurable_lem_2, mem, -⟩ := D.flat (E := fun a : σ × Fin n => zmodZmodDef_58 p a.2 ∘ E a.1) hd
  refine ⟨𝒦, flat, fun hγ α i hi => zmod_eq_of_measurable_lem_2 _ (α, ⟨i, hi⟩) hγ, fun x hx => (mem x hx).1,
    fun x hx => (mem x hx).2.mono fun ω ω' e => funext fun a => congrArg (zmodZmodDef_58 p a.2) (congrFun e a.1), fun Z P IsConvexMeasureExistsPred82 => ?_⟩
  rw [convex_measure_eq_lem_6542 hd (Finset.univ.filter fun a => P a.1 a.2) fun ω ω' => (IsConvexMeasureExistsPred82 ω ω').trans
    ⟨fun e a ha => e _ _ a.2.2 (Finset.mem_filter.1 ha).2, fun e α i hi hP => e (α, ⟨i, hi⟩) (by simpa using hP)⟩]
  refine flat.core_arithmetic_mem_lem_430 fun a _ => ?_
  rw [← D.one _ ((convex_measure_iff_lem_316.1 hd).1 a)]
  exact zmod_eq_of_measurable_lem_2 _ a (ConvexMeasureNs1140.const 1)

omit [W.IsDense] in
theorem convex_measure_eq_lem_3032 (hE : MatrixLinearNs1134 fun ω α => E α ω) {i : ℕ} (hi : i ≤ n) : MatrixLinearNs1134 (IsZmodZmodLePred i E) := by
  have := hE.comp (convex_measure_prop_of_surj_lem_8 ((ZMod.castHom (pow_dvd_pow p hi) (ZMod (p ^ i))).toAddMonoidHom.compLeft σ)
    (ZMod.castHom_surjective (pow_dvd_pow p hi)).comp_left)
  convert this using 1
  funext ω α
  exact zmod_eq_lem_752 hi _

theorem convex_measure_eq_lem_4892 (hE : MatrixLinearNs1134 fun ω α => E α ω) : zmodDef_30 W n E = core_arithmetic_prop_lem_1546 (Finset.range n) fun i => IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLePred i E) := by
  obtain ⟨D⟩ := convex_measure_eq_lem_3700 (W := W)
  obtain ⟨𝒦, h⟩ := convex_measure_exists_lem_508 D hE
  refine (h.flat.core_arithmetic_eq_lem_3778 fun α _ i hi => h.zmodZmodDef α (Finset.mem_range.1 hi).le).trans (convex_measure_eq_lem_5068 fun i hi => ?_)
  exact (convex_measure_eq_lem_6542 (e := fun α => zmodZmodDef p i ∘ E α) (convex_measure_eq_lem_3032 hE (Finset.mem_range.1 hi).le) Finset.univ
    fun _ _ => by simp [funext_iff]).symm

omit [W.IsDense] [Fintype σ] [DecidableEq σ] in
theorem ConvexMeasureFramesNs2.convex_measure_eq_lem_4638 (h : ConvexMeasureFramesNs2 E L) {i : ℕ} (hi : i ≤ n) : IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLePred i L) = IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLePred i E) :=
  convex_measure_eq_lem_5488 (fun ω ω' e => funext ((h i hi ω ω').1 (congrFun e))) fun ω ω' e => funext ((h i hi ω ω').2 (congrFun e))

theorem ConvexMeasureFramesNs2.mvpolyPolyDef_418 (h : ConvexMeasureFramesNs2 E L) (hE : MatrixLinearNs1134 fun ω α => E α ω) : zmodDef_30 W n L = zmodDef_30 W n E := by
  rw [convex_measure_eq_lem_4892 hE, convex_measure_eq_lem_4892 (h.deriv_norm_eventually_lem hE)]
  exact convex_measure_eq_lem_5068 fun i hi => h.convex_measure_eq_lem_4638 (Finset.mem_range.1 hi).le

omit [W.IsDense] in
theorem convex_measure_le_lem_2128 (hE : MatrixLinearNs1134 fun ω α => E α ω) {i : ℕ} (hi : i ≤ n) : Indep (IsZmodZmodLePred i E) (IsZmodZmodLePred12 i E) :=
  core_arithmetic_eq_of_zmod_lem_44 (combinatorics_graph_lt_lem_636 hE) (fun a => a.2 < i)
    (fun _ _ e => funext fun α => (convex_measure_iff_of_zmod_lem_2 hi _ _).2 fun k hk => e (α, ⟨k, hk.trans_le hi⟩) hk)
    fun _ _ e => funext fun a => e a.1 a.2.not_gt

omit [W.IsDense] [Fintype σ] [DecidableEq σ] in
theorem abs_eq_lem_180 {i : ℕ} (hi : i ≤ n) : IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (IsZmodZmodLePred i E) (IsZmodZmodLePred12 i E)) = IsMvpolyPolyIdealEqZeroPred12 W fun ω α => E α ω := by
  refine convex_measure_eq_lem_5488 (fun ω ω' e => Prod.ext (funext fun α => congrArg (zmodZmodDef p i) (congrFun e α))
    (funext fun a => congrArg (zmodZmodDef_58 p a.1.2) (congrFun e a.1.1))) fun ω ω' e => funext fun α => (bij_zmod_eq_lem_2 n).1 ?_
  funext k
  rcases lt_or_ge k.1 i with hk | hk
  · exact (convex_measure_iff_of_zmod_lem_2 hi _ _).1 (congrFun (congrArg Prod.fst e) α) k hk
  · exact congrFun (congrArg Prod.snd e) ⟨(α, k), hk⟩

theorem convex_measure_le_lem_1380 {B : WittSubspaceNs122} {x wittSubspaceDef_1026 : W.M.F} (hxc : ConvexMeasureConeNs14 wittSubspaceDef_1026 ∧ B.ArtinGaloisNs2186 wittSubspaceDef_1026) (hx : B.ArtinGaloisNs2186 x) {ϱ : ℝ≥0}
    (h : x ⊞₂ wittSubspaceDef_1026 = ϱ • B.top W) : FilteredRingGrading.ConvexMeasureShiftNs x (wittSubspaceDef_1026 ⊞₂ ϱ • B.mvpoly_poly_eq_lem_14 W) ∧ ConvexMeasureConeNs14 (wittSubspaceDef_1026 ⊞₂ ϱ • B.mvpoly_poly_eq_lem_14 W) ∧
      B.ArtinGaloisNs2186 (wittSubspaceDef_1026 ⊞₂ ϱ • B.mvpoly_poly_eq_lem_14 W) ∧
      ∀ u, B.ArtinGaloisNs2186 u → ϱ * tensorLiouvilleDef_126 u (B.top W) ≤ tensorLiouvilleDef_126 u x + tensorLiouvilleDef_126 u wittSubspaceDef_1026 → FilteredRingGrading.WittSubspacePointsNs4 x (wittSubspaceDef_1026 ⊞₂ ϱ • B.mvpoly_poly_eq_lem_14 W) u := by
  have matrix_linear_eq_lem_3368 : ϱ • B.mvpoly_poly_eq_lem_14 W ⊞₂ ϱ • B.top W = 0 := convex_measure_eq_zero_lem_706 ((convex_measure_eq_lem_5090 _ _).trans B.matrix_linear_eq_lem_3368) ϱ
  have par : ∀ u : W.M.F, B.ArtinGaloisNs2186 u → CoreArithmeticNs3666.ConvexMeasureNs1122 (ϱ • B.mvpoly_poly_eq_lem_14 W) (ϱ • B.top W) u := fun u hu =>
    (CoreArithmeticNs3666.ConvexMeasureNs1122.symm ((B.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 u).1 (WittSubspaceNs122.convex_measure_eq_lem_4804 hu))).abs_eq_lem_10 ϱ
  have matrix_linear_eq_zero_lem_88 : FilteredRingGrading.ConvexMeasureShiftNs x (wittSubspaceDef_1026 ⊞₂ ϱ • B.mvpoly_poly_eq_lem_14 W) := by
    rw [FilteredRingGrading.ConvexMeasureShiftNs, ← CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_eq_lem_18 matrix_linear_eq_lem_3368 (par x hx) (par wittSubspaceDef_1026 hxc.2), h, convex_measure_eq_lem_5090]
    exact matrix_linear_eq_lem_3368
  refine ⟨matrix_linear_eq_zero_lem_88, (convex_measure_prop_lem_938 B.matrix_linear_eq_lem_3368 ⟨B.coreArithmeticDef_824.1, B.matrix_linear_eq_lem_3086.1.convex_measure_eq_lem_4508⟩ ⟨B.coreArithmeticDef_824.2, B.matrix_linear_eq_lem_3086.2.convex_measure_eq_lem_4508⟩ hxc.1
    (WittSubspaceNs122.convex_measure_eq_lem_4804 hxc.2) ϱ).2, (closed_abs_eq_lem_8 B).1.box _ hxc.2 _ ((closed_abs_eq_lem_8 B).1.smul _ _ B.matrix_linear_eq_lem_3086.2), fun u hu e => ?_⟩
  have h₁ := convex_measure_le_lem_3684 u x wittSubspaceDef_1026
  have h₂ : tensorLiouvilleDef_126 u (ϱ • B.mvpoly_poly_eq_lem_14 W) + tensorLiouvilleDef_126 u (ϱ • B.top W) = 0 := par u hu
  rw [h] at h₁
  rw [matrix_linear_eq_zero_lem_88.polynomial_rings_iff_lem_330, CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_le_lem_3684 matrix_linear_eq_lem_3368 (par wittSubspaceDef_1026 hxc.2) (par u hu)]
  rw [convex_measure_eq_lem_5064 _ u (B.top W)] at h₁ h₂
  linarith

theorem convex_measure_exists_lem_414 (hE : MatrixLinearNs1134 fun ω α => E α ω) {B : WittSubspaceNs122} (hB : B.Is fun ω α => E α ω) :
    ∃ h_step_hyp_16826, FilteredRingGrading.ConvexMeasureShiftNs (zmodDef_30 W n E) h_step_hyp_16826 ∧ (ConvexMeasureConeNs14 (zmodDef_30 W n E) ∧ B.ArtinGaloisNs2186 (zmodDef_30 W n E)) ∧
      (ConvexMeasureConeNs14 h_step_hyp_16826 ∧ B.ArtinGaloisNs2186 h_step_hyp_16826) ∧ (∀ y, B.MatrixLinearNs2764 W y → FilteredRingGrading.WittSubspacePointsNs4 (zmodDef_30 W n E) h_step_hyp_16826 y) ∧
      ∀ i < n, ∀ y, ConvexMeasureConeNs2 (fun ω α => zmodZmodDef_58 p i (E α ω)) y → FilteredRingGrading.WittSubspacePointsNs4 (zmodDef_30 W n E) h_step_hyp_16826 y := by
  obtain ⟨D⟩ := convex_measure_eq_lem_3700 (W := W)
  obtain ⟨𝒦, h⟩ := convex_measure_exists_lem_508 D hE
  have le : ∀ i ∈ Finset.range n, i ≤ n := fun i hi => (Finset.mem_range.1 hi).le
  have on : ∀ x ∈ 𝒦, ConvexMeasureConeNs14 x ∧ B.ArtinGaloisNs2186 x := fun x hx => ⟨h.coreArithmeticDef_824 x hx, (h.fix x hx).on hB.ge⟩
  have high : (core_arithmetic_prop_lem_1546 (Finset.range n) fun i => IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLePred12 i E)) ∈ 𝒦 := h.flat.core_arithmetic_mem_lem_430 fun i _ => h.high i
  have sum : zmodDef_30 W n E ⊞₂ (core_arithmetic_prop_lem_1546 (Finset.range n) fun i => IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLePred12 i E)) = (n : ℝ≥0) • B.top W := by
    rw [convex_measure_eq_lem_4892 hE, ← h.flat.convex_measure_eq_lem_5844 (fun i hi => h.low (le i hi)) fun i _ => h.high i,
      convex_measure_eq_lem_5068 fun i hi => (convex_measure_eq_zero_lem_1022 (convex_measure_le_lem_2128 hE (le i hi))).1.symm.trans (abs_eq_lem_180 (le i hi)),
      card_eq_lem_654, Finset.card_range, hB.top]
  obtain ⟨matrix_linear_eq_lem_3368, coreArithmeticDef_824, val_fld_6358, polynomial_rings_prop_lem_2038⟩ := convex_measure_le_lem_1380 (on _ high) (on _ h.mvpolyPolyDef_418).2 sum
  refine ⟨_, matrix_linear_eq_lem_3368, on _ h.mvpolyPolyDef_418, ⟨coreArithmeticDef_824, val_fld_6358⟩, fun y hy => (convex_measure_eq_zero_lem_976 matrix_linear_eq_lem_3368 (on _ h.mvpolyPolyDef_418) ⟨coreArithmeticDef_824, val_fld_6358⟩ hy).1, fun i hi y hy => ?_⟩
  refine polynomial_rings_prop_lem_2038 y ((hy.mono fun ω ω' e => funext fun α => congrArg _ (congrFun e α)).on hB.ge) ?_
  have artin_galois_eq_lem_548 : ∀ k ∈ Finset.range n, tensorLiouvilleDef_126 y (B.top W) = tensorLiouvilleDef_126 y (IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLePred k E)) + tensorLiouvilleDef_126 y (IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLePred12 k E)) := by
    intro k hk
    have ind := convex_measure_le_lem_2128 hE (le k hk)
    rw [hB.top, ← abs_eq_lem_180 (le k hk)]
    rcases lt_or_ge i k with hik | hik
    · obtain ⟨e₁, e₂⟩ := convex_measure_eq_zero_lem_106 ind (hy.mono fun ω ω' e => funext fun α =>
        (convex_measure_iff_of_zmod_lem_2 (le k hk) _ _).1 (congrFun e α) i hik)
      rw [e₁, e₂, add_zero]
    · obtain ⟨e₁, e₂⟩ := convex_measure_eq_zero_lem_106 ind.symm (hy.mono fun ω ω' e => funext fun α => congrFun e ⟨(α, ⟨i, hi⟩), hik⟩)
      rw [e₂, zero_add, ← e₁]
      exact congrArg _ (convex_measure_eq_lem_5488 (fun _ _ e => congrArg Prod.swap e) fun _ _ e => congrArg Prod.swap e)
  rw [convex_measure_eq_lem_4892 hE]
  refine le_trans (le_of_eq ?_) (add_le_add (abs_sum_le_lem_160 y _ _) (abs_sum_le_lem_160 y _ _))
  rw [← Finset.sum_add_distrib, ← Finset.sum_congr rfl artin_galois_eq_lem_548]
  simp

end PlacedTensorLiouville.MatrixLinearNs370
