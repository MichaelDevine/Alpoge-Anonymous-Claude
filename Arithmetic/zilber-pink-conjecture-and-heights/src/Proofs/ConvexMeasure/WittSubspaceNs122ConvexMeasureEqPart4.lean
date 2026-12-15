module

public import Proofs.ConvexMeasure.MatrixLinearNs370Zmod30Part3

import Proofs.ConvexMeasure.WittSubspaceNs122ConvexMeasureEqPart3

import Proofs.ConvexMeasure.MatrixLinearExpansionNsConvexMeasureEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122
export _root_.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122 (IsConvexMeasureLePred136)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Eqv
export _root_.PlacedTensorLiouville.MatrixLinearNs370.Eqv (polynomial_rings_exists_lem)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Eqv
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs14
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs14 (smul)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs14
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Le
export _root_.PlacedTensorLiouville.MatrixLinearNs370.Le (smul)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Le
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (convex_measure_eq_zero_lem_976 abs_sum_le_lem_160 exp_le_of_measurable_lem convex_measure_eq_lem_2370 absDef_484 convex_measure_eq_lem_4194)
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (convex_measure_eq_lem_5218 convex_measure_le_of_closed_lem up)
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

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p}

variable [W.IsDense] {D : ConvexMeasureNs90 W} {η l : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem convex_measure_eq_of_matrix_zmod_lem_4 {n : ℕ} {E : σ → towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 fun ω α => E α ω)
    (g : Matrix σ σ (ZMod (p ^ n))) (hg : IsUnit g) : zmodDef_30 W n (fun α => matrix_linear_prop_of_mvpoly_poly_lem_16 (g α) E) = zmodDef_30 W n E ∧
      zmodDef_30 W n E = core_arithmetic_prop_lem_1546 (Finset.range n) fun i => IsMvpolyPolyIdealEqZeroPred12 W fun ω α => zmodZmodDef p i (E α ω) :=
  ⟨ConvexMeasureFramesNs2.mvpolyPolyDef_418 (convex_measure_eq_of_matrix_zmod_lem E hg) hE, convex_measure_eq_lem_4892 hE⟩

private theorem convex_measure_eq_lem_992 {Γ Δ Θ : Type} {A : towerBound → Γ} {C : towerBound → Δ} {J : towerBound → Θ}
    (hind : Indep A C) (hsplit : IsMvpolyPolyIdealEqZeroPred12 W A ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W C = IsMvpolyPolyIdealEqZeroPred12 W J) {y : W.M.F} (hy : ConvexMeasureConeNs2 A y ∨ ConvexMeasureConeNs2 C y) :
    tensorLiouvilleDef_126 y (IsMvpolyPolyIdealEqZeroPred12 W J) = tensorLiouvilleDef_126 y (IsMvpolyPolyIdealEqZeroPred12 W A) + tensorLiouvilleDef_126 y (IsMvpolyPolyIdealEqZeroPred12 W C) := by
  rw [← hsplit, ← (convex_measure_eq_zero_lem_1022 hind).1]
  rcases hy with hy | hy
  · rw [(convex_measure_eq_zero_lem_106 hind hy).1, (convex_measure_eq_zero_lem_106 hind hy).2, add_zero]
  · rw [(convex_measure_eq_zero_lem_1022 hind).1, convex_measure_eq_lem_5090, ← (convex_measure_eq_zero_lem_1022 hind.symm).1, (convex_measure_eq_zero_lem_106 hind.symm hy).1,
      (convex_measure_eq_zero_lem_106 hind.symm hy).2, zero_add]

theorem convex_measure_exists_of_zmod_lem_10 {n : ℕ} {E : σ → towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 fun ω α => E α ω) {B : WittSubspaceNs122}
    (hB : B.Is fun ω α => E α ω) : ∃ h_step_hyp_16826, FilteredRingGrading.ConvexMeasureShiftNs (zmodDef_30 W n E) h_step_hyp_16826 ∧
        (ConvexMeasureConeNs14 (zmodDef_30 W n E) ∧ B.ArtinGaloisNs2186 (zmodDef_30 W n E)) ∧
      (ConvexMeasureConeNs14 h_step_hyp_16826 ∧ B.ArtinGaloisNs2186 h_step_hyp_16826) ∧ (∀ y, B.MatrixLinearNs2764 W y → FilteredRingGrading.WittSubspacePointsNs4 (zmodDef_30 W n E) h_step_hyp_16826 y) ∧
      ∀ i < n, ∀ y, ConvexMeasureConeNs2 (fun ω α => zmodZmodDef_58 p i (E α ω)) y → FilteredRingGrading.WittSubspacePointsNs4 (zmodDef_30 W n E) h_step_hyp_16826 y := by
  obtain ⟨D⟩ := convex_measure_eq_lem_3700 (W := W)
  obtain ⟨𝒦, hK'⟩ := convex_measure_exists_lem_508 D hE
  have hK := hK'.flat
  have hKN : ∀ x ∈ 𝒦, ConvexMeasureConeNs14 x ∧ ConvexMeasureConeNs2 (fun ω α => E α ω) x := fun x hx => ⟨hK'.coreArithmeticDef_824 x hx, hK'.fix x hx⟩
  have h_eq_hyp_3536 := convex_measure_eq_lem_4892 (W := W) hE
  have hind : ∀ k ≤ n, Indep (IsZmodZmodLePred k E) (IsZmodZmodLePred12 k E) := fun k hk => convex_measure_le_lem_2128 hE hk
  have hsplit : ∀ k ≤ n, IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLePred k E) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLePred12 k E) = IsMvpolyPolyIdealEqZeroPred12 W fun ω α => E α ω :=
      fun k hk => by
    rw [← abs_eq_lem_180 hk, (convex_measure_eq_zero_lem_1022 (hind k hk)).1]
  have matrix_eq_zero_lem_168 : (IsMvpolyPolyIdealEqZeroPred12 W fun ω α => E α ω) ∈ 𝒦 := by
    rw [← hsplit 0 (Nat.zero_le _)]; exact hK.box _ (hK'.low (Nat.zero_le _)) _ (hK'.high 0)
  have hlo : ∀ k ∈ Finset.range n, IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLePred k E) ∈ 𝒦 := fun k hk => hK'.low
      (Finset.mem_range.1 hk).le
  have hhi : ∀ k ∈ Finset.range n, IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLePred12 k E) ∈ 𝒦 := fun k _ => hK'.high k
  have hx : zmodDef_30 W n E ∈ 𝒦 := h_eq_hyp_3536 ▸ hK.core_arithmetic_mem_lem_430 hlo
  have hxc : (core_arithmetic_prop_lem_1546 (Finset.range n) fun k => IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLePred12 k E)) ∈ 𝒦 := hK.core_arithmetic_mem_lem_430 hhi
  have hon : ∀ z ∈ 𝒦, B.ArtinGaloisNs2186 z := fun z hz => ConvexMeasureConeNs2.on (hKN z hz).2 (le_of_eq hB.symm)
  have htop : WittSubspaceNs122.top W B = IsMvpolyPolyIdealEqZeroPred12 W fun ω α => E α ω := WittSubspaceNs122.Is.top hB
  have hsum : zmodDef_30 W n E ⊞₂ (core_arithmetic_prop_lem_1546 (Finset.range n) fun k => IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLePred12 k E)) = (n : NNReal) •
      WittSubspaceNs122.top W B := by
    rw [htop]
    refine hK.ext (hK.box _ hx _ hxc) (hK.smul _ _ matrix_eq_zero_lem_168) fun z hz => ?_
    rw [hK.add _ hx _ hxc _ hz, h_eq_hyp_3536, hK.abs_sum_le_lem_160 hz hlo, hK.abs_sum_le_lem_160 hz hhi,
      ← Finset.sum_add_distrib, convex_measure_eq_lem_5064,
      Finset.sum_congr rfl fun k hk => (hK.add _ (hlo k hk) _ (hhi k hk) _ hz).symm]
    rw [Finset.sum_congr rfl fun k hk => by rw [hsplit k (Finset.mem_range.1 hk).le]]
    simp
  obtain ⟨h_eq_hyp_3362, hN', h_step_hyp_62040, h_witt_le_hyp⟩ := convex_measure_le_lem_1380 ⟨(hKN _ hxc).1, hon _ hxc⟩ (hon _ hx) hsum
  refine ⟨_, h_eq_hyp_3362, ⟨(hKN _ hx).1, hon _ hx⟩, ⟨hN', h_step_hyp_62040⟩,
    fun y hy => (convex_measure_eq_zero_lem_976 h_eq_hyp_3362 ⟨(hKN _ hx).1, hon _ hx⟩ ⟨hN', h_step_hyp_62040⟩ hy).1, fun i hi y hy => ?_⟩
  have h_sum_hyp_236 : IsConvexMeasureEqPred184 (fun ω α => zmodZmodDef_58 p i (E α ω)) fun ω α => E α ω := fun ω ω' e => by
    funext α; exact congrArg (zmodZmodDef_58 p i) (congrFun e α)
  have h_step_hyp_20758 : B.ArtinGaloisNs2186 y := ConvexMeasureConeNs2.on hy (by unfold WittSubspaceNs122.IsConvexMeasureLePred136; rw [← hB]; exact convex_measure_le_lem_230 h_sum_hyp_236)
  refine h_witt_le_hyp y h_step_hyp_20758 ?_
  have heq : ∀ k ∈ Finset.range n, tensorLiouvilleDef_126 y (WittSubspaceNs122.top W B) = tensorLiouvilleDef_126 y (IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLePred k E)) + tensorLiouvilleDef_126 y
      (IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLePred12 k E)) :=
    fun k hk => by
      have matrix_linear_eq_lem_14132 := (Finset.mem_range.1 hk).le
      rw [htop]
      refine convex_measure_eq_lem_992 (hind k matrix_linear_eq_lem_14132) (hsplit k matrix_linear_eq_lem_14132) ?_
      by_cases hik : k ≤ i
      · exact .inr (ConvexMeasureConeNs2.mono hy fun ω ω' e => funext fun α => congrFun e ⟨(α, ⟨i, hi⟩), hik⟩)
      · refine .inl (ConvexMeasureConeNs2.mono hy fun ω ω' e => funext fun α => ?_)
        rw [← zmod_eq_lem_558 (not_le.1 hik) matrix_linear_eq_lem_14132, show zmodZmodDef p k (E α ω) = _ from congrFun e α,
          zmod_eq_lem_558 (not_le.1 hik) matrix_linear_eq_lem_14132]
  have h1 := abs_sum_le_lem_160 y (Finset.range n) fun k => IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLePred k E)
  have h2 := abs_sum_le_lem_160 y (Finset.range n) fun k => IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLePred12 k E)
  rw [h_eq_hyp_3536]
  calc ((n : NNReal) : ℝ) * tensorLiouvilleDef_126 y (WittSubspaceNs122.top W B)
      = ∑ k ∈ Finset.range n, (tensorLiouvilleDef_126 y (IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLePred k E)) + tensorLiouvilleDef_126 y (IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLePred12 k E))) := by
        rw [← Finset.sum_congr rfl heq]; simp
    _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add h1 h2

theorem artin_galois_eq_lem_7100 {n : ℕ} {E : σ → towerBound → ZMod (p ^ (n + 1))} (hE : MatrixLinearNs1134 fun ω α => E α ω)
    (g : Matrix σ σ (ZMod (p ^ (n + 1)))) (hg : IsUnit g) (γ : σ → ℕ → ℝ → ℝ≥0)
        (hγ : ∀ α i, ConvexMeasureNs1140 p (γ α i))
    (x : σ → W.M.F) (hx : ∀ α, ConvexMeasureConeNs2 (matrix_linear_prop_of_mvpoly_poly_lem_16 (g α) E) (x α))
    (h : ∀ α, MatrixLinearExpansionNs (matrixDerivDef_4 W (n + 1) (matrix_linear_prop_of_mvpoly_poly_lem_16 (g α) E)) (x α) (convexMeasureDef_818 D (n + 1) (γ α) (matrix_linear_prop_of_mvpoly_poly_lem_16 (g α) E)))
        (hp : 3 ≤ p) :
    MatrixLinearExpansionNs (zmodDef_30 W (n + 1) E) (core_arithmetic_prop_lem_1546 Finset.univ x) (core_arithmetic_prop_lem_1546 Finset.univ fun α =>
      core_arithmetic_prop_lem_1546 (Finset.range (n + 1)) fun i => D.zmod_eq_of_measurable_lem_2 (γ α i) (zmodZmodDef_18 i (g α) E)) := by
  have key := convex_measure_eq_of_matrix_zmod_lem_12 (D := D) hE hg hγ hx h hp
  convert key using 2
  funext α
  rw [convexMeasureDef_818]
  exact convex_measure_eq_lem_5068 fun i hi => by rw [convex_measure_eq_of_zmod_lem_206 _ _ (Finset.mem_range.1 hi)]

theorem convex_measure_iff_of_zmod_lem_4 {n : ℕ} {E : σ → towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 fun ω α => E α ω)
    {τ : Type} [Fintype τ] (i : τ ↪ σ)
    {x y : W.M.F} (hx : ConvexMeasureConeNs2 (fun ω β => E (i β) ω) x) (hy : ConvexMeasureConeNs2 (fun ω β => E (i β) ω) y) :
    MatrixLinearExpansionNs (zmodDef_30 W n E) x y ↔ MatrixLinearExpansionNs (zmodDef_30 W n (E ∘ i)) x y := by
  show convexMeasureDef_746 _ x y = 0 ↔ convexMeasureDef_746 _ x y = 0
  rw [convex_measure_eq_of_zmod_lem_624 hE i hx hy]

theorem card_integral_le_of_zmod_lem (h : ConvexMeasureNs1122 p η l) {j : ℕ} {ϱ : ℝ≥0} {γ} (hγ : ConvexMeasureNs1140 p γ)
    {q y : ConvexMeasureNs1340 W (j + 1)} (hq : Eqv q)
    (hy : Eqv y) (euclid_norm_eq_lem_8 : ∀ L, MatrixLinearNs1134 L → MatrixLinearExpansionNs (matrixDerivDef_4 W (j + 1) L) (q L) (matrix_linear_le_lem_12 D η l j ϱ γ L))
    (ny : ∀ L, MatrixLinearNs1134 L → MatrixLinearExpansionNs (matrixDerivDef_4 W (j + 1) L) (y L) (matrix_linear_le_lem_12 D η l j ϱ 0 L))
        {E₁ E₂ : towerBound → ZMod (p ^ (j + 1))}
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (C : Finset (OnePoint (ZMod p))) (s) :
    norm_integral_eq_of_measurable_lem (zmodDef_6 p C (convexMeasureDef_462 q y E₁ E₂) s) ^ 2 ≤
      2 * (C.card * ϱ) ^ 2 * (j * absDef_16 η) + ∫ μ, (integrable_lin_indep_eq_zero_of_zmod_lem C).choose μ (γ μ) ∂zmodDef_38 p ∧
    (2 * (C.card * ϱ) ^ 2 * (j * absDef_16 η) + ∫ μ, (integrable_lin_indep_eq_zero_of_zmod_lem C).choose μ (γ μ) ∂zmodDef_38 p ≤
        norm_integral_eq_of_measurable_lem (zmodDef_6 p C (convexMeasureDef_462 q y E₁ E₂) s) ^ 2 → 3 ≤ C.card → s ∉ C →
      MatrixLinearExpansionNs (zmodDef_30 W (j + 1) ![E₁, E₂]) (zmodDef_6 p C (convexMeasureDef_462 q y E₁ E₂) s)
        (((C.card : ℝ≥0) * ϱ) • zmodZmodDef_196 D η l j E₁ E₂ ⊞₂ zmodDef_230 D η l j γ C E₁ E₂ s) ∧
      ∀ t : ℝ≥0, ConvexMeasureConeNs14 (zmodDef_6 p C (convexMeasureDef_462 q y E₁ E₂) s ⊞₂ t • zmodDef_30 W (j + 1) ![E₁, E₂])) :=
  card_integral_le_of_zmod_lem_2 hE h hγ hq hy euclid_norm_eq_lem_8 ny C s

private theorem convex_measure_eq_lem_3598 {x y : W.M.F} (h : norm_integral_eq_of_measurable_lem x ≤ norm_integral_eq_of_measurable_lem y)
    (h' : norm_integral_eq_of_measurable_lem y ^ 2 ≤ tensorLiouvilleDef_126 x y) : x = y := by
  have hx : 0 ≤ norm_integral_eq_of_measurable_lem x := dist_nonneg
  have hd : dist x y ^ 2 ≤ 0 := by simp only [tensorLiouvilleDef_126] at h'; nlinarith
  exact dist_le_zero.mp (by nlinarith [dist_nonneg (x := x) (y := y)])

private theorem zmod_le_lem_24 {j : ℕ} {G : ConvexMeasureNs1340 W j} (hG : Eqv G) (t : ℝ≥0) : Eqv fun L => t • G L :=
  fun g L hL => by rw [smul_comm, hG g L hL]

theorem CoreArithmeticNs3170.convex_measure_eq_of_zmod_lem_534 (h : ConvexMeasureNs1122 p η l) {j : ℕ} {G : ConvexMeasureNs1340 W j} (hG : CoreArithmeticNs3170 D η l j G)
    {c ϱ : ℝ≥0} (h_lt_hyp_82 : c ≤ ϱ)
    {E : towerBound → ZMod (p ^ j)} (hE : MatrixLinearNs1134 E) : exp_le_of_measurable_lem W c (fun E => ϱ • G E) E = c • G E := by
  obtain ⟨E', h_exp_le_hyp_114, hI⟩ := sum_eq_zero_of_submodule_card_lem (ZMod (p ^ j)) hE.1
  have hP : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E') := convex_measure_iff_lem_102.mpr ⟨hE, h_exp_le_hyp_114, hI.symm⟩
  rw [convex_measure_eq_lem_2370 (zmod_le_lem_24 hG.convex_measure_eq_lem_1910.eqv ϱ) c hP]
  obtain ⟨-, -, hI⟩ := convex_measure_iff_lem_102.mp hP
  have hK := closed_abs_eq_lem_2 (X := W.M.F) E
  have hpr := convex_measure_le_of_closed_lem hK.1 hK.2 (ϱ • G E' ⊞₂ c • IsMvpolyPolyIdealEqZeroPred12 W fun ω => E ω + E' ω)
  cases j with
  | zero =>
    have hz : ∀ {L : towerBound → ZMod (p ^ 0)}, MatrixLinearNs1134 L → G L = 0 := fun hL => by
      have h := CoreArithmeticNs3170.finrank_abs_zmod_eq_lem h hG hL
      rw [Nat.cast_zero, zero_mul] at h
      exact dist_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h)
    have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.mpr (pow_zero p)
    have hA : (fun ω => E ω + E' ω) = fun _ => (0 : ZMod (p ^ 0)) := funext fun _ =>
        Subsingleton.elim _ _
    rw [hA, convex_measure_eq_zero_lem_312, hz hE, hz h_exp_le_hyp_114, CoreArithmeticNs3666.convex_measure_eq_zero_lem_2, CoreArithmeticNs3666.convex_measure_eq_zero_lem_2, convex_measure_eq_lem_2852]
    have h2 := (convex_measure_le_of_closed_lem hK.1 hK.2 0).2.1
    rw [convex_measure_eq_zero_lem_578] at h2
    exact dist_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2.symm)
  | succ n =>
  set A : towerBound → ZMod (p ^ (n + 1)) := fun ω => E ω + E' ω with hA
  have h_step_hyp_7626 : Indep A E := (Indep.wittSubspaceDef_454 h_exp_le_hyp_114 hI.symm fun a => Equiv.addLeft a).2
  have h_lt_hyp_522 : Indep A E' := (Indep.wittSubspaceDef_454 hE hI fun a => Equiv.addRight a).2
  have h_mem_hyp_3324 : MatrixLinearNs1134 A := (Indep.wittSubspaceDef_454 hE hI fun a => Equiv.addRight a).1
  have hfix : ∀ {Γ : Type} (Z : towerBound → Γ), _ := fun {Γ} Z => (closed_abs_eq_lem_2 (X := W.M.F) Z).1
  have h_step_hyp_32442 : ∀ {L : towerBound → ZMod (p ^ (n + 1))}, MatrixLinearNs1134 L → ConvexMeasureConeNs2 L (G L) := fun hL =>
      Eqv.polynomial_rings_exists_lem hG.convex_measure_eq_lem_1910.eqv hL
  have h_log_le_hyp_542 : ∀ {L : towerBound → ZMod (p ^ (n + 1))}, MatrixLinearNs1134 L → ConvexMeasureConeNs14 (G L) := fun hL => hG.convex_measure_eq_lem_1910.coreArithmeticDef_824 _ hL
  have h_mem_hyp_3406 : ConvexMeasureConeNs2 A (c • IsMvpolyPolyIdealEqZeroPred12 W A) := (hfix A).smul c _ (convex_measure_eq_lem_6708 h_mem_hyp_3324.1)
  have hu : ConvexMeasureConeNs2 E (c • G E) := (hfix E).smul c _ (h_step_hyp_32442 hE)
  set z := ϱ • G E' ⊞₂ c • IsMvpolyPolyIdealEqZeroPred12 W A with hz
  show proj {y | ConvexMeasureConeNs2 E y} z = c • G E
  set m := proj {y : W.M.F | ConvexMeasureConeNs2 E y} z
  have hnm : norm_integral_eq_of_measurable_lem m ^ 2 ≤ norm_integral_eq_of_measurable_lem (c • G E) * norm_integral_eq_of_measurable_lem m := by
    rw [← hpr.2.1, hz, convex_measure_eq_lem_5090]; exact CoreArithmeticNs3170.convex_measure_le_lem_4298 hP h hG h_lt_hyp_82 hpr.1
  have h1 : norm_integral_eq_of_measurable_lem m ≤ norm_integral_eq_of_measurable_lem (c • G E) := by
    by_contra hlt
    have h0 : 0 ≤ norm_integral_eq_of_measurable_lem (c • G E) := dist_nonneg
    nlinarith [mul_lt_mul_of_pos_right (not_le.1 hlt) (h0.trans_lt (not_le.1 hlt))]
  have hX : ϱ • G E' = (ϱ - c) • G E' ⊞₂ c • G E' := by rw [convex_measure_mem_lem_142, tsub_add_cancel_of_le h_lt_hyp_82]
  have h_step_hyp_39138 : ConvexMeasureConeNs14 ((ϱ - c) • G E' ⊞₂ c • G E') := by rw [← hX]; exact ConvexMeasureConeNs14.smul (h_log_le_hyp_542 h_exp_le_hyp_114) ϱ
  have h_eq_hyp_7968 := (convex_measure_eq_lem_7626 h_lt_hyp_522.symm (ConvexMeasureConeNs14.smul (h_log_le_hyp_542 h_exp_le_hyp_114) (ϱ - c)) (ConvexMeasureConeNs14.smul (h_log_le_hyp_542 h_exp_le_hyp_114) c) h_step_hyp_39138
    ((hfix E').smul _ _ (h_step_hyp_32442 h_exp_le_hyp_114)) ((hfix E').smul _ _ (h_step_hyp_32442 h_exp_le_hyp_114)) (hfix A).zero h_mem_hyp_3406).2.2
  rw [convex_measure_eq_lem_2852, convex_measure_eq_lem_5090 0, convex_measure_eq_lem_2852] at h_eq_hyp_7968
  have hneg : (fun ω => E ω + -A ω) = fun ω =>
      (((-1 : (ZMod (p ^ (n + 1)))ˣ) : ZMod (p ^ (n + 1))) * E' ω) := by
    funext ω; simp only [hA, Units.val_neg, Units.val_one]; ring
  have hshift := convex_measure_eq_lem_4232 (zmod_le_lem_24 hG.convex_measure_eq_lem_1910.eqv c) (Le.smul (CoreArithmeticNs3170.abs_eq_lem_1510 h hG) c) hE
      h_step_hyp_7626.symm fun a => -a
  beta_reduce at hshift
  rw [hneg, hG.unit _ E' h_exp_le_hyp_114] at hshift
  have hzeq : z = (ϱ - c) • G E' ⊞₂ (c • G E ⊞₂ c • IsMvpolyPolyIdealEqZeroPred12 W A) := by rw [hz, hX, ← h_eq_hyp_7968, hshift]
  have h_step_hyp_6626 : tensorLiouvilleDef_126 (c • G E) ((ϱ - c) • G E') = 0 := convex_measure_eq_zero_lem_192 hI (ConvexMeasureConeNs14.smul (h_log_le_hyp_542 hE) c) hu
      ((hfix E').smul _ _ (h_step_hyp_32442 h_exp_le_hyp_114))
  have h_step_hyp_2356 : tensorLiouvilleDef_126 (c • G E) (c • IsMvpolyPolyIdealEqZeroPred12 W A) = 0 := convex_measure_eq_zero_lem_192 h_step_hyp_7626.symm (ConvexMeasureConeNs14.smul (h_log_le_hyp_542 hE) c) hu h_mem_hyp_3406
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : norm_integral_eq_of_measurable_lem (c • G E) ^ 2 ≤ tensorLiouvilleDef_126 (c • G E) z := by
    rw [hzeq]
    have e1 := convex_measure_le_lem_3684 (c • G E) ((ϱ - c) • G E') (c • G E ⊞₂ c • IsMvpolyPolyIdealEqZeroPred12 W A)
    have e2 := convex_measure_le_lem_3684 (c • G E) (c • G E) (c • IsMvpolyPolyIdealEqZeroPred12 W A)
    have matrix_linear_eq_lem_9940 := convex_measure_eq_zero_lem_266 (c • G E)
    linarith
  exact convex_measure_eq_lem_3598 h1 ((polynomial_rings_le_of_mvpoly_poly_lem_152.trans_eq (convex_measure_eq_lem_500 _ _)).trans (hpr.2.2.1 _ hu))

theorem CoreArithmeticNs3170.convex_measure_eq_of_zmod_lem_64 (h : ConvexMeasureNs1122 p η l) {j : ℕ} {G : ConvexMeasureNs1340 W j} (hG : CoreArithmeticNs3170 D η l j G)
    {c ϱ : ℝ≥0} (h_lt_hyp_82 : c ≤ ϱ)
    {E : towerBound → ZMod (p ^ (j + 1))} {E' : towerBound → ZMod (p ^ j)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) :
    absDef_484 E (c • IsMvpolyPolyIdealEqZeroPred12 W (fun ω => E ω + up p j (E' ω)) ⊞₂ ϱ • G E') = c • convexMeasureDef_394 G E := by
  obtain ⟨h_step_hyp_23638, h_step_hyp_29610, hI⟩ := convex_measure_iff_lem_102.1 hE
  have hS : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p 0 ∘ E) (zmodZmodDef_138 p j ∘ E)) :=
    h_step_hyp_23638.comp (convex_measure_eq_lem_4216 (Equiv.ofBijective _ (zmod_exists_of_bij_lem j)))
  obtain ⟨v₀, v₁, h_ne_hyp_432⟩ := convex_measure_iff_lem_102.1 hS
  have matrixLinearDef_962 : IsConvexMeasureEqPred184 E (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p 0 ∘ E) (zmodZmodDef_138 p j ∘ E)) := fun _ _ e => (zmod_exists_of_bij_lem j).1 e
  have IsProdLePred14 : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p 0 ∘ E) (zmodZmodDef_138 p j ∘ E)) E := fun _ _ e => by simp [e]
  have iA : Indep (zmodZmodDef_58 p 0 ∘ E) (mvpoly_poly_eq_lem_28 E' (zmodZmodDef_138 p j ∘ E)) :=
    ((hI.symm.mono (fun _ _ e => e) IsProdLePred14).convex_measure_eq_lem_18 h_ne_hyp_432).2
  have abs_mem_lem_250 : Indep (zmodZmodDef_138 p j ∘ E) E' := hI.mono (fun _ _ => congrArg _) fun _ _ e => e
  have hU := (abs_mem_lem_250.wittSubspaceDef_454 v₁ fun a => Equiv.addRight a).1
  change MatrixLinearNs1134 fun ω => (zmodZmodDef_138 p j ∘ E) ω + E' ω at hU
  have lo : IsConvexMeasureEqPred184 (fun ω => (zmodZmodDef_138 p j ∘ E) ω + E' ω) (mvpoly_poly_eq_lem_28 E' (zmodZmodDef_138 p j ∘ E)) := fun _ _ e =>
    congrArg (fun a => a.2 + a.1) e
  have hF : IsMvpolyPolyIdealEqZeroPred12 W (fun ω => E ω + up p j (E' ω)) = IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef_58 p 0 ∘ E) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W fun ω => (zmodZmodDef_138 p j ∘ E)
      ω + E' ω := by
    rw [← (convex_measure_eq_zero_lem_1022 (iA.mono (fun _ _ e => e) lo)).1]
    refine convex_measure_eq_lem_5488 (fun ω ω' e => (zmod_exists_of_bij_lem j).1 ?_) fun ω ω' e => ?_
    · simp only [matrix_linear_eq_of_zmod_lem_42]; exact e
    · have := congrArg (fun a => (zmodZmodDef_58 p 0 a, zmodZmodDef_138 p j a)) e
      simp only [matrix_linear_eq_of_zmod_lem_42] at this; exact this
  have MatrixLinearNs996 := (convex_measure_eq_lem_3042 (W := W) v₀.1).smul c
  have MatrixLinearNs766 := (closed_abs_eq_lem_2 _).1.smul c _ (convex_measure_eq_lem_6708 (W := W) v₀.1)
  have IsAnalyticExpNormExistsPred2 := (closed_abs_eq_lem_2 _).1.smul c _ ((convex_measure_eq_lem_6708 (W := W) hU.1).mono lo)
  have polynomialRingsDef_1016 := (closed_abs_eq_lem_2 (mvpoly_poly_eq_lem_28 E' (zmodZmodDef_138 p j ∘ E))).1.smul ϱ _
      ((hG.convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem h_step_hyp_29610).mono fun _ _ => congrArg Prod.fst)
  rw [hF, convex_measure_eq_lem_5054, ← (convex_measure_eq_lem_3186 iA MatrixLinearNs996 MatrixLinearNs766 IsAnalyticExpNormExistsPred2 polynomialRingsDef_1016).2, convex_measure_eq_lem_4194 matrixLinearDef_962 IsProdLePred14,
    convex_measure_eq_lem_5218 iA (fun _ _ => congrArg Prod.snd) MatrixLinearNs996 MatrixLinearNs766 ((closed_abs_eq_lem_2 _).1.box _ IsAnalyticExpNormExistsPred2 _ polynomialRingsDef_1016),
        convex_measure_eq_lem_5090 _ (ϱ • _),
    ← convex_measure_eq_lem_2370 (zmod_le_lem_24 hG.convex_measure_eq_lem_1910.eqv ϱ) c (convex_measure_iff_lem_102.2 ⟨v₁, h_step_hyp_29610, abs_mem_lem_250⟩), hG.convex_measure_eq_of_zmod_lem_534 h h_lt_hyp_82 v₁,
    convexMeasureDef_394, convex_measure_eq_lem_5054]

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
