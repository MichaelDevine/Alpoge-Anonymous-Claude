module

public import Proofs.MatrixLinear.MatrixLinearNs370ZmodEq400

import Proofs.CoreArithmetic.CoreArithmeticNs962ConvexMeasureEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122
export _root_.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122 (ArtinGaloisNs2186)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs962
export _root_.PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs962 (core_arithmetic_eq_of_sum_zmod_lem convex_measure_eq_lem_7684 core_arithmetic_mem_lem_646)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs962
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs372
export _root_.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs372 (convex_measure_eq_lem_5384)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs372
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs26
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs26 (polynomial_rings_prop_lem_2038)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs26
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (IsPolynomialRingsExistsPred102 convex_measure_eq_lem_2336 combinatorics_graph_eq_lem_2762)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs962
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370 _root_.PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs962

open CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ} {g g' : MatrixLinearNs806 p j} {d : ℕ} {β β' : ℕ →₀ ℝ}
    {u u' : W.M.F}

theorem core_arithmetic_iff_lem_982 : IsConvexMeasureEqPred d g β u ↔ IsConvexMeasureExistsPred38 p j u ∧
    CoreArithmeticNs3666.ConvexMeasureNs1122 (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d))) (convexMeasureDef_424 W (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d)) u ∧
    ∀ σ, CombinatoricsGraphNs130 (p ^ (j + 1)) (Finset.range d) σ → σ • (u ⊞₂ ConvexMeasureNs86 W convexMeasureDef_400 g β) = u ⊞₂ ConvexMeasureNs86
        W convexMeasureDef_400 g β := by
  have hFE : (WittSubspaceNs122.core_arithmetic_le_lem_6 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d)).top W = IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d)) := by
    rw [WittSubspaceNs122.convex_measure_eq_zero_of_disjoint_lem]; exact one_smul _ _
  unfold IsConvexMeasureEqPred
  rw [hFE, (disjoint_eq_lem_36 _).convex_measure_iff_lem_44]
  simp only [core_arithmetic_iff_lem_784]

theorem core_arithmetic_exists_lem_460 {τ : Type} {s : Finset τ} {z : τ → W.M.F} (h : ∀ i ∈ s, IsConvexMeasureExistsPred38 p j (z i)) :
    ∃ I, (∀ i ∈ s, ConvexMeasureConeNs26 I (z i)) ∧ ∀ l, val_iff_lem_8 (p ^ (j + 1)) (convexMeasureDef_400 l) ∉ I := by
  classical
  choose! I hI hO using h
  refine ⟨s.biUnion I, fun i hi => (hI i hi).mono (Finset.subset_biUnion_of_mem I hi),
      fun l hl => ?_⟩
  obtain ⟨i, hi, hl⟩ := Finset.mem_biUnion.1 hl
  exact hO i hi l hl

omit [Fact p.Prime] in
theorem supp_eventually_lem_6 (g : MatrixLinearNs806 p j) (β : ℕ →₀ ℝ) :
    ∀ᶠ d in atTop, MatrixLinearDigitsNs.ArtinGaloisNs846 g d ∧ β.support ⊆ Finset.range d := by
  refine (MatrixLinearDigitsNs.matrix_linear_eventually_lem_166 g).and ((eventually_ge_atTop (β.support.sup id + 1)).mono ?_)
  intro d hd l hl
  exact Finset.mem_range.2 (lt_of_le_of_lt (Finset.le_sup (f := id) hl) (Nat.lt_of_succ_le hd))

private theorem combinatorics_graph_eq_lem_630 (q d l : ℕ) : val_iff_lem_8 q (convexMeasureDef_470 l) ∉ IsZmodLePred12 q convexMeasureDef_400 d := fun hl => by
  obtain ⟨l', -, e⟩ := core_arithmetic_iff_lem_872.1 hl
  exact core_arithmetic_iff_lem_1036 l l' (core_arithmetic_iff_lem_1022.1 e).symm

theorem core_arithmetic_prop_of_supp_lem (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) (hβ : β.support ⊆ Finset.range d) (hg' : MatrixLinearDigitsNs.ArtinGaloisNs846 g' d)
    (hu : IsConvexMeasureEqPred d g β u) :
    IsConvexMeasureEqPred d (g' * g) β (rho _ convexMeasureDef_470 g' • u) := by
  have core_arithmetic_exists_lem_182 := polynomial_rings_le_lem_14 p j
  obtain ⟨⟨I, hI, hO⟩, hp, hs⟩ := core_arithmetic_iff_lem_982.1 hu
  have mvpoly_poly_tot_deg_exists_lem_18 := matrix_linear_eq_of_zmod_lem_96 convexMeasureDef_470 core_arithmetic_exists_lem_182 hg'
  have h_step_hyp_28452 : rho (p ^ (j + 1)) convexMeasureDef_400 g' • u = u := core_arithmetic_eq_lem_10082 hI hO g'
  have matrix_linear_eq_of_sum_lem_48 : rho (p ^ (j + 1)) convexMeasureDef_470 g' • ConvexMeasureNs86 W convexMeasureDef_400 (g' * g) β = ConvexMeasureNs86 W convexMeasureDef_400 (g' * g) β := by
    rw [← supp_subset_lem_52]
    exact core_arithmetic_eq_lem_10082 ((core_arithmetic_prop_of_supp_lem_2 hg hβ).renaming (matrix_linear_eq_of_zmod_lem_96 convexMeasureDef_400 core_arithmetic_exists_lem_182 hg'))
        (combinatorics_graph_eq_lem_630 _ d) g'
  have key : rho (p ^ (j + 1)) convexMeasureDef_470 g' • u ⊞₂ ConvexMeasureNs86 W convexMeasureDef_400 (g' * g) β =
      (rho (p ^ (j + 1)) convexMeasureDef_470 g' * rho (p ^ (j + 1)) convexMeasureDef_400 g') • (u ⊞₂ ConvexMeasureNs86 W convexMeasureDef_400 g β) := by
    rw [mul_smul, convex_measure_eq_lem_3814 (rho (p ^ (j + 1)) convexMeasureDef_400 g'), h_step_hyp_28452, supp_subset_lem_52, convex_measure_eq_lem_3814, matrix_linear_eq_of_sum_lem_48]
  obtain ⟨e1, e2⟩ := core_arithmetic_eq_lem_17492 (W := W) mvpoly_poly_tot_deg_exists_lem_18
  refine core_arithmetic_iff_lem_982.2 ⟨⟨I ∪ IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d,
    (hI.mono Finset.subset_union_left).renaming (mvpoly_poly_tot_deg_exists_lem_18.mono Finset.subset_union_right),
    fun l hl => (Finset.mem_union.1 hl).elim (hO l) (core_arithmetic_eq_lem_4026 d l)⟩, ?_, fun σ hσ => ?_⟩
  · show tensorLiouvilleDef_126 _ _ + tensorLiouvilleDef_126 _ _ = 0
    rw [← e1, ← e2, convex_measure_eq_lem_3466, convex_measure_eq_lem_3466]
    exact hp
  · rw [key, ← mul_smul, CombinatoricsGraphNs130.matrix_linear_mem_lem_14 core_arithmetic_exists_lem_182 hσ hg', mul_smul, hs σ hσ]

variable [W.IsDense]

theorem core_arithmetic_mem_lem_1084 (h : IsConvexMeasureExistsPred38 p j u) (g : MatrixLinearNs806 p j) : u ∈ ArtinGaloisNs1492 W convexMeasureDef_400 g := by
  obtain ⟨I, hI, hO⟩ := h
  exact core_arithmetic_mem_lem_72 hI hO g

theorem core_arithmetic_prop_of_disjoint_lem_2 {I J : Finset CombinatoricsGraphNs16} (h : ConvexMeasureConeNs26 I u) (hd : Disjoint J I) :
    CoreArithmeticNs3666.ConvexMeasureNs1122 (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 J)) (convexMeasureDef_424 W J) u := by
  have polynomial_rings_prop_lem_2038 : FilteredRingGrading.WittSubspacePointsNs4 (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 J)) (convexMeasureDef_424 W J) u := fun t => convex_measure_eq_lem_4306 (ConvexMeasureConeNs26.IsTensorLiouvilleLtPred h hd t)
  exact (disjoint_eq_lem_36 J).convex_measure_iff_lem_44.1 polynomial_rings_prop_lem_2038

theorem matrix_linear_prop_lem_710 (h : ConvexMeasureConeNs26 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d) u)
    (fix : ∀ σ, CombinatoricsGraphNs130 (p ^ (j + 1)) (Finset.range d) σ → σ • (u ⊞₂ ConvexMeasureNs86 W convexMeasureDef_400 g β) = u ⊞₂
        ConvexMeasureNs86 W convexMeasureDef_400 g β) :
    IsConvexMeasureEqPred d g β u :=
  ⟨⟨_, h, fun l => core_arithmetic_eq_lem_4026 d l⟩, ConvexMeasureConeNs26.polynomial_rings_prop_lem_2038 h, fun σ hσ => fix σ (core_arithmetic_iff_lem_784.1 hσ)⟩

theorem core_arithmetic_le_of_supp_lem {x : ConvexMeasureNs1340 W (j + 1)} {m : ℝ} (hx : MatrixLinearNs2216 x m) (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d)
    (hβ : β.support ⊆ Finset.range d) (hu : IsConvexMeasureEqPred d g β u) :
    tensorLiouvilleDef_126 (V convexMeasureDef_470 x 1 (Finset.range d)) u ≤ (β.sum fun _ b => b) * m := by
  obtain ⟨⟨I, h_step_hyp_37866, h_step_hyp_840⟩, h_step_hyp_10196, h_coeff_eq_hyp_48⟩ := core_arithmetic_iff_lem_982.1 hu
  have hq := polynomial_rings_le_lem_14 p j
  have : NeZero (p ^ (j + 1)) := ⟨by omega⟩
  obtain ⟨σ, hσ⟩ := core_arithmetic_exists_lem_902 hq (Finset.range d)
  set T := ConvexMeasureNs86 W convexMeasureDef_400 g β with h_step_hyp_60652
  set VojtaEffective := CoreArithmeticNs962.V convexMeasureDef_470 x 1 (Finset.range d)
  set h_step_hyp_8154 := CoreArithmeticNs962.V convexMeasureDef_400 x 1 (Finset.range d)
  set CoreArithmeticNs3316 := IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d))
  have h_eq_hyp_3362 : CoreArithmeticNs3666.box CoreArithmeticNs3316 (convexMeasureDef_424 W (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d)) = 0 := disjoint_eq_lem_36 _
  have hdisj : Disjoint (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d) (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_400 d) := disjoint_mem_lem_2 d d
  have h1 : MatrixLinearDigitsNs.ArtinGaloisNs846 (1 : MatrixLinearNs806 p j) d := ⟨fun _ _ => rfl, fun l hl =>
    Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 (Finset.mem_range.2 hl))⟩
  have h_step_hyp_38376 : ConvexMeasureConeNs26 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d) VojtaEffective := matrix_linear_eq_lem_11914 hx.convex_measure_eq_lem_1910.eqv h1
  have h_step_hyp_39134 : ConvexMeasureConeNs26 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_400 d) h_step_hyp_8154 := matrix_linear_eq_lem_11914 hx.convex_measure_eq_lem_1910.eqv h1
  have hT : ConvexMeasureConeNs26 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_400 d) T := core_arithmetic_prop_of_supp_lem_2 hg hβ
  have h_eq_hyp_7784 := h_step_hyp_10196.box h_eq_hyp_3362 (core_arithmetic_prop_of_disjoint_lem_2 hT hdisj)
  have s1 : CoreArithmeticNs3666.tensorLiouvilleDef_126 VojtaEffective u ≤ CoreArithmeticNs3666.tensorLiouvilleDef_126 VojtaEffective (CoreArithmeticNs3666.box u T) := by
    have := CoreArithmeticNs3666.convex_measure_le_lem_3684 VojtaEffective u T
    linarith [convex_measure_eq_zero_of_disjoint_lem_2 hdisj (matrix_linear_eq_lem_6704 hx.convex_measure_eq_lem_1910) h_step_hyp_38376 hT]
  have s2 : CoreArithmeticNs3666.tensorLiouvilleDef_126 VojtaEffective (CoreArithmeticNs3666.box u T) = CoreArithmeticNs3666.tensorLiouvilleDef_126 (σ • VojtaEffective) (CoreArithmeticNs3666.box u T) := by
    rw [← convex_measure_eq_lem_3466 σ VojtaEffective (CoreArithmeticNs3666.box u T), h_coeff_eq_hyp_48 σ hσ]
  have witt_subspace_eq_lem_2272 : CoreArithmeticNs3666.tensorLiouvilleDef_126 (CoreArithmeticNs3666.box u T) (σ • VojtaEffective) + CoreArithmeticNs3666.tensorLiouvilleDef_126 (CoreArithmeticNs3666.box u T) CoreArithmeticNs3316 ≤
      CoreArithmeticNs3666.tensorLiouvilleDef_126 (CoreArithmeticNs3666.box u T) (CoreArithmeticNs3666.box h_step_hyp_8154 CoreArithmeticNs3316) := by
    rw [← matrix_linear_eq_lem_10944 hx hσ]; exact CoreArithmeticNs3666.convex_measure_le_lem_3684 _ _ _
  have witt_subspace_eq_lem_3180 : CoreArithmeticNs3666.tensorLiouvilleDef_126 (CoreArithmeticNs3666.box u T) (CoreArithmeticNs3666.box h_step_hyp_8154 CoreArithmeticNs3316) =
      CoreArithmeticNs3666.tensorLiouvilleDef_126 (CoreArithmeticNs3666.box u T) h_step_hyp_8154 + CoreArithmeticNs3666.tensorLiouvilleDef_126 (CoreArithmeticNs3666.box u T) CoreArithmeticNs3316 :=
    CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_le_lem_3684 h_eq_hyp_3362 (core_arithmetic_prop_of_disjoint_lem_2 h_step_hyp_39134 hdisj) h_eq_hyp_7784
  have h_step_hyp_55398 : h_step_hyp_8154 = CoreArithmeticNs962.V convexMeasureDef_400 x g (Finset.range d) := matrix_linear_eq_lem_8062 hx hg
  have prod_prop_lem : CoreArithmeticNs3666.box T (ConvexMeasureNs86 W convexMeasureDef_400 g (-β)) = 0 := by
    rw [h_step_hyp_60652, ← core_arithmetic_eq_lem_3904, add_neg_cancel, core_arithmetic_eq_zero_lem_246]
  have h_mem_hyp_24 : ∀ z ∈ CoreArithmeticNs962.ArtinGaloisNs1492 W convexMeasureDef_400 g, CoreArithmeticNs3666.ConvexMeasureNs1122 T (ConvexMeasureNs86 W convexMeasureDef_400 g (-β)) z := fun z hz => by
    unfold CoreArithmeticNs3666.ConvexMeasureNs1122
    rw [(core_arithmetic_eq_lem_15524 convexMeasureDef_400 g β).integral_eq_lem_164 z hz, (core_arithmetic_eq_lem_15524 convexMeasureDef_400 g (-β)).integral_eq_lem_164 z hz]
    simp [Finsupp.sum, Finsupp.support_neg, Finset.sum_neg_distrib]
  have witt_subspace_le_lem_560 : CoreArithmeticNs3666.tensorLiouvilleDef_126 h_step_hyp_8154 (CoreArithmeticNs3666.box u T) = CoreArithmeticNs3666.tensorLiouvilleDef_126 h_step_hyp_8154 u + CoreArithmeticNs3666.tensorLiouvilleDef_126 h_step_hyp_8154 T :=
    CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_le_lem_3684 prod_prop_lem (h_mem_hyp_24 u (core_arithmetic_mem_lem_72 h_step_hyp_37866 h_step_hyp_840 g)) (h_mem_hyp_24 h_step_hyp_8154 (h_step_hyp_55398 ▸ matrix_linear_mem_lem_2768 hx.convex_measure_eq_lem_1910.eqv))
  have core_arithmetic_eq_lem_5898 : CoreArithmeticNs3666.tensorLiouvilleDef_126 h_step_hyp_8154 u = 0 := convex_measure_eq_zero_of_disjoint_lem_2 (disjoint_eq_lem_44 h_step_hyp_840 d).symm (matrix_linear_eq_lem_6704 hx.convex_measure_eq_lem_1910) h_step_hyp_39134 h_step_hyp_37866
  have val_mem_lem_44 : CoreArithmeticNs3666.tensorLiouvilleDef_126 h_step_hyp_8154 T = (β.sum fun _ b => b) * m := by rw [h_step_hyp_55398]; exact matrix_linear_eq_of_supp_lem_4 hx hβ
  rw [CoreArithmeticNs3666.convex_measure_eq_lem_500 (CoreArithmeticNs3666.box u T) h_step_hyp_8154] at witt_subspace_eq_lem_3180
  rw [CoreArithmeticNs3666.convex_measure_eq_lem_500 (CoreArithmeticNs3666.box u T) (σ • VojtaEffective)] at witt_subspace_eq_lem_2272
  linarith

theorem core_arithmetic_eq_lem_23272 (hu : IsConvexMeasureEqPred d g β u) (hu' : IsConvexMeasureEqPred d g β' u') : IsConvexMeasureEqPred d g (β + β') (u ⊞₂ u') := by
  have det_eq_lem_170 := core_arithmetic_mem_lem_1084 hu.1 g
  have h_eq_hyp_6256 := core_arithmetic_mem_lem_1084 hu'.1 g
  obtain ⟨⟨I, hI, hO⟩, hp, hs⟩ := core_arithmetic_iff_lem_982.1 hu
  obtain ⟨⟨I', hI', h_eq_hyp_4800⟩, hp', hs'⟩ := core_arithmetic_iff_lem_982.1 hu'
  refine core_arithmetic_iff_lem_982.2 ⟨⟨I ∪ I', (closed_disjoint_abs_exists_lem _).1.box _ (hI.mono Finset.subset_union_left) _
    (hI'.mono Finset.subset_union_right), fun l hl => (Finset.mem_union.1 hl).elim (hO l) (h_eq_hyp_4800 l)⟩,
    hp.box (disjoint_eq_lem_36 _) hp', fun σ hσ => ?_⟩
  rw [core_arithmetic_eq_lem_3904, ← CombinatoricsGraphNs372.convex_measure_eq_lem_5384 core_arithmetic_eq_lem_9846 (core_arithmetic_eq_lem_15524 convexMeasureDef_400 g β) (core_arithmetic_eq_lem_15524 convexMeasureDef_400 g β') det_eq_lem_170 h_eq_hyp_6256,
    convex_measure_eq_lem_3814, hs σ hσ, hs' σ hσ]

theorem core_arithmetic_eq_lem_10726 (hu : IsConvexMeasureEqPred d g β u) (c : ℝ≥0) : IsConvexMeasureEqPred d g ((c : ℝ) • β) (c • u) := by
  obtain ⟨⟨I, hI, hO⟩, hp, hs⟩ := core_arithmetic_iff_lem_982.1 hu
  refine core_arithmetic_iff_lem_982.2 ⟨⟨I, fun σ I' hσ hd => by rw [smul_comm, hI σ I' hσ hd], hO⟩, hp.smul c,
      fun σ hσ => ?_⟩
  rw [core_arithmetic_eq_lem_10344, ← convex_measure_eq_lem_5054, smul_comm, hs σ hσ]

private theorem sum_le_lem_1414 (N : ℕ) :
    (∀ i ∈ Finset.range (N + 1), (0 : ℝ) ≤ (fun _ => 1 / (N + 1 : ℝ)) i) ∧
    ∑ i ∈ Finset.range (N + 1), (fun _ => 1 / (N + 1 : ℝ)) i = 1 :=
  ⟨fun _ _ => by positivity, by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; field_simp⟩

omit [W.IsDense] in
private theorem matrix_linear_lt_lem_414 {u v : ℕ → W.M.F} {N : ℕ} (h : ∀ i ≤ N, u i = v i) : IsPolynomialRingsExistsPred102 u N = IsPolynomialRingsExistsPred102 v N :=
  dist_le_zero.1 <|
    (CoreArithmeticNs176.sum_le_lem_1280 _ _ u (sum_le_lem_1414 N).1 (sum_le_lem_1414 N).2 v).trans_eq <|
    Finset.sum_eq_zero fun i hi => by
      rw [h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)), dist_self, mul_zero]

theorem core_arithmetic_prop_lem_1966 {z : ℕ → W.M.F} {N : ℕ} (off : ∀ i, IsConvexMeasureExistsPred38 p j (z i))
    (hz : ∀ i ≤ N, IsConvexMeasureEqPred d g β (z i)) :
    IsConvexMeasureEqPred d g β (IsPolynomialRingsExistsPred102 z N) := by
  obtain ⟨I, hI, hO⟩ := core_arithmetic_exists_lem_460 (s := Finset.range (N + 1)) fun i _ => off i
  obtain ⟨h0, h1⟩ := sum_le_lem_1414 N
  refine core_arithmetic_iff_lem_982.2 ⟨⟨I, core_arithmetic_mem_lem_402 _ _ _ h0 h1 ((closed_disjoint_abs_exists_lem I).1.convex_measure_eq_of_closed_lem (closed_disjoint_abs_exists_lem I).2) hI, hO⟩,
    core_arithmetic_mem_lem_402 _ _ _ h0 h1 (abs_eq_zero_lem_22 (disjoint_eq_lem_36 (W := W) _)) fun i hi =>
      (core_arithmetic_iff_lem_982.1 (hz i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))).2.1, fun σ hσ => ?_⟩
  rw [(core_arithmetic_eq_lem_15524 convexMeasureDef_400 g β).combinatorics_graph_eq_lem_2886 (fun i => core_arithmetic_mem_lem_1084 (off i) g),
    combinatorics_graph_eq_lem_2762 (f := (σ • ·)) (K := {y | CoreArithmeticNs3666.ConvexMeasureNs1122 0 0 y}) (abs_eq_zero_lem_22 (convex_measure_eq_lem_2852 0))
      (fun x _ y _ => dist_smul σ x y) (fun _ => by simp [CoreArithmeticNs3666.ConvexMeasureNs1122]) N]
  exact matrix_linear_lt_lem_414 fun i hi => (core_arithmetic_iff_lem_982.1 (hz i hi)).2.2 σ hσ

theorem sum_mem_lem_826 {τ : Type} (ι : ℕ ↪ ℕ) (g : MatrixLinearNs806 p j) (C : Finset τ) (β : τ → ℕ →₀ ℝ) :
    CombinatoricsGraphNs372 (ArtinGaloisNs1492 W ι g) (ConvexMeasureNs86 W ι g (∑ v ∈ C, β v))
      fun z => ∑ v ∈ C, (β v).sum fun l b => b * tensorLiouvilleDef_126 z ((convexMeasureDef_594 ι g l).top W) :=
  (core_arithmetic_eq_lem_15524 ι g _).congr fun _ _ =>
    (Finsupp.sum_finsetSum_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)).symm

theorem sum_mem_of_zmod_lem_10 {C : Finset (OnePoint (ZMod p))} {β : OnePoint (ZMod p) → ℕ →₀ ℝ}
    {z : OnePoint (ZMod p) → W.M.F}
    (hz : ∀ v ∈ C, IsConvexMeasureEqPred d g (β v) (z v)) (s) : IsConvexMeasureEqPred d g (∑ v ∈ C, β v) (zmodDef_6 p C z s) := by
  obtain ⟨I, hI, hO⟩ := core_arithmetic_exists_lem_460 fun v core_arithmetic_eq_lem_15176 => (hz v core_arithmetic_eq_lem_15176).1
  have core_arithmetic_eq_of_matrix_lem_476 := core_arithmetic_eq_of_sum_zmod_lem (s := s) core_arithmetic_eq_lem_9846 (fun v core_arithmetic_eq_lem_15176 => core_arithmetic_mem_lem_1084 (hz v core_arithmetic_eq_lem_15176).1 g)
    (fun v => core_arithmetic_eq_lem_15524 convexMeasureDef_400 g (β v)) (sum_mem_lem_826 convexMeasureDef_400 g C β)
  refine core_arithmetic_iff_lem_982.2 ⟨⟨I, fun σ I' hσ hd => ?_, hO⟩,
    (core_arithmetic_mem_lem_646 (disjoint_eq_lem_36 _) fun v core_arithmetic_eq_lem_15176 => (core_arithmetic_iff_lem_982.1 (hz v core_arithmetic_eq_lem_15176)).2.1).1, fun σ hσ => ?_⟩
  · rw [abs_mem_of_zmod_lem_2]; exact convex_measure_eq_lem_7684 fun v core_arithmetic_eq_lem_15176 => hI v core_arithmetic_eq_lem_15176 σ I' hσ hd
  · rw [← core_arithmetic_eq_of_matrix_lem_476, abs_mem_of_zmod_lem_2]
    exact convex_measure_eq_lem_7684 fun v core_arithmetic_eq_lem_15176 => (core_arithmetic_iff_lem_982.1 (hz v core_arithmetic_eq_lem_15176)).2.2 σ hσ

theorem core_arithmetic_eq_lem_19548 (h : MatrixLinearNs1824 p j u) : IsConvexMeasureEqPred d g 0 u := by
  obtain ⟨I, hI, hO⟩ := h
  refine core_arithmetic_iff_lem_982.2 ⟨⟨I, hI, fun l => hO _⟩, core_arithmetic_prop_of_disjoint_lem_2 hI (disjoint_eq_lem_44 (fun l => hO _) d).symm,
      fun σ hσ => ?_⟩
  rw [core_arithmetic_eq_zero_lem_246, convex_measure_eq_lem_2852]
  refine hI σ _ hσ.1 (Finset.disjoint_left.2 fun n hn hb => ?_)
  obtain ⟨l, -, e | e⟩ := core_arithmetic_iff_lem_1056.1 hb <;> exact hO _ (e ▸ hn)

private theorem combinatorics_graph_eq_lem_5382 (g : MatrixLinearNs806 p j) (i : ℕ) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (matrixLinearDef_1116 convexMeasureDef_470 g i) (matrixLinearDef_1116 convexMeasureDef_400 g i)) := by
  have core_arithmetic_exists_lem_182 := polynomial_rings_le_lem_14 p j
  obtain ⟨d, hg, hi⟩ := ((MatrixLinearDigitsNs.matrix_linear_eventually_lem_166 g).and (eventually_gt_atTop i)).exists
  have hs : (matrix_linear_exists_lem g i).support ⊆ Finset.range d := hg.2 i hi
  let e : Fin 2 ↪ ℕ := ⟨![convexMeasureDef_470 i, convexMeasureDef_400 i], fun a b hab => by
    fin_cases a <;> fin_cases b <;>
      first | rfl | exact absurd hab (core_arithmetic_iff_lem_1036 i i) | exact absurd hab.symm (core_arithmetic_iff_lem_1036 i i)⟩
  have U : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (artinGaloisDef_50 (p ^ (j + 1)) (convexMeasureDef_470 i)) (artinGaloisDef_50 (p ^ (j + 1)) (convexMeasureDef_400 i))) :=
    prime_integral_eq_lem (E := fun α => artinGaloisDef_50 (p ^ (j + 1)) (e α)) (convex_measure_eq_lem_5760 core_arithmetic_exists_lem_182 e)
      (a := 0) (b := 1) (by decide)
  have key : mvpoly_poly_eq_lem_28 (matrixLinearDef_1116 convexMeasureDef_470 g i) (matrixLinearDef_1116 convexMeasureDef_400 g i) = convex_measure_eq_lem_1760 (rho (p ^ (j + 1)) convexMeasureDef_470 g * rho (p ^ (j + 1)) convexMeasureDef_400 g)
      (mvpoly_poly_eq_lem_28 (artinGaloisDef_50 (p ^ (j + 1)) (convexMeasureDef_470 i)) (artinGaloisDef_50 (p ^ (j + 1)) (convexMeasureDef_400 i))) := by
    rw [witt_subspace_eq_lem_1874]
    show mvpoly_poly_eq_lem_28 _ _ = mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 _ (convex_measure_eq_lem_1760 _ (artinGaloisDef_50 (p ^ (j + 1)) (convexMeasureDef_470 i))))
        (convex_measure_eq_lem_1760 _ (convex_measure_eq_lem_1760 _ (artinGaloisDef_50 (p ^ (j + 1)) (convexMeasureDef_400 i))))
    rw [core_arithmetic_eq_lem_9308 (matrix_linear_eq_of_zmod_lem_96 convexMeasureDef_400 core_arithmetic_exists_lem_182 hg) (combinatorics_graph_eq_lem_630 _ d i), core_arithmetic_eq_of_zmod_lem_76
        core_arithmetic_exists_lem_182, core_arithmetic_eq_of_zmod_lem_76 core_arithmetic_exists_lem_182,
      Renaming.combinatorics_graph_eq_of_disjoint_lem_20 (matrix_linear_eq_of_zmod_lem_96 convexMeasureDef_470 core_arithmetic_exists_lem_182 hg) (disjoint_mem_lem_2 d d) (matrix_linear_prop_of_supp_zmod_lem_2 convexMeasureDef_400 hs)]
  rw [key]
  exact MatrixLinearNs1134.convex_measure_eq_lem_1760 U _

theorem matrix_linear_eq_lem_5458 (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) {i : ℕ} (hi : i < d) {x : ConvexMeasureNs1340 W (j + 1)} (hx : Eqv x) {ϱ : ℝ≥0}
    (hle : Le x fun E => ϱ • IsMvpolyPolyIdealEqZeroPred12 W E) : IsConvexMeasureEqPred d g (Finsupp.single i ϱ) (x (matrixLinearDef_1116 convexMeasureDef_470 g i)) := by
  have hs : (matrix_linear_exists_lem g i).support ⊆ Finset.range d := hg.2 i hi
  have h_step_hyp_62058 := core_arithmetic_eq_lem_2434 convexMeasureDef_470 g i
  refine matrix_linear_prop_lem_710 (ConvexMeasureConeNs2.convex_measure_prop_lem_1182 (fun σ hσ => by rw [hx σ _ h_step_hyp_62058, hσ]) (matrix_linear_prop_of_supp_zmod_lem_2 convexMeasureDef_470 hs))
      fun σ hσ => ?_
  rw [sum_mem_lem_1868, convex_measure_eq_lem_3814, hx σ _ h_step_hyp_62058, smul_comm, convex_measure_eq_lem_5350 σ (core_arithmetic_eq_lem_2434 convexMeasureDef_400 g i).1,
      CombinatoricsGraphNs130.core_arithmetic_eq_of_supp_zmod_lem hσ hs,
    CombinatoricsGraphNs130.zmod_le_of_supp_lem hσ hs]
  exact hle _ _ (combinatorics_graph_eq_lem_5382 g i)

private theorem sum_mem_lem_450 {g : MatrixLinearNs806 p j} {d : ℕ} (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) (γ : ℕ → ℝ≥0)
    (s : Finset ℕ)
    (hs : s ⊆ Finset.range d) :
    IsConvexMeasureEqPred d g (∑ l ∈ s, Finsupp.single l (γ l : ℝ))
        (ConvexMeasureNs86 W convexMeasureDef_470 g (∑ l ∈ s, Finsupp.single l (γ l : ℝ))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, core_arithmetic_eq_zero_lem_246]
    exact core_arithmetic_eq_lem_19548 ⟨∅, fun σ _ _ _ => convex_measure_eq_zero_lem_972 σ, fun _ => Finset.notMem_empty _⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, core_arithmetic_eq_lem_3904]
    refine core_arithmetic_eq_lem_23272 ?_ (ih ((Finset.subset_insert a s).trans hs))
    have one := matrix_linear_eq_lem_5458 hg (Finset.mem_range.1 (hs (Finset.mem_insert_self a s))) (x := IsMvpolyPolyIdealEqZeroPred12 W)
      (convex_measure_eq_zero_lem_496 (W := W)) (ϱ := 1) (by simpa only [one_smul] using convex_measure_eq_lem_2336 (W := W))
    have := core_arithmetic_eq_lem_10726 one (γ a)
    rw [sum_mem_lem_1868]
    simpa only [Finsupp.smul_single, NNReal.coe_one, smul_eq_mul, mul_one] using this

private theorem sum_mem_lem_480 {g : MatrixLinearNs806 p j} {d : ℕ} (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) :
    IsConvexMeasureEqPred d g (∑ l ∈ Finset.range d, Finsupp.single l (-1 : ℝ))
        (convexMeasureDef_424 W (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d)) := by
  have hl : ConvexMeasureConeNs26 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d) (convexMeasureDef_424 W (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d)) := by
    simpa [WittSubspaceNs122.ArtinGaloisNs2186, WittSubspaceNs122.core_arithmetic_le_lem_6, WittSubspaceNs122.mvpoly_poly_eq_lem_14] using
        (WittSubspaceNs122.matrix_linear_eq_lem_3086 (W := W) (WittSubspaceNs122.core_arithmetic_le_lem_6 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d))).2
  refine matrix_linear_prop_lem_710 hl fun σ hσ => ?_
  rw [(sum_mem_lem_1650 hg).2, ← convex_measure_eq_of_disjoint_lem_66 (disjoint_mem_lem_2 d d)]
  exact (core_arithmetic_eq_lem_17492 (W := W) (I := IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d ∪ IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_400 d) hσ.1).2

theorem core_arithmetic_eq_of_supp_lem (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) (hβ : β.support ⊆ Finset.range d) : IsConvexMeasureEqPred d g β
    (ConvexMeasureNs86 W convexMeasureDef_470 g β) := by
  classical
  set c : ℝ := ∑ l ∈ Finset.range d, |β l| with hc
  have c0 : 0 ≤ c := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have split : β = ∑ l ∈ Finset.range d, Finsupp.single l ((β l + c).toNNReal : ℝ) +
      ((c.toNNReal : ℝ≥0) : ℝ) • ∑ l ∈ Finset.range d, Finsupp.single l (-1 : ℝ) := by
    ext l
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Finsupp.coe_finsetSum, Pi.add_apply, Pi.smul_apply,
      Finset.sum_apply, Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_range, smul_eq_mul]
    by_cases hl : l < d
    · have : |β l| ≤ c := Finset.single_le_sum (f := fun l => |β l|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 hl)
      rw [ite_eq_left hl, ite_eq_left hl, Real.coe_toNNReal _ (by linarith [neg_abs_le (β l)]),
          Real.coe_toNNReal _ c0]
      ring
    · rw [ite_eq_right hl, ite_eq_right hl, mul_zero, add_zero]
      exact Finsupp.notMem_support_iff.1 fun hm => hl (Finset.mem_range.1 (hβ hm))
  rw [split, core_arithmetic_eq_lem_3904, core_arithmetic_eq_lem_10344, (sum_mem_lem_1650 hg).2]
  exact core_arithmetic_eq_lem_23272 (sum_mem_lem_450 hg _ _ subset_rfl) (core_arithmetic_eq_lem_10726 (sum_mem_lem_480 hg) _)

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs962
