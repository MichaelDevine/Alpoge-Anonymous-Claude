module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLePart10
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticNs3832
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4
public import Proofs.CombinatoricsGraph.CombinatoricsGraphSwapNsSwapCombinatoricsGraph134Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMonoPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370

theorem disjoint_exists_lem_24 {p : ConvexMeasureNs406 CombinatoricsGraphNs16} {I : Finset CombinatoricsGraphNs16} (hp : p.ConvexMeasureNs1992 I) (J B : Finset CombinatoricsGraphNs16) (hIB : I ⊆ B) :
    ∃ (g : convexMeasureDef_312) (J' : Finset CombinatoricsGraphNs16), Disjoint J' (B ∪ J) ∧ Renaming g.1 (J ∪ J') ∧
      (p.move g.1).ConvexMeasureNs1992 ((I \ J) ∪ J') := by
  obtain ⟨σ, hσ1, -, hd, hfix⟩ := CombinatoricsGraphSwapNs.disjoint_eq_lem_2 J B
  have hs : ∀ n, ConvexMeasureTypeclass.size (σ n) = ConvexMeasureTypeclass.size n := fun n => by
    show (σ n).1 + 2 = n.1 + 2
    rw [hσ1]
  have h_eq_hyp_9790 : Renaming (CombinatoricsGraphSwapNs.combinatoricsGraphDef_408 σ hs) (J ∪ J.image σ) := CombinatoricsGraphSwapNs.combinatorics_graph_mem_lem_152 hs hfix
  refine ⟨⟨CombinatoricsGraphSwapNs.combinatoricsGraphDef_408 σ hs, show ConvexMeasureNs1526 _ from ⟨_, h_eq_hyp_9790⟩⟩, J.image σ, hd, h_eq_hyp_9790, ?_⟩
  have matrix_linear_mem_of_ideal_lem_42 := hp.move (CombinatoricsGraphSwapNs.combinatorics_graph_eq_lem_5960 hs I) (CombinatoricsGraphSwapNs.combinatorics_graph_eq_lem_2784 hs I)
  refine matrix_linear_mem_of_ideal_lem_42.convex_measure_eq_lem_60 ?_
  intro m hm
  rw [Finset.mem_image] at hm
  obtain ⟨n, hnI, rfl⟩ := hm
  by_cases h_mem_hyp_1250 : n ∈ J
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem σ h_mem_hyp_1250)
  · have hn' : n ∉ J.image σ := fun h =>
      Finset.disjoint_left.mp hd h (Finset.mem_union_left _ (hIB hnI))
    rw [hfix n (by simp [h_mem_hyp_1250, hn'])]
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hnI, h_mem_hyp_1250⟩)

variable {A : MatrixLinearNs110}

theorem artin_galois_le_of_disjoint_lem (hI : IsArtinGaloisEqPred1330 A) (ℓ : Nat.Primes) {I₀ CoreArithmeticNs684 : Finset CombinatoricsGraphNs16} (hd : Disjoint I₀ CoreArithmeticNs684)
    {p : ConvexMeasureNs406 CombinatoricsGraphNs16} (hp : p.CombinatoricsGraphNs34) (hu : ConvexMeasureConeNs26 I₀ (A.F p)) {x : A.M.F} (hx : ConvexMeasureConeNs26 CoreArithmeticNs684 x)
    (hx0 : x.integrable_integral_eq_of_tendsto_lem = 0) : (A.pl ℓ).b (A.F p) ((A.pl ℓ).nu_2 x) ≤ 0 := by
  obtain ⟨I, hpI⟩ := hp
  obtain ⟨g₀, T', hT', hg₀, hp₂⟩ := disjoint_exists_lem_24 hpI (I \ I₀) (I ∪ I₀ ∪ CoreArithmeticNs684) (fun n hn => by simp [hn])
  have h_disjoint_hyp_14 : Disjoint T' I₀ := Finset.disjoint_of_subset_right (by intro n hn; simp [hn]) hT'
  have h_disjoint_hyp_24 : Disjoint T' CoreArithmeticNs684 := Finset.disjoint_of_subset_right (by intro n hn; simp [hn]) hT'
  have hF : A.F (p.move g₀.1) = A.F p := by
    have h1 : g₀ • A.F p = A.F p :=
      hu g₀ _ hg₀ (Finset.disjoint_union_right.mpr ⟨Finset.disjoint_sdiff, h_disjoint_hyp_14.symm⟩)
    rw [ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs210.convex_measure_eq_zero_lem_816 _ _ ⟨I, hpI⟩] at h1
    exact h1
  set p₂ := p.move g₀.1 with h_step_hyp_9544
  set I₂ := (I \ (I \ I₀)) ∪ T' with h_step_hyp_50838
  have hI₂ : Disjoint I₂ CoreArithmeticNs684 := by
    refine Finset.disjoint_union_left.mpr ⟨?_, h_disjoint_hyp_24⟩
    refine Finset.disjoint_of_subset_left ?_ hd
    intro n hn
    simp only [Finset.mem_sdiff, not_and, not_not] at hn
    exact hn.2 hn.1
  have h_step_hyp_17240 : p₂.CombinatoricsGraphNs34 := ⟨I₂, hp₂⟩
  have hvol : (A.pl ℓ).convex_measure_eq_lem_7024 ((A.pl ℓ).nu_2 x) = 0 := ((A.pl ℓ).abs_eq_zero_lem_218 x x).2.1
  set β := (A.pl ℓ).b (A.F p) ((A.pl ℓ).nu_2 x) with hβ
  have key : ∀ N : ℕ, 1 ≤ N → ∃ (q : ConvexMeasureNs406 CombinatoricsGraphNs16) (K : Finset CombinatoricsGraphNs16), q.ConvexMeasureNs1992 K ∧ Disjoint K CoreArithmeticNs684 ∧
      norm_integral_eq_of_measurable_lem (A.F q) ^ 2 = N * norm_integral_eq_of_measurable_lem (A.F p) ^ 2 ∧ (N : ℝ) * β ≤ (A.pl ℓ).b (A.F q) ((A.pl ℓ).nu_2 x) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => exact ⟨p₂, I₂, hp₂, hI₂, by rw [hF]; push_cast; ring, by rw [hF, hβ]; simp⟩
    | succ N hN ih =>
      obtain ⟨q, K, h_step_hyp_29984, hK, hn, hb⟩ := ih
      obtain ⟨g, J', hJ', hg, hp₃⟩ := disjoint_exists_lem_24 hp₂ I₂ (I₂ ∪ K ∪ CoreArithmeticNs684) (fun n hn => by simp [hn])
      have hp₃' : (p₂.move g.1).ConvexMeasureNs1992 J' := hp₃.convex_measure_eq_lem_60 (by intro n hn; simp at hn ⊢; tauto)
      have h_disjoint_hyp_54 : Disjoint J' CoreArithmeticNs684 := Finset.disjoint_of_subset_right (by intro n hn; simp [hn]) hJ'
      have h_disjoint_hyp_16 : Disjoint K J' :=
        (Finset.disjoint_of_subset_right (by intro n hn; simp [hn]) hJ').symm
      have hgx : g • x = x :=
        hx g _ hg (Finset.disjoint_union_right.mpr ⟨hI₂.symm, h_disjoint_hyp_54.symm⟩)
      have hu' : A.F (p₂.move g.1) = g • A.F p := by
        rw [← hF, ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs210.convex_measure_eq_zero_lem_816 _ _ h_step_hyp_17240]
      have h_ideal_hyp_104 : q.CombinatoricsGraphNs34 := ⟨K, h_step_hyp_29984⟩
      have h_eq_hyp_7154 : (p₂.move g.1).CombinatoricsGraphNs34 := ⟨J', hp₃'⟩
      have polynomial_rings_eq_lem_1442 : (A.F q).integrable_integral_eq_of_tendsto_lem = 0 := (A.toConvexMeasureNs210.convex_measure_eq_zero_lem_364 h_ideal_hyp_104).1
      have h_ne_zero_hyp_660 : (A.F (p₂.move g.1)).integrable_integral_eq_of_tendsto_lem = 0 := (A.toConvexMeasureNs210.convex_measure_eq_zero_lem_364 h_eq_hyp_7154).1
      have h_step_hyp_30832 : norm_integral_eq_of_measurable_lem (A.F (p₂.move g.1)) = norm_integral_eq_of_measurable_lem (A.F p) := by
        rw [(A.toConvexMeasureNs210.convex_measure_eq_zero_lem_364 h_eq_hyp_7154).2, ConvexMeasureNs406.CombinatoricsGraphNs34.combinatorics_graph_eq_lem_2400 h_step_hyp_17240 (show ConvexMeasureNs1526 g.1 from g.2),
          ← (A.toConvexMeasureNs210.convex_measure_eq_zero_lem_364 h_step_hyp_17240).2, hF]
      refine ⟨q.add (p₂.move g.1), K ∪ J', h_step_hyp_29984.add hp₃' h_disjoint_hyp_16, Finset.disjoint_union_left.mpr ⟨hK, h_disjoint_hyp_54⟩, ?_, ?_⟩
      · rw [A.toConvexMeasureNs210.add K J' q _ h_step_hyp_29984 hp₃' h_disjoint_hyp_16, convex_measure_le_lem_3988, A.toConvexMeasureNs210.convex_measure_eq_zero_of_disjoint_lem_6 h_step_hyp_29984 hp₃' h_disjoint_hyp_16, hn,
          h_step_hyp_30832]
        push_cast
        ring
      · rw [A.toConvexMeasureNs210.add K J' q _ h_step_hyp_29984 hp₃' h_disjoint_hyp_16]
        have hiso : ∀ t : ℝ≥0, dist ((A.pl ℓ).nu_2 (t • A.F q)) ((A.pl ℓ).nu_2 (t • A.F (p₂.move g.1))) =
            t * dist (A.F q) (A.F (p₂.move g.1)) := by
          intro t
          by_cases ht : t = 0
          · subst ht
            rw [((A.pl ℓ).abs_eq_zero_lem_218 (A.F q) (A.F q)).2.2.2.1,
              ((A.pl ℓ).abs_eq_zero_lem_218 (A.F (p₂.move g.1)) (A.F q)).2.2.2.1]
            simp
          · have h_lt_hyp_462 : (0 : ℝ) < t := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
            have hsq := A.toConvexMeasureNs210.scale t q ht h_ideal_hyp_104
            have artin_galois_eq_lem_9628 := A.toConvexMeasureNs210.scale t (p₂.move g.1) ht h_eq_hyp_7154
            have hqs : (q.tensorLiouvilleDef_6 t).CombinatoricsGraphNs34 := ⟨K, h_step_hyp_29984.tensorLiouvilleDef_6 h_lt_hyp_462⟩
            have hus : ((p₂.move g.1).tensorLiouvilleDef_6 t).CombinatoricsGraphNs34 := ⟨J', hp₃'.tensorLiouvilleDef_6 h_lt_hyp_462⟩
            rw [← hsq, ← artin_galois_eq_lem_9628, hI ℓ _ _ hqs hus, core_arithmetic_eq_zero_lem_808 (A.toConvexMeasureNs210.convex_measure_eq_zero_lem_364 hqs).1,
              core_arithmetic_eq_zero_lem_808 (A.toConvexMeasureNs210.convex_measure_eq_zero_lem_364 hus).1, hsq, artin_galois_eq_lem_9628, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
        have prod_prop_lem := core_arithmetic_le_lem_6570 (A.pl ℓ) polynomial_rings_eq_lem_1442 h_ne_zero_hyp_660 hiso hvol
        have hb' : (A.pl ℓ).b (A.F (p₂.move g.1)) ((A.pl ℓ).nu_2 x) = β := by
          have e1 := (MatrixLinearNs110.convex_measure_eq_lem_3856 (A := A) ℓ g x (A.F p) ((A.pl ℓ).nu_2 x))
          rw [hu', ConvexMeasureNs210.convex_measure_eq_lem_14]
          conv_lhs => rw [← hgx, ConvexMeasureNs210.convex_measure_eq_lem_14, e1.1, e1.2]
        push_cast
        linarith
  by_contra hpos
  push_neg at hpos
  set c := norm_integral_eq_of_measurable_lem (A.F p) * norm_integral_eq_of_measurable_lem x with hc
  have hc0 : 0 ≤ c := mul_nonneg (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _)
  set N : ℕ := ⌈(c / β) ^ 2⌉₊ + 1 with hN
  have hN1 : 1 ≤ N := Nat.le_add_left 1 _
  have h_lt_hyp_252 : (c / β) ^ 2 < N := by
    rw [hN]; push_cast
    exact lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _)
  obtain ⟨q, K, h_step_hyp_29984, -, hn, hb⟩ := key N hN1
  have polynomial_rings_eq_lem_1442 : (A.F q).integrable_integral_eq_of_tendsto_lem = 0 := (A.toConvexMeasureNs210.convex_measure_eq_zero_lem_364 ⟨K, h_step_hyp_29984⟩).1
  have habs := (A.pl ℓ).abs_le_lem_1136 (A.F q) ((A.pl ℓ).nu_2 x)
  rw [(A.pl ℓ).abs_eq_zero_lem_38, core_arithmetic_eq_zero_lem_808 polynomial_rings_eq_lem_1442, core_arithmetic_eq_zero_lem_808 hx0] at habs
  have h1 : (N : ℝ) * β ≤ norm_integral_eq_of_measurable_lem (A.F q) * norm_integral_eq_of_measurable_lem x := hb.trans (le_abs_self _ |>.trans habs)
  have h_le_hyp_1950 : (0 : ℝ) < N := by exact_mod_cast hN1
  have h2 : ((N : ℝ) * β) ^ 2 ≤ (norm_integral_eq_of_measurable_lem (A.F q) * norm_integral_eq_of_measurable_lem x) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg h_le_hyp_1950.le hpos.le) h1 2
  rw [mul_pow, mul_pow, hn] at h2
  have h3 : (N : ℝ) * β ^ 2 ≤ c ^ 2 := by
    have : (N : ℝ) * ((N : ℝ) * β ^ 2) ≤ (N : ℝ) * c ^ 2 :=
      calc (N : ℝ) * ((N : ℝ) * β ^ 2) = (N : ℝ) ^ 2 * β ^ 2 := by ring
        _ ≤ N * norm_integral_eq_of_measurable_lem (A.F p) ^ 2 * norm_integral_eq_of_measurable_lem x ^ 2 := h2
        _ = (N : ℝ) * c ^ 2 := by rw [hc]; ring
    exact le_of_mul_le_mul_left this h_le_hyp_1950
  rw [div_pow, div_lt_iff₀ (pow_pos hpos 2)] at h_lt_hyp_252
  linarith

theorem artin_galois_le_lem_2376 (hI : IsArtinGaloisEqPred1330 A) (ℓ : Nat.Primes) {Γ Δ : Type} {Z : towerBound → Γ} {Z' : towerBound → Δ}
    (IsConvexMeasureExistsPred82 : Indep Z Z') {p : ConvexMeasureNs406 CombinatoricsGraphNs16} (hp : p.CombinatoricsGraphNs34) (hu : ConvexMeasureConeNs2 Z (A.F p)) {x : A.M.F} (hx : ConvexMeasureConeNs2 Z' x)
    (hx0 : x.integrable_integral_eq_of_tendsto_lem = 0) : (A.pl ℓ).b (A.F p) ((A.pl ℓ).nu_2 x) ≤ 0 := by
  classical
  obtain ⟨B, h_step_hyp_11636, h_step_hyp_59972⟩ := IsConvexMeasureExistsPred82.core_arithmetic_ne_zero_lem_424
  have hon := CombinatoricsGraphNs104.convex_measure_eq_lem_2792 h_step_hyp_11636 B.g⁻¹
  have hoff := CombinatoricsGraphNs104.convex_measure_eq_lem_7504 h_step_hyp_59972 B.g⁻¹
  rw [CombinatoricsGraphNs104.disjoint_eq_lem_70] at hon hoff
  have h_lin_indep_not_hyp : DependsOn (convex_measure_eq_lem_1760 B.g⁻¹ Z) (B.I : Set CombinatoricsGraphNs16) := by
    rw [convex_measure_iff_lem_274]
    simpa [WittSubspaceNs122.IsConvexMeasureLePred136, WittSubspaceNs122.polynomialRingsDef_42, WittSubspaceNs122.core_arithmetic_le_lem_6, ConvexMeasureNs106.ArtinGaloisNs2186, ConvexMeasureNs106.ideal_eq_lem_112] using hon
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := hoff.1
  have h_le_hyp_6370 : IsTensorLiouvilleLtPred B.I ≤ Setoid.ker (convex_measure_eq_lem_1760 B.g⁻¹ Z') := by
    simpa [WittSubspaceNs122.IsConvexMeasureLePred66, WittSubspaceNs122.polynomial_rings_iff_lem_290, WittSubspaceNs122.core_arithmetic_le_lem_6, ConvexMeasureNs106.ideal_eq_lem_112] using hoff.2
  have h_step_hyp_4554 : DependsOn (convex_measure_eq_lem_1760 B.g⁻¹ Z') ((J \ B.I : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) := by
    intro ω ω' hω
    let h_step_hyp_22558 : towerBound := fun n => if n ∈ B.I then ω' n else ω n
    have h1 : convex_measure_eq_lem_1760 B.g⁻¹ Z' h_step_hyp_22558 = convex_measure_eq_lem_1760 B.g⁻¹ Z' ω :=
      h_le_hyp_6370 (show (fun n : {n // n ∉ B.I} => h_step_hyp_22558 n.1) = fun n : {n // n ∉ B.I} => ω n.1 from
        funext fun n => by simp [h_step_hyp_22558, n.2])
    have h2 : convex_measure_eq_lem_1760 B.g⁻¹ Z' h_step_hyp_22558 = convex_measure_eq_lem_1760 B.g⁻¹ Z' ω' := matrix_eq_zero_lem_168 (fun n hn => by
      by_cases hnI : n ∈ B.I
      · simp [h_step_hyp_22558, hnI]
      · simp only [h_step_hyp_22558, hnI, if_false]
        exact hω n (by simp [hn, hnI]))
    rw [← h1, h2]
  have hu₁ : ConvexMeasureConeNs26 B.I (B.g⁻¹ • A.F p) := (hu.smul B.g⁻¹).convex_measure_prop_lem_1182 h_lin_indep_not_hyp
  have hx₁ : ConvexMeasureConeNs26 (J \ B.I) (B.g⁻¹ • x) := (hx.smul B.g⁻¹).convex_measure_prop_lem_1182 h_step_hyp_4554
  have hF : B.g⁻¹ • A.F p = A.F (p.move (B.g⁻¹).1) := by
    rw [ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs210.convex_measure_eq_zero_lem_816 _ _ hp]
  rw [hF] at hu₁
  have h_ne_zero_hyp_1036 : (B.g⁻¹ • x).integrable_integral_eq_of_tendsto_lem = 0 := by rw [(convex_measure_eq_lem_924 (W := A.toConvexMeasureNs210) B.g⁻¹ x).2, hx0]
  have hb := artin_galois_le_of_disjoint_lem hI ℓ Finset.disjoint_sdiff (hp.move (show ConvexMeasureNs1526 (B.g⁻¹).1 from (B.g⁻¹).2))
    hu₁ hx₁ h_ne_zero_hyp_1036
  rw [← hF, ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs210.convex_measure_eq_lem_14, (MatrixLinearNs110.convex_measure_eq_lem_3856 (A := A) ℓ B.g⁻¹ x (A.F p) ((A.pl ℓ).nu_2 x)).1,
    (MatrixLinearNs110.convex_measure_eq_lem_3856 (A := A) ℓ B.g⁻¹ x (A.F p) ((A.pl ℓ).nu_2 x)).2] at hb
  exact hb

end AnalyticZeroFree
