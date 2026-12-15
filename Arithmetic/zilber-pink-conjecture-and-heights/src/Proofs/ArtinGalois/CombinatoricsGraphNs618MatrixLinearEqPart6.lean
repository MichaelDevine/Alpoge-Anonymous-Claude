module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureExistsPart2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart65
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2
public import Proofs.CoreArithmetic.FieldMatrixNormAbs
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Gen
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticStruct494
public import Proofs.ArtinGalois.CombinatoricsGraphNs618SumEq644
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart39
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs1040DisjointExists38Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasure1164
public import Proofs.CombinatoricsGraph.MatrixLinearNs370ConjPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1130Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
public import Proofs.ConvexMeasure.ConvexMeasureNs826IsometricConvexMeasure620Part2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

namespace ArtinGaloisNs1100
open PlacedTensorLiouville

theorem matrix_linear_eq_lem_4282 {R : Type} [CommRing R] {M : CoreArithmeticNs170 R} {U V : Set (M.Sub Unit)} (hUV : U ⊆ V) {ι : Type}
    [Fintype ι] {S : M.Sub ι} (hS : CoreArithmeticNs170.ConvexMeasureNs104 U ι S) : CoreArithmeticNs170.ConvexMeasureNs104 V ι S := by
  induction hS with
  | gen hU => exact .gen (hUV hU)
  | bot ι => exact .bot ι
  | inf _ _ ha hb => exact .inf ha hb
  | sup _ _ ha hb => exact .sup ha hb
  | map t _ ha => exact .map t ha
  | comap t _ hb => exact .comap t hb

theorem artin_galois_prop_lem_240 {R : Type} [CommRing R] {M N : CoreArithmeticNs170 R} (φ : M.Hom N) {U : Set (M.Sub Unit)}
    {V : Set (N.Sub Unit)} (hUV : ∀ S ∈ U, φ.app Unit S ∈ V) {ι : Type} [Fintype ι] {S : M.Sub ι}
    (hS : CoreArithmeticNs170.ConvexMeasureNs104 U ι S) : CoreArithmeticNs170.ConvexMeasureNs104 V ι (φ.app ι S) := by
  induction hS with
  | gen hU => exact .gen (hUV _ hU)
  | bot ι => rw [map_bot]; exact .bot ι
  | inf _ _ ha hb => rw [map_inf]; exact .inf ha hb
  | sup _ _ ha hb => rw [map_sup]; exact .sup ha hb
  | map t _ ha => rw [φ.core_arithmetic_eq_lem_4674]; exact .map t ha
  | comap t _ hb => rw [φ.matrix_fld_26]; exact .comap t hb

theorem polynomial_rings_exists_lem_268 (I : Finset CombinatoricsGraphNs16) : ∀ (k : ℕ) (I₀ : Finset CombinatoricsGraphNs16),
    ∃ (g : Fin k → SchemesCurvesNs400 CombinatoricsGraphNs16) (J : Fin k → Finset CombinatoricsGraphNs16),
      (∀ j, ∃ I', I ⊆ I' ∧ (coreArithmeticDef_826 I').move (g j).1 = coreArithmeticDef_826 (J j) ∧ (IsTensorLiouvilleLtPred I').move (g j).1 = IsTensorLiouvilleLtPred (J j)) ∧
      (∀ i j, i ≠ j → Disjoint (J i) (J j)) ∧ ∀ j, Disjoint (J j) I₀
  | 0, _ => ⟨Fin.elim0, Fin.elim0, fun j => j.elim0, fun i => i.elim0, fun j => j.elim0⟩
  | k + 1, I₀ => by
    obtain ⟨g, J, hm, hd, h0⟩ := polynomial_rings_exists_lem_268 I k I₀
    obtain ⟨I', g', hdisj, -, hf, ho⟩ :=
      PlacedTensorLiouville.CombinatoricsGraphNs1040.disjoint_exists_lem_38 (I ∪ I₀ ∪ Finset.univ.biUnion J)
    have matrix_eq_zero_lem_168 : ∀ j, Disjoint (J j) I' := fun j =>
      Finset.disjoint_of_subset_left
        ((Finset.subset_biUnion_of_mem J (Finset.mem_univ j)).trans Finset.subset_union_right) hdisj
    refine ⟨Fin.snoc (α := fun _ => SchemesCurvesNs400 CombinatoricsGraphNs16) g g', Fin.snoc (α := fun _ => Finset CombinatoricsGraphNs16) J I', ?_, ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · exact ⟨_, Finset.subset_union_left.trans Finset.subset_union_left, by simpa using hf,
          by simpa using ho⟩
      · simpa using hm j
    · intro i j hij
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact absurd rfl hij
        | cast j => simpa using (matrix_eq_zero_lem_168 j).symm
      | cast i =>
        induction j using Fin.lastCases with
        | last => simpa using matrix_eq_zero_lem_168 i
        | cast j =>
          simpa using hd i j (fun e => hij (by rw [e]))
    · intro j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa using (Finset.disjoint_of_subset_left
          (Finset.subset_union_right.trans Finset.subset_union_left) hdisj).symm
      · simpa using h0 j

theorem sum_mem_lem_2168 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] (f : X → ℝ) (h0 : f 0 = 0)
    (matrix_linear_le_lem_250 : ∀ x y, f (x ⊞₂ y) = f x + f y) {σ : Type} (s : Finset σ) (u : σ → X) :
    f (core_arithmetic_prop_lem_1546 s u) = ∑ i ∈ s, f (u i) := by
  unfold core_arithmetic_prop_lem_1546
  rw [← Finset.sum_map_toList s (fun i => f (u i))]
  generalize s.toList = l
  induction l with
  | nil => simpa using h0
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, List.sum_cons, matrix_linear_le_lem_250, ih]

theorem artin_galois_mem_lem_864 {L' : Type} [CoreArithmeticExtendNs4 L'] {D : Set L'} (hD : ConvexMeasureNs1130 D) {S : L'} (hS : S ∈ D) (t : ℝ) :
    (FilteredRingGrading.propIndicator S).step t ∈ D := by
  rw [FilteredRingGrading.convex_measure_le_lem_1502]
  split_ifs
  exacts [hD.top, hS, hD.bot]

theorem artin_galois_mem_of_galois_lem {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)
    {D : Set (h.W.M.Sub Unit)} (hD : ConvexMeasureNs1130 D) {k : ℕ} (u : Fin k → h.W.M.F)
    (hu : ∀ j t, (u j).step t ∈ D) (t : ℝ) : (core_arithmetic_prop_lem_1546 Finset.univ u).step t ∈ D := by
  have hc : ConvexMeasureConeNs22 {y : h.W.M.F | ∀ t, y.step t ∈ D} :=
    ⟨fun t => hD.convex_measure_ne_zero_lem_168 t, fun c y hy => hD.convex_measure_eq_lem_7182 c hy, fun x hx y hy => hD.convex_measure_prop_lem_1492 hx hy⟩
  exact (hc.core_arithmetic_prop_lem_1546 (fun j _ => hu j)) t

end ArtinGaloisNs1100

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem disjoint_card_exists_lem_4 {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.SumStruct100 k A) :
    ∃ artinGaloisDef_1328 : ℝ, ∀ I₀ : Finset CombinatoricsGraphNs16, ∃ (T : Fin k → h.W.M.Sub Unit) (J : Fin k → Finset CombinatoricsGraphNs16),
      (∀ i j, i ≠ j → Disjoint (J i) (J j)) ∧ (∀ j, Disjoint (J j) I₀) ∧
      ∀ j, CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 h.W.F (J j)) Unit (T j) ∧
        ConvexMeasureNs2062.convexMeasureDef_34 (T j) (A j) ≤ 1 / (10 * (Fintype.card h.D : ℝ) ^ 2) ∧ -h.sumDef_304 (T j) ≤ artinGaloisDef_1328 := by
  have hε : (0 : ℝ) < 1 / (10 * (Fintype.card h.D : ℝ) ^ 2) := by
    have : 0 < Fintype.card h.D := Fintype.card_pos_iff.mpr h.b.index_nonempty
    positivity
  choose MatrixLinearNs2180 h_step_hyp_78 h_le_hyp_12166 using fun j => h.dense Unit (A j) _ hε
  choose I hI using fun j => convex_measure_exists_lem_498 (W := h.W) (h_step_hyp_78 j)
  refine ⟨∑ j, |h.sumDef_304 (MatrixLinearNs2180 j)|, fun I₀ => ?_⟩
  obtain ⟨g, J, hm, hdisj, h0⟩ := ArtinGaloisNs1100.polynomial_rings_exists_lem_268 (Finset.univ.biUnion I) k I₀
  refine ⟨fun j => (h.W.act.hom (g j)).app Unit (MatrixLinearNs2180 j), J, hdisj, h0, fun j => ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨I', h_step_hyp_432, hf, ho⟩ := hm j
    refine ArtinGaloisNs1100.artin_galois_prop_lem_240 _ (fun S hS => convex_measure_mem_lem_92 hf ho hS) ?_
    exact ArtinGaloisNs1100.matrix_linear_eq_lem_4282
      (disjoint_mem_lem_4 ((Finset.subset_biUnion_of_mem I (Finset.mem_univ j)).trans h_step_hyp_432)) (hI j)
  · have hfix := hA.fixed j (g j)
    calc ConvexMeasureNs2062.convexMeasureDef_34 ((h.W.act.hom (g j)).app Unit (MatrixLinearNs2180 j)) (A j)
        = ConvexMeasureNs2062.convexMeasureDef_34 ((h.W.act.hom (g j)).app Unit (MatrixLinearNs2180 j)) ((h.W.act.hom (g j)).app Unit (A j)) := by
          rw [hfix]
      _ ≤ ConvexMeasureNs2062.convexMeasureDef_34 (MatrixLinearNs2180 j) (A j) :=
          ConvexMeasureNs2062.core_arithmetic_le_of_matrix_lem_52 (OrderHomClass.mono _)
            (fun a => by rw [ConvexMeasureNs826.convex_measure_eq_lem_1920, ConvexMeasureNs826.convex_measure_eq_lem_1920]; exact h.W.prop_fld_1460 _ _ _) _ _
      _ = ConvexMeasureNs2062.convexMeasureDef_34 (A j) (MatrixLinearNs2180 j) := ConvexMeasureNs2062.convex_measure_le_lem_2826 _ _
      _ ≤ _ := (h_le_hyp_12166 j).le
  · have IsPolyCoeffNatDegLePred6 : h.sumDef_304 ((h.W.act.hom (g j)).app Unit (MatrixLinearNs2180 j)) = h.sumDef_304 (MatrixLinearNs2180 j) := by
      simp only [Ext.sumDef_304]
      rw [h.complex_analytic_mem_lem_154, h.deg.act _ _ (h.finrank_prop_lem_20 _ (h_step_hyp_78 j))]
    rw [IsPolyCoeffNatDegLePred6]
    exact (neg_le_abs _).trans
      (Finset.single_le_sum (f := fun i => |h.sumDef_304 (MatrixLinearNs2180 i)|) (fun i _ => abs_nonneg _) (Finset.mem_univ j))

theorem disjoint_card_exists_lem : ∃ c : ℝ, ∀ (x : h.W.M.F) (I₀ : Finset CombinatoricsGraphNs16), x.integrable_integral_eq_of_tendsto_lem = 0 →
    ∃ (φ : h.W.M.F) (J : Finset CombinatoricsGraphNs16), h.ConvexMeasureReductionNs2 φ ∧ φ.integrable_integral_eq_of_tendsto_lem = 0 ∧ ConvexMeasureConeNs26 J φ ∧ Disjoint J I₀ ∧
      ConvexMeasureExactNs φ (8 * (Fintype.card h.D : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem (absDef_564 x)) ∧ ConvexMeasureConeNs14 (x ⊞₂ φ) ∧
      h.height_2 φ ≤ c * norm_integral_eq_of_measurable_lem (absDef_564 x) := by
  classical
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ (Fintype.card h.D : ℝ) := by
    have : 0 < Fintype.card h.D := Fintype.card_pos_iff.mpr h.b.index_nonempty
    exact_mod_cast this
  generalize hd : (Fintype.card h.D : ℝ) = d at core_arithmetic_eq_lem_3242 ⊢
  have core_arithmetic_exists_lem_828 : (0 : ℝ) < d := by linarith
  obtain ⟨k, hk, A, hA⟩ := h.card_le_lem_54
  have abs_exists_lem_270 : (k : ℝ) ≤ d := by rw [← hd]; exact_mod_cast hk
  obtain ⟨artinGaloisDef_1328, hT⟩ := h.disjoint_card_exists_lem_4 hA
  obtain ⟨T, J, -, -, h_step_hyp_1460⟩ := hT ∅
  rw [hd] at h_step_hyp_1460
  set h_step_hyp_36932 := Finset.univ.biUnion J with h_step_hyp_21464
  have h_eq_hyp_126 : convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 h.W.F h_step_hyp_36932 ⊆ h.W.IsAbsExistsPred4 := by
    rintro U ⟨y, a, hy, -, rfl⟩
    exact ⟨y, a, hy, rfl⟩
  have h_eq_hyp_6846 : ∀ j, CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 h.W.F h_step_hyp_36932) Unit (T j) := fun j =>
    ArtinGaloisNs1100.matrix_linear_eq_lem_4282 (disjoint_mem_lem_4 (Finset.subset_biUnion_of_mem J (Finset.mem_univ j))) (h_step_hyp_1460 j).1
  have h_eq_hyp_5880 : ∀ j, h.W.ConvexMeasureNs104 (T j) := fun j => ArtinGaloisNs1100.matrix_linear_eq_lem_4282 h_eq_hyp_126 (h_eq_hyp_6846 j)
  obtain ⟨F, h_step_hyp_10708, hF⟩ := ArtinGaloisNs570.fin_place_abs_le_lem h T h_eq_hyp_5880
  set c' : ℝ := ∑ U ∈ F, |h.sumDef_304 U| with hc'
  have h_poly_hyp_90 : 0 ≤ c' := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h_le_hyp_9360 : ∀ U ∈ F, -h.sumDef_304 U ≤ c' := fun U hU =>
    (neg_le_abs _).trans (Finset.single_le_sum (f := fun U => |h.sumDef_304 U|) (fun _ _ => abs_nonneg _) hU)
  refine ⟨16 * d ^ 2 * c', fun x I₀ hx => ?_⟩
  set θ := norm_integral_eq_of_measurable_lem (absDef_564 x) with hθ
  have h_ne_zero_hyp_2022 : 0 ≤ θ := dist_nonneg
  have hlg : ∀ i, 1 / d ≤ val (A i) := fun i => by
    rw [ConvexMeasureNs826.convex_measure_eq_lem_1920, ← hd]; exact h.card_le_lem_248 _ (hA.fixed i) (hA.ne_bot i)
  have h_eq_hyp_3330 : ∀ i, 0 < val (A i) := fun i => lt_of_lt_of_le (by positivity) (hlg i)
  have h_step_hyp_4210 : ∀ i, 1 ≤ val (A i) * d := fun i => (div_le_iff₀ core_arithmetic_exists_lem_828).1 (hlg i)
  have h_step_hyp_62116 : ∀ i, |tensorLiouvilleDef_126 x (FilteredRingGrading.propIndicator (A i))| ≤ θ := fun i => (h.abs_iff_lem_66 hA x x).2.2 i
  have hb : ∀ i, |tensorLiouvilleDef_126 x (FilteredRingGrading.propIndicator (A i)) / val (A i)| ≤ d * θ := by
    intro i
    rw [abs_div, abs_of_pos (h_eq_hyp_3330 i), div_le_iff₀ (h_eq_hyp_3330 i)]
    calc |tensorLiouvilleDef_126 x (FilteredRingGrading.propIndicator (A i))| ≤ θ * 1 := by rw [mul_one]; exact h_step_hyp_62116 i
      _ ≤ θ * (val (A i) * d) := mul_le_mul_of_nonneg_left  (h_step_hyp_4210 i) h_ne_zero_hyp_2022
      _ = d * θ * val (A i) := by ring
  have artin_galois_le_lem_3434 : ∀ i j, |val (T j ⊓ A i) / val (A i) - (1 : Matrix (Fin k) (Fin k) ℝ) i j| ≤
      ConvexMeasureNs2062.convexMeasureDef_34 (T j) (A j) / val (A i) := by
    intro i j
    have hl := h_eq_hyp_3330 i
    rw [Matrix.one_apply]
    split_ifs with hij
    · subst hij
      have hmono : val (T i ⊓ A i) ≤ val (A i) := ConvexMeasureNs2062.strict.monotone inf_le_right
      have hrel : val (A i) - val (T i ⊓ A i) ≤ ConvexMeasureNs2062.convexMeasureDef_34 (T i) (A i) := by
        have : val (A i) ≤ val (T i ⊔ A i) := ConvexMeasureNs2062.strict.monotone le_sup_right
        unfold ConvexMeasureNs2062.convexMeasureDef_34; linarith
      rw [abs_sub_comm, abs_of_nonneg (by rw [sub_nonneg, div_le_one hl]; exact hmono),
        one_sub_div hl.ne']
      exact div_le_div_of_nonneg_right hrel hl.le
    · rw [sub_zero, abs_of_nonneg (div_nonneg (CoreArithmeticExtendNs4.convex_measure_le_lem_4022 _) hl.le)]
      apply div_le_div_of_nonneg_right _ hl.le
      have hbot : T j ⊓ A i ⊓ A j = ⊥ := by rw [inf_assoc, hA.lin_indep_submodule_disjoint_exists_lem i j hij, inf_bot_eq]
      have absDef_164 := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (T j ⊓ A i) (A j)
      rw [hbot, CoreArithmeticExtendNs4.val_bot] at absDef_164
      have h1 : val (T j ⊓ A i ⊔ A j) ≤ val (T j ⊔ A j) :=
        ConvexMeasureNs2062.strict.monotone (sup_le_sup_right inf_le_left _)
      have h2 : val (T j ⊓ A j) ≤ val (A j) := ConvexMeasureNs2062.strict.monotone inf_le_right
      unfold ConvexMeasureNs2062.convexMeasureDef_34; linarith
  have h_abs_sum_hyp : ∀ i, ∑ j, |(fun i j => val (T j ⊓ A i) / val (A i) : Matrix (Fin k) (Fin k) ℝ) i j -
      (1 : Matrix (Fin k) (Fin k) ℝ) i j| ≤ 1 / 10 := by
    intro i
    have h_abs_hyp_36 : ∀ j, |val (T j ⊓ A i) / val (A i) - (1 : Matrix (Fin k) (Fin k) ℝ) i j| ≤
        d * (1 / (10 * d ^ 2)) := by
      intro j
      refine (artin_galois_le_lem_3434 i j).trans ?_
      rw [div_le_iff₀ (h_eq_hyp_3330 i)]
      calc ConvexMeasureNs2062.convexMeasureDef_34 (T j) (A j) ≤ 1 / (10 * d ^ 2) * 1 := by rw [mul_one]; exact (h_step_hyp_1460 j).2.1
        _ ≤ 1 / (10 * d ^ 2) * (val (A i) * d) := mul_le_mul_of_nonneg_left (h_step_hyp_4210 i) (by positivity)
        _ = d * (1 / (10 * d ^ 2)) * val (A i) := by ring
    calc _ ≤ ∑ _j : Fin k, d * (1 / (10 * d ^ 2)) := Finset.sum_le_sum fun j _ => h_abs_hyp_36 j
      _ = k * (d * (1 / (10 * d ^ 2))) := by simp
      _ ≤ d * (d * (1 / (10 * d ^ 2))) := mul_le_mul_of_nonneg_right abs_exists_lem_270 (by positivity)
      _ = 1 / 10 := by
          have := core_arithmetic_exists_lem_828.ne'
          first | (field_simp; done) | (field_simp; ring)
  obtain ⟨c, h_le_hyp_4490, hc⟩ := CoreArithmeticNs2714.sum_eq_lem_276 _ h_abs_sum_hyp
    (fun i => tensorLiouvilleDef_126 x (FilteredRingGrading.propIndicator (A i)) / val (A i)) (mul_nonneg core_arithmetic_exists_lem_828.le h_ne_zero_hyp_2022) hb
  set cc : Fin k → ℝ≥0 := fun j => ⟨c j, (hc j).1⟩ with hcc
  have h_step_hyp_5162 : ∀ j, (cc j : ℝ) = c j := fun j => rfl
  set matrix_linear_iff_lem_150 : h.W.M.F := core_arithmetic_prop_lem_1546 Finset.univ fun j => cc j • FilteredRingGrading.propIndicator (T j) with h_step_hyp_18436
  have h_step_hyp_49200 : ∀ z : h.W.M.F, tensorLiouvilleDef_126 (0 : h.W.M.F) z = 0 := fun z => by
    simp [CoreArithmeticNs3666.tensorLiouvilleDef_126, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem, dist_comm]
  have h_eq_hyp_932 : ∀ i, tensorLiouvilleDef_126 matrix_linear_iff_lem_150 (FilteredRingGrading.propIndicator (A i)) = -tensorLiouvilleDef_126 x (FilteredRingGrading.propIndicator (A i)) + 2 * (d * θ) * val (A i) := by
    intro i
    rw [h_step_hyp_18436, ArtinGaloisNs1100.sum_mem_lem_2168 (fun y => tensorLiouvilleDef_126 y (FilteredRingGrading.propIndicator (A i))) (h_step_hyp_49200 _)
      (fun y z => (h.abs_iff_lem_66 hA y z).2.1 i)]
    have hi := h_le_hyp_4490 i
    beta_reduce at hi
    simp only [convex_measure_eq_lem_1146, FilteredRingGrading.convex_measure_eq_lem_1918, h_step_hyp_5162]
    have hl := (h_eq_hyp_3330 i).ne'
    have : ∑ j, c j * val (T j ⊓ A i) =
        val (A i) * ∑ j, val (T j ⊓ A i) / val (A i) * c j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; field_simp
    rw [this, hi]
    first | (field_simp; done) | (field_simp; ring)
  have h_sum_hyp_348 : ∑ i, val (A i) = 1 := by
    have := hA.sum ⊤
    simp only [top_inf_eq] at this
    have hm1 : ConvexMeasureNs826.matrixLinearDef_900 (⊤ : h.W.M.Sub Unit) = 1 := h.W.mass
    simp only [ConvexMeasureNs826.convex_measure_eq_lem_1920]
    rw [this, hm1]
  have hμ : matrix_linear_iff_lem_150.integrable_integral_eq_of_tendsto_lem = 2 * (d * θ) := by
    rw [← ArtinGaloisNs1580.sum_eq_lem_644 h hA matrix_linear_iff_lem_150]
    simp only [h_eq_hyp_932, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, h_sum_hyp_348,
      ArtinGaloisNs1580.sum_eq_lem_644 h hA x, hx]
    ring
  have h_sum_hyp_240 : ∑ j, (cc j : ℝ) ≤ 4 * d ^ 2 * θ := by
    calc ∑ j, (cc j : ℝ) ≤ ∑ _j : Fin k, 4 * (d * θ) := Finset.sum_le_sum fun j _ => (hc j).2
      _ = k * (4 * (d * θ)) := by simp
      _ ≤ d * (4 * (d * θ)) := mul_le_mul_of_nonneg_right abs_exists_lem_270 (by positivity)
      _ = 4 * d ^ 2 * θ := by ring
  obtain ⟨hr0, hr1⟩ := ArtinGaloisNs2380.sum_le_lem_744 h T cc
  have h_step_hyp_30666 : h.ConvexMeasureReductionNs2 matrix_linear_iff_lem_150 := by
    unfold Ext.ConvexMeasureReductionNs2
    exact ⟨F.finite_toSet.subset (by rintro _ ⟨a, rfl⟩; exact hF cc a), fun a => h_step_hyp_10708 _ (hF cc a)⟩
  have h_mem_hyp_3636 : matrix_linear_iff_lem_150.matrix_linear_eq_lem_3254 = ((1 : ℝ≥0) • matrix_linear_iff_lem_150).convex_measure_eq_lem_126 (-matrix_linear_iff_lem_150.integrable_integral_eq_of_tendsto_lem) := by rw [one_smul]; rfl
  have h_step_hyp_31564 : h.ConvexMeasureReductionNs2 matrix_linear_iff_lem_150.matrix_linear_eq_lem_3254 := by rw [h_mem_hyp_3636]; exact h.convex_measure_lt_lem_70 1 _ h_step_hyp_30666
  have h_sum_hyp_258 : PlacedTensorLiouville.mass_2 (h.W.M.Sub Unit) = 1 := by rw [ConvexMeasureNs826.sum_mem_lem_2074]; exact h.W.mass
  have h_step_hyp_63222 : ∀ t, matrix_linear_iff_lem_150.matrix_linear_eq_lem_3254.step t = matrix_linear_iff_lem_150.step (t + 2 * (d * θ)) := fun t => by
    rw [h_mem_hyp_3636, one_smul, FilteredRingGrading.convex_measure_eq_zero_lem_412, hμ, sub_neg_eq_add]
  have hD := closed_abs_eq_lem_16 (W := h.W) (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 h.W.F h_step_hyp_36932)
  have h_step_hyp_10664 : ConvexMeasureConeNs26 h_step_hyp_36932 matrix_linear_iff_lem_150.matrix_linear_eq_lem_3254 := by
    apply convex_measure_prop_lem_890
    intro t
    rw [h_step_hyp_63222]
    rw [h_step_hyp_18436]
    exact ArtinGaloisNs1100.artin_galois_mem_of_galois_lem h hD _ (fun j t => hD.convex_measure_eq_lem_7182 (cc j)
      (ArtinGaloisNs1100.artin_galois_mem_lem_864 hD
        (ConvexMeasureNs826.convex_measure_exists_lem_152 (M := h.W.M) (𝒰 := convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 h.W.F h_step_hyp_36932) (h_eq_hyp_6846 j))) t) _
  obtain ⟨g, I', h_step_hyp_48038, h_le_hyp_15262⟩ := disjoint_exists_lem_6 h_step_hyp_36932 I₀
  refine ⟨g • matrix_linear_iff_lem_150.matrix_linear_eq_lem_3254, I', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ConvexMeasureNs210.convex_measure_eq_lem_14]; exact h.convex_measure_eq_lem_7216 g h_step_hyp_31564
  · rw [ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs210.convex_measure_eq_lem_6816]; exact FilteredRingGrading.convex_measure_eq_zero_lem_532 h_sum_hyp_258 matrix_linear_iff_lem_150
  · have := ConvexMeasureConeNs26.convex_measure_eq_lem_6174 (I := ∅) (by simpa using h_step_hyp_10664) h_le_hyp_15262 (Finset.disjoint_empty_left _)
    simpa using this
  · exact Finset.disjoint_of_subset_right Finset.subset_union_right h_step_hyp_48038
  · unfold ConvexMeasureExactNs
    refine ⟨?_, fun a ha => ?_⟩
    · have h4 : (0 : ℝ) ≤ 4 * d - 1 := by linarith
      have hle : -(8 * d ^ 2 * θ) + 2 * (d * θ) ≤ 0 := by
        nlinarith [mul_nonneg core_arithmetic_exists_lem_828.le h_ne_zero_hyp_2022, mul_nonneg (mul_nonneg core_arithmetic_exists_lem_828.le h_ne_zero_hyp_2022) h4]
      rw [convex_measure_mem_lem_412, h_step_hyp_63222, hr0 _ hle, map_top]
    · have hlt : ∑ j, (cc j : ℝ) < a + 2 * (d * θ) := by
        nlinarith [h_sum_hyp_240, ha, mul_nonneg (sq_nonneg d) h_ne_zero_hyp_2022, mul_nonneg core_arithmetic_exists_lem_828.le h_ne_zero_hyp_2022]
      rw [convex_measure_mem_lem_412, h_step_hyp_63222, hr1 _ hlt, map_bot]
  · refine (h.abs_iff_lem_66 hA (x ⊞₂ g • matrix_linear_iff_lem_150.matrix_linear_eq_lem_3254) x).1.2 fun i => ?_
    have hfix : g • FilteredRingGrading.propIndicator (A i) = FilteredRingGrading.propIndicator (A i) := by
      refine FilteredRingGrading.ext (funext fun t => ?_)
      rw [convex_measure_mem_lem_412, FilteredRingGrading.convex_measure_le_lem_1502]
      split_ifs
      · exact map_top ((h.W.act.hom g).app Unit)
      · exact hA.fixed i g
      · exact map_bot ((h.W.act.hom g).app Unit)
    have ideal_iff_lem_88 : tensorLiouvilleDef_126 (g • matrix_linear_iff_lem_150.matrix_linear_eq_lem_3254) (FilteredRingGrading.propIndicator (A i)) = tensorLiouvilleDef_126 matrix_linear_iff_lem_150.matrix_linear_eq_lem_3254 (FilteredRingGrading.propIndicator (A i)) := by
      conv_lhs => rw [← hfix]
      rw [ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs210.convex_measure_eq_lem_6266]
    rw [(h.abs_iff_lem_66 hA x (g • matrix_linear_iff_lem_150.matrix_linear_eq_lem_3254)).2.1 i, ideal_iff_lem_88, FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.convex_measure_eq_lem_1172, FilteredRingGrading.convex_measure_eq_lem_3758, h_eq_hyp_932, hμ]
    ring
  · rw [ConvexMeasureNs210.convex_measure_eq_lem_14, h.convex_measure_eq_lem_6412 g h_step_hyp_31564, h_mem_hyp_3636, h.convex_measure_exists_lem_176, NNReal.coe_one, one_mul]
    have h_step_hyp_14068 : 0 ≤ ∑ j, (cc j : ℝ) := Finset.sum_nonneg fun j _ => (cc j).2
    have hR : ConvexMeasureExactNs matrix_linear_iff_lem_150 (∑ j, (cc j : ℝ)) := by
      unfold ConvexMeasureExactNs
      exact ⟨hr0 _ (neg_nonpos.2 h_step_hyp_14068), fun a ha => hr1 a ha⟩
    refine (ConvexMeasureNs2098.convex_measure_le_lem_3092 h matrix_linear_iff_lem_150 h_step_hyp_30666 h_step_hyp_14068 h_poly_hyp_90 hR fun a => h_le_hyp_9360 _ (hF cc a)).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right h_sum_hyp_240 h_poly_hyp_90, mul_nonneg (mul_nonneg (sq_nonneg d) h_ne_zero_hyp_2022) h_poly_hyp_90]

end Ext

end AnalyticZeroFree.Field
