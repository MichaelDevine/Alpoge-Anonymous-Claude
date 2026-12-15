module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Exp50
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinearEqPart6
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart82
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureIffPart5
import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
import Proofs.CombinatoricsGraph.MatrixLinearNs370ConjPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal

namespace AnalyticZeroFree.Field.ArtinGaloisNs916
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def artinGaloisDef_198 (h : ConvexMeasureReductionNs L) : h.ConvexMeasureNs := ⟨∅, fun _ => Chain2.o, fun p => (h.norm_iff_lem p).convex_measure_eq_zero_lem_570⟩

theorem artin_galois_le_lem_1606 (h : ConvexMeasureReductionNs L) (y : h.W.M.F) : h.logSumDef_14 (artinGaloisDef_198 h) y = h.height_2 y := by
  simp [ConvexMeasureReductionNs.logSumDef_14, artinGaloisDef_198]

theorem artin_galois_prop_lem_1906 {M : Type} [CoreArithmeticExtendNs4 M] {y : FilteredRingGrading M} {δ R : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 1 ≤ n)
    (h : ConvexMeasureNs1194 y (n * δ) R) : ConvexMeasureNs1194 y δ R := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun a => ?_, h2, h3⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnd : 0 < (n : ℝ) * δ := mul_pos hn' hδ
  have witt_subspace_le_of_fin_place_ideal_lem_2 : a ≤ δ * ⌈a / δ⌉ := by
    have := Int.le_ceil (a / δ)
    rwa [div_le_iff₀ hδ, mul_comm] at this
  have matrix_linear_le_lem_2210 : δ * ⌈a / δ⌉ ≤ (n * δ) * ⌈a / (n * δ)⌉ := by
    have hc : a / (n * δ) ≤ ⌈a / (n * δ)⌉ := Int.le_ceil _
    have hc' : a / δ ≤ ((n * ⌈a / (n * δ)⌉ : ℤ) : ℝ) := by
      push_cast
      rw [div_le_iff₀ hnd] at hc
      rw [div_le_iff₀ hδ]
      nlinarith
    have := Int.ceil_le.2 hc'
    have h' : ((⌈a / δ⌉ : ℤ) : ℝ) ≤ ((n * ⌈a / (n * δ)⌉ : ℤ) : ℝ) := by exact_mod_cast this
    push_cast at h'
    nlinarith
  apply le_antisymm
  · rw [h1 a]
    exact y.anti matrix_linear_le_lem_2210
  · exact y.anti witt_subspace_le_of_fin_place_ideal_lem_2

theorem artin_galois_prop_lem_1116 {M : Type} [CoreArithmeticExtendNs4 M] {y : FilteredRingGrading M} {δ R : ℝ} (h : ConvexMeasureNs1194 y δ R) {t : ℝ≥0} (ht : 0 < t) :
    ConvexMeasureNs1194 (t • y) (t * δ) (t * R) := by
  obtain ⟨h1, h2, h3⟩ := h
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have matrix_linear_exists_lem_1318 : t ≠ 0 := ht.ne'
  have htp : (0 : ℝ) < t := by exact_mod_cast ht
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [FilteredRingGrading.convex_measure_eq_lem_7182 matrix_linear_exists_lem_1318, FilteredRingGrading.convex_measure_eq_lem_7182 matrix_linear_exists_lem_1318, h1 (a / t), div_div, mul_assoc, mul_div_cancel_left₀ _ ht']
  · rw [FilteredRingGrading.convex_measure_eq_lem_7182 matrix_linear_exists_lem_1318, neg_div, mul_div_cancel_left₀ _ ht', h2]
  · rw [FilteredRingGrading.convex_measure_eq_lem_7182 matrix_linear_exists_lem_1318]
    apply h3
    rw [gt_iff_lt, lt_div_iff₀ htp, mul_comm]
    exact ha

theorem convex_measure_eq_lem_1128 (h : Ext L) (g : SchemesCurvesNs400 CombinatoricsGraphNs16) {y : h.W.M.F} {δ R : ℝ} (hy : ConvexMeasureNs1194 y δ R) :
    ConvexMeasureNs1194 (h.W.matrix_linear_eq_lem_120 g y) δ R := by
  obtain ⟨h1, h2, h3⟩ := hy
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [ConvexMeasureNs210.convex_measure_eq_lem_2926, ConvexMeasureNs210.convex_measure_eq_lem_2926, ← h1 a]
  · rw [ConvexMeasureNs210.convex_measure_eq_lem_2926, h2]; simp
  · rw [ConvexMeasureNs210.convex_measure_eq_lem_2926, h3 a ha]; simp

theorem artin_galois_prop_lem_1808 {h : Ext L} {K K' : Finset CombinatoricsGraphNs16} {x x' : h.W.M.F} (hx : ConvexMeasureConeNs26 K x)
    (hx' : ConvexMeasureConeNs26 K' x') : ConvexMeasureConeNs26 (K ∪ K') (x ⊞₂ x') := by
  intro g I' hg hd
  have e := hx.mono Finset.subset_union_left g I' hg hd
  have e' := hx'.mono Finset.subset_union_right g I' hg hd
  rw [ConvexMeasureNs210.convex_measure_eq_lem_14] at e e' ⊢
  rw [ConvexMeasureNs210.convex_measure_eq_lem_4974, e, e']

theorem artin_galois_prop_lem_1894 {h : Ext L} {K : Finset CombinatoricsGraphNs16} {x : h.W.M.F} (hx : ConvexMeasureConeNs26 K x) (c : ℝ≥0) :
    ConvexMeasureConeNs26 K (c • x) := by
  intro g I' hg hd
  have e := hx g I' hg hd
  rw [ConvexMeasureNs210.convex_measure_eq_lem_14] at e ⊢
  rw [ConvexMeasureNs210.convex_measure_eq_lem_4068, e]

theorem matrix_linear_eq_lem_4162 {h : Ext L} (x : h.W.M.F) : (1 / 2 : ℝ≥0) • (x ⊞₂ x) = x := by
  rw [convex_measure_eq_lem_5054, convex_measure_mem_lem_142]
  norm_num

theorem artin_galois_eq_lem_8338 {h : Ext L} (x : h.W.M.F) : (2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • x) = x := by
  rw [smul_smul]
  norm_num

theorem artin_galois_eq_lem_3140 {h : Ext L} (x : h.W.M.F) : x ⊞₂ x = (2 : ℝ≥0) • x := by
  have e := convex_measure_mem_lem_142 (1 : ℝ≥0) 1 x
  rw [one_smul] at e
  rw [e]
  norm_num

end AnalyticZeroFree.Field.ArtinGaloisNs916

namespace AnalyticZeroFree.Field.ArtinGaloisNs952
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

theorem core_arithmetic_le_of_inj_lem_6 : ∃ C : ℝ, ∀ (MatrixLinearNs1282 v : h.W.M.F) (R₁ R₂ δ δ' : ℝ) (m : ℕ) (J' K I' : Finset CombinatoricsGraphNs16),
    h.ConvexMeasureReductionNs2 MatrixLinearNs1282 → ConvexMeasureNs1194 MatrixLinearNs1282 δ R₁ → MatrixLinearNs370.ConvexMeasureConeNs26 J' MatrixLinearNs1282 → h.ConvexMeasureReductionNs2 v → ConvexMeasureNs1194 v δ' R₂ →
    MatrixLinearNs370.ConvexMeasureConeNs26 K v → Disjoint K (J' ∪ I') → 1 ≤ m → δ = m * δ' → 0 < δ' → δ ≤ 1 → 1 ≤ R₁ → 1 ≤ R₂ →
    ∃ (v' : h.W.M.F) (K' : Finset CombinatoricsGraphNs16), h.ConvexMeasureReductionNs2 v' ∧ ConvexMeasureNs1194 v' (δ' / 2) R₂ ∧ MatrixLinearNs370.ConvexMeasureConeNs26 K' v' ∧
      Disjoint K' (J' ∪ I') ∧ MatrixLinearNs370.absDef_564 v' = MatrixLinearNs370.absDef_564 v ∧
      norm_integral_eq_of_measurable_lem v' ^ 2 = (norm_integral_eq_of_measurable_lem v ^ 2 + norm_integral_eq_of_measurable_lem (MatrixLinearNs370.absDef_564 v) ^ 2) / 2 ∧
      h.height_2 (MatrixLinearNs1282 ⊞₂ v') ≤ h.height_2 (MatrixLinearNs1282 ⊞₂ v) + C * (R₁ + R₂) * Real.log (2 * (R₁ + R₂) / δ') := by
  classical
  obtain ⟨artinGaloisDef_92, h_eq_hyp_5226⟩ := h.expDef_50
  set matrix_linear_eq_lem_4104 := max artinGaloisDef_92 0 with h_step_hyp_37664
  have hB0 : h.IsLogLePred24 matrix_linear_eq_lem_4104 := h_eq_hyp_5226 matrix_linear_eq_lem_4104 (le_max_left _ _)
  refine ⟨matrix_linear_eq_lem_4104 / 2, ?_⟩
  intro MatrixLinearNs1282 v R₁ R₂ δ δ' m J' K I' h_step_hyp_61868 h_step_hyp_17578 h_step_hyp_19952 h_step_hyp_31844 h_eq_hyp_2232 h_step_hyp_7498 hdisj hm hδ prop_fld_1140 hδ1 hR₁ hR₂
  obtain ⟨g, K₂, hK₂, hex⟩ := MatrixLinearNs370.disjoint_exists_lem_6 K (J' ∪ I')
  have h_eq_hyp_9790 := (MatrixLinearNs370.CombinatoricsGraphNs702.renaming hex).1
  set w := g • v with h_step_hyp_24272
  have h_step_hyp_42532 : w = h.W.matrix_linear_eq_lem_120 g v := ConvexMeasureNs210.convex_measure_eq_lem_14 h.W g v
  have h_step_hyp_40286 : h.ConvexMeasureReductionNs2 w := h_step_hyp_42532 ▸ h.convex_measure_eq_lem_7216 g h_step_hyp_31844
  have h_mem_hyp_3364 : ConvexMeasureNs1194 w δ' R₂ := h_step_hyp_42532 ▸ ArtinGaloisNs916.convex_measure_eq_lem_1128 h.toExt g h_eq_hyp_2232
  have hwK : MatrixLinearNs370.ConvexMeasureConeNs26 K₂ w := by
    have e := MatrixLinearNs370.ConvexMeasureConeNs26.convex_measure_eq_lem_6174 (I := ∅) (by simpa using h_step_hyp_7498) hex (by simp)
    simpa using e
  have h_disjoint_hyp_50 : Disjoint K K₂ := (hK₂.mono_right Finset.subset_union_left).symm
  have h_le_hyp_3272 : Disjoint J' (K ∪ K₂) := by
    refine Finset.disjoint_union_right.2 ⟨?_, ?_⟩
    · exact (hdisj.mono_right Finset.subset_union_left).symm
    · exact (hK₂.mono_right (fun x hx => Finset.mem_union_right _ (Finset.mem_union_left _ hx))).symm
  set v' := (1 / 2 : ℝ≥0) • (v ⊞₂ w) with h_step_hyp_32566
  have hvw : v ⊞₂ w = (2 : ℝ≥0) • v' := (ArtinGaloisNs916.artin_galois_eq_lem_8338 (v ⊞₂ w)).symm
  have h_step_hyp_5088 : h.ConvexMeasureReductionNs2 v' := by
    have e := h.convex_measure_lt_lem_70 (1 / 2 : ℝ≥0) 0 (h.abs_le_lem_2318 h_step_hyp_31844 h_step_hyp_40286)
    simp only [FilteredRingGrading.convex_measure_eq_lem_2798] at e
    exact e
  have h_step_hyp_2208 : MatrixLinearNs370.ConvexMeasureConeNs26 (K ∪ K₂) v' := ArtinGaloisNs916.artin_galois_prop_lem_1894 (ArtinGaloisNs916.artin_galois_prop_lem_1808 h_step_hyp_7498 hwK) _
  have hp := h.toExt.artin_galois_eq_lem_348 v w (1 / 2) g
  have h_eq_hyp_6708 : MatrixLinearNs370.absDef_564 w = MatrixLinearNs370.absDef_564 v := (h.toExt.artin_galois_eq_lem_348 v v 0 g).2.2.2
  have h_step_hyp_34822 : MatrixLinearNs370.absDef_564 v' = MatrixLinearNs370.absDef_564 v := by
    rw [h_step_hyp_32566, (h.toExt.artin_galois_eq_lem_348 (v ⊞₂ w) v (1 / 2) g).2.2.1, (h.toExt.artin_galois_eq_lem_348 v w 0 g).2.1, h_eq_hyp_6708,
      ArtinGaloisNs916.matrix_linear_eq_lem_4162]
  have mvpoly_poly_tot_deg_le_lem_206 := h.toExt.artin_galois_prop_lem_18 K K₂ h_disjoint_hyp_50 v v w w h_step_hyp_7498 h_step_hyp_7498 hwK hwK
  have h_step_hyp_41738 : norm_integral_eq_of_measurable_lem w ^ 2 = norm_integral_eq_of_measurable_lem v ^ 2 := by
    rw [← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, h_step_hyp_42532, ConvexMeasureNs210.convex_measure_eq_lem_6266]
  have hip : tensorLiouvilleDef_126 v w = norm_integral_eq_of_measurable_lem (MatrixLinearNs370.absDef_564 v) ^ 2 := by
    rw [mvpoly_poly_tot_deg_le_lem_206.2.1, h_eq_hyp_6708, convex_measure_eq_zero_lem_266]
  refine ⟨v', K ∪ K₂, h_step_hyp_5088, ?_, h_step_hyp_2208, ?_, h_step_hyp_34822, ?_, ?_⟩
  ·
    have e := ArtinGaloisNs916.artin_galois_prop_lem_1116 (ConvexMeasureNs1194.box prop_fld_1140 h_eq_hyp_2232 h_mem_hyp_3364) (t := (1 / 2 : ℝ≥0)) (by norm_num)
    convert e using 2
    · push_cast; ring
    · push_cast; ring
  · exact Finset.disjoint_union_left.2 ⟨hdisj, hK₂.mono_right Finset.subset_union_right⟩
  ·
    rw [h_step_hyp_32566, convex_measure_eq_lem_6884, mul_pow, convex_measure_le_lem_3988, h_step_hyp_41738, hip]
    push_cast
    ring
  ·
    have h_step_hyp_2866 : g • MatrixLinearNs1282 = MatrixLinearNs1282 := h_step_hyp_19952 g (K ∪ K₂) h_eq_hyp_9790 h_le_hyp_3272
    set a := MatrixLinearNs1282 ⊞₂ v with h_step_hyp_44200
    have haF : h.ConvexMeasureReductionNs2 a := h.abs_le_lem_2318 h_step_hyp_61868 h_step_hyp_31844
    have hga : g • a = MatrixLinearNs1282 ⊞₂ w := by
      rw [h_step_hyp_44200, ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs210.convex_measure_eq_lem_4974, ← ConvexMeasureNs210.convex_measure_eq_lem_14, ← ConvexMeasureNs210.convex_measure_eq_lem_14, h_step_hyp_2866]
    have h_step_hyp_19344 : h.ConvexMeasureReductionNs2 (g • a) := by rw [ConvexMeasureNs210.convex_measure_eq_lem_14]; exact h.convex_measure_eq_lem_7216 g haF
    have h_step_hyp_56306 : δ' ≤ δ := by
      rw [hδ]; have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
    have h_step_hyp_62808 : ConvexMeasureNs1194 MatrixLinearNs1282 δ' R₁ := ArtinGaloisNs916.artin_galois_prop_lem_1906 prop_fld_1140 hm (hδ ▸ h_step_hyp_17578)
    have haM : ConvexMeasureNs1194 a δ' (R₁ + R₂) := ConvexMeasureNs1194.box prop_fld_1140 h_step_hyp_62808 h_eq_hyp_2232
    have h_step_hyp_32368 : ConvexMeasureNs1194 (g • a) δ' (R₁ + R₂) := by
      rw [ConvexMeasureNs210.convex_measure_eq_lem_14]; exact ArtinGaloisNs916.convex_measure_eq_lem_1128 h.toExt g haM
    have prod_prop_lem := hB0 a (g • a) δ' (R₁ + R₂) prop_fld_1140 (by linarith) haF h_step_hyp_19344 haM h_step_hyp_32368 (ArtinGaloisNs916.artinGaloisDef_198 h) ∅
      (by simp)
    simp only [Finset.sum_empty, add_zero, ArtinGaloisNs916.artin_galois_le_lem_1606] at prod_prop_lem
    have h_step_hyp_9516 : h.height_2 (g • a) = h.height_2 a := by rw [ConvexMeasureNs210.convex_measure_eq_lem_14]; exact h.convex_measure_eq_lem_6412 g haF
    have hvw' : MatrixLinearNs370.ConvexMeasureConeNs26 (K ∪ K₂) v := h_step_hyp_7498.mono Finset.subset_union_left
    have hww' : MatrixLinearNs370.ConvexMeasureConeNs26 (K ∪ K₂) w := hwK.mono Finset.subset_union_right
    have core_arithmetic_eq_of_has_deriv_lem_2 : a ⊞₂ g • a = (2 : ℝ≥0) • (MatrixLinearNs1282 ⊞₂ v') := by
      rw [hga, h_step_hyp_44200, (h.toExt.artin_galois_prop_lem_18 J' (K ∪ K₂) h_le_hyp_3272 MatrixLinearNs1282 MatrixLinearNs1282 v w h_step_hyp_19952 h_step_hyp_19952 hvw' hww').1, hvw,
        ArtinGaloisNs916.artin_galois_eq_lem_3140, ← convex_measure_eq_lem_5054]
    have h2 : h.height_2 (a ⊞₂ g • a) = 2 * h.height_2 (MatrixLinearNs1282 ⊞₂ v') := by
      rw [core_arithmetic_eq_of_has_deriv_lem_2]
      have e := h.convex_measure_exists_lem_176 (2 : ℝ≥0) 0 (MatrixLinearNs1282 ⊞₂ v')
      simp only [FilteredRingGrading.convex_measure_eq_lem_2798] at e
      exact_mod_cast e
    rw [h2, h_step_hyp_9516] at prod_prop_lem
    have e : matrix_linear_eq_lem_4104 / 2 * (R₁ + R₂) * Real.log (2 * (R₁ + R₂) / δ') =
        matrix_linear_eq_lem_4104 * (R₁ + R₂) * Real.log (2 * (R₁ + R₂) / δ') / 2 := by ring
    rw [e]
    linarith

end AnalyticZeroFree.Field.ArtinGaloisNs952
