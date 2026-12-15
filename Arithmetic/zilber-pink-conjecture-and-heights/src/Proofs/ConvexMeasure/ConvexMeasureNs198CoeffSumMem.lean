module
public import Proofs.MatrixLinear.MatrixLinearNs370MonoPart3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs198
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs198 (convex_measure_eq_lem_380 zmod_ne_zero_lem_2 convex_measure_mem_of_supp_zmod_lem lin_indep_integral_zmod_eq_zero_lem_2 convex_measure_eq_lem_5012 convexMeasureDef_736)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs198
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122
export _root_.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122 (convex_measure_eq_of_zmod_lem_86)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2728
export _root_.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2728 (zmod_eq_of_lin_indep_lem_2)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2728
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (matrix_linear_ne_zero_lem convex_measure_ne_zero_lem_190 matrix_linear_eq_of_lin_indep_zmod_lem_18 convex_measure_eq_lem_3466 convex_measure_iff_lem_304 IsConvexMeasureIffPred24)
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (convex_measure_exists_lem_258 convex_measure_eq_lem_5760 absZmodDef_34 matrix_linear_ne_zero_of_zmod_lem_20)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs524
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {ι ι' : ℕ ↪ ℕ}

theorem coeff_sum_mem_lem_34 {n : ℕ} {d : ArtinGaloisStruct14 p} (hd : IsSuppSubsetPred2 p n d) :
    sum_eq_lem_32 p ι d = fun ω => ∑ α : Fin n, d α * artinGaloisDef_50 p (ι α) ω := by
  funext ω
  exact (Finsupp.sum_of_support_subset d hd _ (by simp)).trans (Finset.sum_range _)
theorem supp_eventually_lem_8 (d : ArtinGaloisStruct14 p) : ∀ᶠ n in atTop, IsSuppSubsetPred2 p n d :=
  ((eventually_all_finset _).2 fun l _ => eventually_gt_atTop l).mono fun _ h l hl =>
    Finset.mem_range.2 (h l hl)
omit [Fact p.Prime] in
theorem disjoint_prop_lem_12 {s : Finset ℕ} {I : Finset CombinatoricsGraphNs16} (h : ∀ l ∈ s, val_iff_lem_8 p (ι l) ∉ I) :
    Disjoint (core_arithmetic_le_lem_6 p ι s) I :=
  by simpa [core_arithmetic_le_lem_6, Finset.disjoint_left] using h
omit [Fact p.Prime] in
theorem inj_eventually_lem (ι : ℕ ↪ ℕ) (I : Finset CombinatoricsGraphNs16) : ∀ᶠ l in atTop, val_iff_lem_8 p (ι l) ∉ I := by
  rw [← Nat.cofinite_eq_atTop]
  exact Tendsto.eventually (f := fun l => val_iff_lem_8 p (ι l)) (Function.Injective.tendsto_cofinite
    ((Prod.mk_right_injective _).comp ι.injective)) I.eventually_cofinite_notMem
theorem matrix_le_of_card_lem_4 (ι : ℕ ↪ ℕ) {n : ℕ} {B : WittSubspaceNs122} {E : Fin n → towerBound → ZMod p}
    (hE : MatrixLinearNs1134 fun ω α => E α ω) (hB : B.Is fun ω α => E α ω) : ∃ g : convexMeasureDef_312,
      (∀ d, IsSuppSubsetPred2 p n d → convex_measure_eq_lem_1760 g (sum_eq_lem_32 p ι d) = fun ω => ∑ α : Fin n, d α * E α ω) ∧
        g • convexMeasureDef_424 W (core_arithmetic_le_lem_6 p ι (Finset.range n)) = B.mvpoly_poly_eq_lem_14 W := by
  obtain ⟨g, hg, polynomial_rings_iff_lem_290⟩ := WittSubspaceNs122.convex_measure_eq_of_zmod_lem_86 polynomial_rings_le_lem_14 hB hE (Fin.valEmbedding.trans ι)
  refine ⟨g, fun d hd => ?_, ?_⟩
  · rw [coeff_sum_mem_lem_34 hd]
    funext ω
    exact Finset.sum_congr rfl fun α _ => congrArg (d α * ·) (congrFun (hg α) ω)
  · have : core_arithmetic_le_lem_6 p ι (Finset.range n) =
        Finset.univ.image fun α : Fin n => val_iff_lem_8 p (Fin.valEmbedding.trans ι α) := by
      ext; simp [core_arithmetic_le_lem_6, Fin.exists_iff]
    rw [this]
    exact WittSubspaceNs122.convex_measure_eq_lem_6070 polynomial_rings_iff_lem_290
theorem convex_measure_eventually_lem_112 {d : ArtinGaloisStruct14 p} (hd : d ≠ 0) : ∃ g : MatrixLinearNs2728 p, g.1 (e p 0) = d := by
  obtain ⟨φ, hφ, h⟩ := matrix_linear_eq_of_lin_indep_zmod_lem_18 ![d] (linearIndependent_unique_iff.2 hd)
  obtain ⟨g, hg⟩ := MatrixLinearNs2728.zmod_eq_of_lin_indep_lem_2 ![d] φ hφ h
  exact ⟨g, by simpa using (hg 0).1⟩
theorem convex_measure_eq_lem_5646 : ConvexMeasureNs1140 p 1 := ConvexMeasureNs1140.const 1
variable [W.IsDense]
def convex_measure_nonempty_lem_14 (W : primeZmodDef_40 p) [W.IsDense] (ι : ℕ ↪ ℕ) : ConvexMeasureNs198 p W.M where
  M₀ := W.M
  mass := W.mass
  a := arithmeticAction W ι
  X := convexMeasureDef_638 W ι
  B := (convex_measure_ne_zero_lem_190 W.mass (convexMeasureDef_638 W ι)).some
  φ := CoreArithmeticNs170.Hom.polynomial_rings_eq_lem_6 _
  matrixLinearDef_900 _ _ _ := rfl
theorem convex_measure_ne_zero_lem_194 {d : ArtinGaloisStruct14 p} (hd : d ≠ 0) : (convex_measure_nonempty_lem_14 W ι).F 1 d = IsMvpolyPolyIdealEqZeroPred12 W (sum_eq_lem_32 p ι d) :=
  ConvexMeasureNs198.convex_measure_eq_lem_380 _ hd
theorem convex_measure_eq_lem_4720 {φ : PolynomialRingsNs232 p} (h₀ : φ ≠ 0) {s : Finset ℕ} (hs : ConvexMeasureNs78 s φ) :
    (convex_measure_nonempty_lem_14 W ι).H 1 φ = IsMatrixLinearIffPred128 W ι s φ :=
  (ConvexMeasureNs198.zmod_ne_zero_lem_2 _ (hs.matrix_linear_eq_lem_8790 h₀)).trans (matrix_linear_eq_lem_3522 hs)
variable {γ γ' : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ)
include hγ
theorem convex_measure_ne_zero_lem_210 (g : MatrixLinearNs2728 p) {d : ArtinGaloisStruct14 p} (hd : d ≠ 0) :
    core_arithmetic_eq_lem_22754 ι g • (convex_measure_nonempty_lem_14 W ι).F γ d = (convex_measure_nonempty_lem_14 W ι).F γ (g.1 d) := by
  unfold ConvexMeasureNs198.F
  rw [dif_pos hγ, dif_pos hγ]
  exact ((convex_measure_nonempty_lem_14 W ι).B.convex_measure_ne_zero_lem_166 ⟨γ, hγ⟩).prop_fld_178 g d hd
theorem convex_measure_eq_lem_5438 {d₀ : ArtinGaloisStruct14 p} (h₀ : d₀ ≠ 0) : ConvexMeasureConeNs2 (sum_eq_lem_32 p ι d₀) ((convex_measure_nonempty_lem_14 W ι).F γ d₀) := by
  intro g hg
  obtain ⟨I, hI⟩ := g.2
  obtain ⟨i, hi, log_eventually_lem_8⟩ :=
    ((supp_eventually_lem_8 d₀).and (eventually_forall_ge_atTop.2 (inj_eventually_lem ι I))).exists
  refine ConvexMeasureNs198.convex_measure_mem_of_supp_zmod_lem _ (abs_mem_lem_334 {g}) i d₀ h₀ hi (fun c d hd hd' => ?_)
    (fun φ hφ h_eq_hyp_890 => ?_) hγ g (Set.mem_singleton g)
  · have ne : c • d₀ + d ≠ 0 := by
      obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hd
      have h0 : d₀ l = 0 := Finsupp.notMem_support_iff.1 fun h =>
        (Finset.mem_range.1 (hi h)).not_ge (hd' l hl)
      intro h
      exact Finsupp.mem_support_iff.1 hl (by simpa [h0] using DFunLike.congr_fun h l)
    rintro g rfl
    rw [convex_measure_ne_zero_lem_194 ne, convex_measure_eq_lem_5350 _ (matrix_linear_eq_lem_1866 _)]
    have h_diff_on_diff_hyp_6 : ∀ ω, sum_eq_lem_32 p ι d (g.1.symm ω) = sum_eq_lem_32 p ι d ω := fun ω =>
      matrix_linear_eq_of_supp_lem_12 fun l hl => combinatorics_graph_iff_lem_426.2 (congrFun (hI.core_arithmetic_eq_lem_90.1 ω) ⟨_, log_eventually_lem_8 l (hd' l hl)⟩)
    refine congrArg (IsMvpolyPolyIdealEqZeroPred12 W) (funext fun ω => ?_)
    have h₁ := congrFun hg ω
    simp only [convex_measure_eq_lem_1760, Function.comp_apply, zmod_eq_lem_1160, norm_eq_lem_112] at h₁ ⊢
    rw [h₁, h_diff_on_diff_hyp_6]
  · obtain ⟨n, hn⟩ := (matrix_linear_eventually_lem_16 hφ).exists
    have hs : ConvexMeasureNs78 (Finset.Ico i n) φ := fun l hl => (lt_or_ge l i).elim (h_eq_hyp_890 l) fun h =>
      hn l fun h' => hl (Finset.mem_Ico.2 ⟨h, Finset.mem_range.1 h'⟩)
    rintro g rfl
    rw [convex_measure_eq_lem_4720 hφ.1 hs]
    exact matrix_linear_eq_lem_12910 _ φ g I hI
      (disjoint_prop_lem_12 fun l hl => log_eventually_lem_8 l (Finset.mem_Ico.1 hl).1)
omit hγ in
theorem tendsto_eventually_lem (W : primeZmodDef_40 p) [W.IsDense] (ι ι' : ℕ ↪ ℕ) : ∃ g : ℕ → convexMeasureDef_312,
    (∀ d, ∀ᶠ n in atTop, convex_measure_eq_lem_1760 (g n) (sum_eq_lem_32 p ι d) = sum_eq_lem_32 p ι' d) ∧ ∀ γ, ConvexMeasureNs1140 p γ → ∀ d, d ≠ 0 →
      Tendsto (fun n => g n • (convex_measure_nonempty_lem_14 W ι).F γ d) atTop (𝓝 ((convex_measure_nonempty_lem_14 W ι').F γ d)) := by
  have hB : ∀ n, (WittSubspaceNs122.core_arithmetic_le_lem_6 (core_arithmetic_le_lem_6 p ι' (Finset.range n))).Is
      fun ω (α : Fin n) => artinGaloisDef_50 p (ι' α) ω := fun n => by
      show Setoid.ker _ = coreArithmeticDef_826 (core_arithmetic_le_lem_6 p ι' (Finset.range n))
      rw [← convex_measure_iff_lem_304]
      refine Setoid.ext fun ω ω' => ?_
      rw [Setoid.ker_def, Setoid.ker_def, matrix_linear_iff_lem_726, funext_iff]
      simp [Fin.forall_iff]
  choose g hg hneg using fun n => matrix_le_of_card_lem_4 (W := W) (E := fun α ω => artinGaloisDef_50 p (ι' α) ω) ι
    (convex_measure_eq_lem_5760 polynomial_rings_le_lem_14 (Fin.valEmbedding.trans ι')) (hB n)
  have lim : ∀ d, ∀ᶠ n in atTop, convex_measure_eq_lem_1760 (g n) (sum_eq_lem_32 p ι d) = sum_eq_lem_32 p ι' d := fun d =>
    (supp_eventually_lem_8 d).mono fun n hn => (hg n d hn).trans (coeff_sum_mem_lem_34 hn).symm
  refine ⟨g, lim, fun γ hγ d hd => ((convex_measure_nonempty_lem_14 W ι).convex_measure_ne_zero_lem_28 (convex_measure_nonempty_lem_14 W ι') (tendsto_abs_eq_lem_8 g) 1 0
    (fun d hd => ?_) (fun φ hφ _ => ?_) hγ).1 d hd⟩
  · have hd : d ≠ 0 := fun h => hd (by simp [IsSuppSubsetPred2, h])
    show Tendsto (fun n => g n • (convex_measure_nonempty_lem_14 W ι).F 1 d) atTop (𝓝 ((convex_measure_nonempty_lem_14 W ι').F 1 d))
    rw [convex_measure_ne_zero_lem_194 hd, convex_measure_ne_zero_lem_194 hd]
    refine tendsto_const_nhds.congr' ((lim d).mono fun n hn => ?_)
    beta_reduce
    rw [convex_measure_eq_lem_5350 _ (matrix_linear_eq_lem_1866 d), hn]
  · show Tendsto (fun n => g n • (convex_measure_nonempty_lem_14 W ι).H 1 φ) atTop (𝓝 ((convex_measure_nonempty_lem_14 W ι').H 1 φ))
    refine tendsto_const_nhds.congr' ((matrix_linear_eventually_lem_16 hφ).mono fun n hn => ?_)
    beta_reduce
    rw [convex_measure_eq_lem_4720 hφ.1 hn, convex_measure_eq_lem_4720 hφ.1 hn, matrix_linear_eq_lem_9850, (hneg n).trans (one_smul _ _), IsMatrixLinearIffPred128]
    congr 2
    funext ω d
    exact (congrFun ((hg n d.1 d.2.1).trans (coeff_sum_mem_lem_34 d.2.1).symm) ω).symm
omit hγ in
theorem convex_measure_eq_lem_3048 (W : primeZmodDef_40 p) [W.IsDense] (ι ι' : ℕ ↪ ℕ) : (convex_measure_nonempty_lem_14 W ι).m = (convex_measure_nonempty_lem_14 W ι').m := by
  obtain ⟨g, hg, -⟩ := tendsto_eventually_lem W ι ι'
  obtain ⟨n, hn, h₀⟩ := ((eventually_all.2 fun v => hg (absZmodDef_34 v)).and (hg (e p 0))).exists
  have move : ∀ x, x ≠ 0 → convex_measure_eq_lem_1760 (g n) (sum_eq_lem_32 p ι x) = sum_eq_lem_32 p ι' x →
      (convex_measure_nonempty_lem_14 W ι').F 1 x = g n • (convex_measure_nonempty_lem_14 W ι).F 1 x := fun x h0 hx => by
    rw [convex_measure_ne_zero_lem_194 h0, convex_measure_ne_zero_lem_194 h0, convex_measure_eq_lem_5350 _ (matrix_linear_eq_lem_1866 x), hx]
  have line : ∀ v, absZmodDef_44 p (Finsupp.single 0 1) (Finsupp.single 1 1) v = absZmodDef_34 v := fun v => by
    induction v using OnePoint.rec <;> rfl
  refine ConvexMeasureNs198.convex_measure_eq_lem_5012 _ _ ?_ fun l => le_of_eq ?_
  · have h := (convex_measure_nonempty_lem_14 W ι').lin_indep_integral_zmod_eq_zero_lem_2 convex_measure_eq_lem_5646 convex_measure_eq_lem_5646 (matrix_linear_ne_zero_lem 0)
    rw [move _ (matrix_linear_ne_zero_lem 0) h₀, convex_measure_eq_lem_3466, ConvexMeasureNs198.lin_indep_integral_zmod_eq_zero_lem_2 _ convex_measure_eq_lem_5646 convex_measure_eq_lem_5646 (matrix_linear_ne_zero_lem 0)] at h
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
      (by simpa [Measure.real] using h)
  · simp only [ConvexMeasureNs198.convexMeasureDef_736, line, norm_integral_eq_of_measurable_lem]
    rw [← _root_.dist_smul (g n) _ 0, convex_measure_eq_zero_lem_972, abs_mem_of_zmod_lem_2]
    simp only [move _ (matrix_linear_ne_zero_of_zmod_lem_20 _) (hn _), smul_comm (g n) l]
theorem convex_measure_eq_lem_1936 (ι ι' : ℕ ↪ ℕ) {d : ArtinGaloisStruct14 p} (hd : d ≠ 0) :
    (convex_measure_nonempty_lem_14 W ι').F γ d = IsConvexMeasureIffPred24 (sum_eq_lem_32 p ι (e p 0)) ((convex_measure_nonempty_lem_14 W ι).F γ (e p 0)) (sum_eq_lem_32 p ι' d) := by
  obtain ⟨h, rfl⟩ := convex_measure_eventually_lem_112 hd
  obtain ⟨g, hg, lim⟩ := tendsto_eventually_lem W ι ι'
  have fix := convex_measure_eq_lem_5438 (W := W) (ι := ι) hγ (matrix_linear_ne_zero_lem 0)
  obtain ⟨n, hn⟩ := (hg (e p 0)).exists
  have eq : (convex_measure_nonempty_lem_14 W ι').F γ (e p 0) = g n • (convex_measure_nonempty_lem_14 W ι).F γ (e p 0) := by
    refine tendsto_nhds_unique (lim γ hγ _ (matrix_linear_ne_zero_lem 0)) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hg (e p 0)] with m hm
    rw [← convex_measure_exists_lem_258 fix, ← convex_measure_exists_lem_258 fix, hm, hn]
  rw [← matrix_linear_eq_lem_8070 h (e p 0), ← hn, ← convex_measure_ne_zero_lem_210 hγ h (matrix_linear_ne_zero_lem 0), eq, smul_smul]
  exact (convex_measure_exists_lem_258 fix _).symm
end ConvexMeasureNs524

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
