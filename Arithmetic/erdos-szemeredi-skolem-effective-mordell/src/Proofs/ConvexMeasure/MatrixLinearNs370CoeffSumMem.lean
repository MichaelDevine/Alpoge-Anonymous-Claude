module

public import Proofs.MatrixLinear.MatrixLinearNs370Mono

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs524
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {ι ι' : ℕ ↪ ℕ}

theorem coeff_sum_mem_lem_34 {n : ℕ} {d : ArtinGaloisStruct14 p} (hd : IsSuppSubsetPred2 p n d) :
    sum_eq_lem_32 p ι d = fun ω => ∑ α : Fin n, d α * artinGaloisDef_50 p (ι α) ω := funext fun ω => by
  rw [sum_eq_lem_32, Finsupp.sum_of_support_subset _ hd _ (by simp), Finset.sum_range]
theorem supp_eventually_lem_8 (d : ArtinGaloisStruct14 p) : ∀ᶠ n in atTop, IsSuppSubsetPred2 p n d :=
  (eventually_gt_atTop (d.support.sup id)).mono fun _ hn _ hl =>
    Finset.mem_range.2 ((Finset.le_sup (f := id) hl).trans_lt hn)
omit [Fact p.Prime] in
theorem disjoint_prop_lem_12 {s : Finset ℕ} {I : Finset CombinatoricsGraphNs16} (h : ∀ l ∈ s, val_iff_lem_8 p (ι l) ∉ I) :
    Disjoint (core_arithmetic_le_lem_6 p ι s) I := Finset.disjoint_left.2 (Finset.forall_mem_image.2 h)
omit [Fact p.Prime] in
theorem inj_eventually_lem (ι : ℕ ↪ ℕ) (I : Finset CombinatoricsGraphNs16) : ∀ᶠ l in atTop, val_iff_lem_8 p (ι l) ∉ I := by
  have inj : Function.Injective fun l => val_iff_lem_8 p (ι l) := fun _ _ h => ι.injective (congrArg Prod.snd h)
  exact Nat.cofinite_eq_atTop ▸ inj.tendsto_cofinite.eventually I.eventually_cofinite_notMem

theorem matrix_le_of_card_lem_4 (ι : ℕ ↪ ℕ) {n : ℕ} {B : WittSubspaceNs122} {E : Fin n → towerBound → ZMod p} (hE : MatrixLinearNs1134 fun ω α => E α ω)
    (hB : B.Is fun ω α => E α ω) : ∃ g : convexMeasureDef_312,
      (∀ d, IsSuppSubsetPred2 p n d → convex_measure_eq_lem_1760 g (sum_eq_lem_32 p ι d) = fun ω => ∑ α : Fin n, d α * E α ω) ∧
        g • convexMeasureDef_424 W (core_arithmetic_le_lem_6 p ι (Finset.range n)) = B.mvpoly_poly_eq_lem_14 W := by
  obtain ⟨g, hg, polynomial_rings_iff_lem_290⟩ := WittSubspaceNs122.convex_measure_eq_of_zmod_lem_86 polynomial_rings_le_lem_14 hB hE (Fin.valEmbedding.trans ι)
  refine ⟨g, fun d hd => ?_, ?_⟩
  · simp only [coeff_sum_mem_lem_34 hd, ← hg]
    rfl
  · rw [← WittSubspaceNs122.convex_measure_eq_lem_6070 polynomial_rings_iff_lem_290, WittSubspaceNs122.mvpoly_poly_eq_lem_14]
    congr 2
    ext m
    simp [core_arithmetic_le_lem_6, Fin.exists_iff]

theorem convex_measure_eventually_lem_112 {d : ArtinGaloisStruct14 p} (hd : d ≠ 0) : ∃ g : MatrixLinearNs2728 p, g.1 (e p 0) = d := by
  obtain ⟨φ, fin, h₁, h₂⟩ : ∃ φ : PolynomialRingsNs232 p, (∀ᶠ n in atTop, φ (e p n) = 0) ∧ φ (e p 0) = 1 ∧ φ d ≠ 0 := by
    by_cases h : d 0 = 0
    · obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 hd
      have : l ≠ 0 := fun e => hl (e ▸ h)
      refine ⟨IsZmodEventuallyPred p 0 + IsZmodEventuallyPred p l, (eventually_gt_atTop l).mono fun n hn => ?_, by simp [e, IsZmodEventuallyPred, this],
        by simpa [IsZmodEventuallyPred, h] using hl⟩
      simp [e, IsZmodEventuallyPred, hn.ne, hn.ne_zero.symm]
    · exact ⟨IsZmodEventuallyPred p 0, (eventually_gt_atTop 0).mono fun n hn => by simp [e, IsZmodEventuallyPred, hn.ne], by simp [e, IsZmodEventuallyPred], h⟩
  let f : ArtinGaloisStruct14 p →ₗ[ZMod p] ArtinGaloisStruct14 p := LinearMap.id + φ.smulRight (d - e p 0)
  let f' : ArtinGaloisStruct14 p →ₗ[ZMod p] ArtinGaloisStruct14 p := LinearMap.id - φ.smulRight ((φ d)⁻¹ • (d - e p 0))
  have inv : f ∘ₗ f' = LinearMap.id ∧ f' ∘ₗ f = LinearMap.id := by
    constructor <;>
    · refine LinearMap.ext fun x => ?_
      simp only [f, f', LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.smulRight_apply, map_add, map_sub, LinearMap.map_smul, h₁]
      match_scalars <;> field_simp <;> ring
  refine ⟨⟨LinearEquiv.ofLinearMap f f' inv.1 inv.2, fin.mono fun n hn => ?_⟩, ?_⟩
  · exact show f (e p n) = e p n by simp [f, hn]
  · exact show f (e p 0) = d by simp [f, h₁]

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
theorem convex_measure_ne_zero_lem_194 {d : ArtinGaloisStruct14 p} (hd : d ≠ 0) : (convex_measure_nonempty_lem_14 W ι).F 1 d = IsMvpolyPolyIdealEqZeroPred12 W (sum_eq_lem_32 p ι d) := (convex_measure_nonempty_lem_14 W ι).convex_measure_eq_lem_380 hd
theorem convex_measure_eq_lem_4720 {φ : PolynomialRingsNs232 p} (h₀ : φ ≠ 0) {s : Finset ℕ} (hs : ConvexMeasureNs78 s φ) :
    (convex_measure_nonempty_lem_14 W ι).H 1 φ = IsMatrixLinearIffPred128 W ι s φ := ((convex_measure_nonempty_lem_14 W ι).zmod_ne_zero_lem_2 (hs.matrix_linear_eq_lem_8790 h₀)).trans (matrix_linear_eq_lem_3522 hs)

variable {γ γ' : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ)
include hγ
theorem convex_measure_ne_zero_lem_210 (g : MatrixLinearNs2728 p) {d : ArtinGaloisStruct14 p} (hd : d ≠ 0) : core_arithmetic_eq_lem_22754 ι g • (convex_measure_nonempty_lem_14 W ι).F γ d = (convex_measure_nonempty_lem_14 W ι).F γ (g.1 d) := by
  rw [ConvexMeasureNs198.F, ConvexMeasureNs198.F, dite_eq_left hγ, dite_eq_left hγ]
  exact ((convex_measure_nonempty_lem_14 W ι).B.convex_measure_ne_zero_lem_166 ⟨γ, hγ⟩).prop_fld_178 g d hd

theorem convex_measure_eq_lem_5438 {d₀ : ArtinGaloisStruct14 p} (h₀ : d₀ ≠ 0) : ConvexMeasureConeNs2 (sum_eq_lem_32 p ι d₀) ((convex_measure_nonempty_lem_14 W ι).F γ d₀) := fun g hg => by
  obtain ⟨I, hI⟩ := g.2
  obtain ⟨i, hi, log_eventually_lem_8⟩ :=
    ((supp_eventually_lem_8 d₀).and (eventually_forall_ge_atTop.2 (inj_eventually_lem (p := p) ι I))).exists
  refine (convex_measure_nonempty_lem_14 W ι).convex_measure_mem_of_supp_zmod_lem (abs_mem_lem_334 {g}) i d₀ h₀ hi (fun c d hd hl => ?_) (fun φ hφ h_eq_hyp_890 => ?_) hγ g rfl
  · rintro g rfl
    have ne : c • d₀ + d ≠ 0 := fun h => by
      obtain ⟨l, mem⟩ := Finsupp.support_nonempty_iff.2 hd
      have zero : d₀ l = 0 := Finsupp.notMem_support_iff.1 fun h => (Finset.mem_range.1 (hi h)).not_ge (hl l mem)
      exact Finsupp.mem_support_iff.1 mem (by simpa [zero] using DFunLike.congr_fun h l)
    have fix : convex_measure_eq_lem_1760 g (sum_eq_lem_32 p ι d) = sum_eq_lem_32 p ι d :=
      Renaming.combinatorics_graph_eq_of_disjoint_lem_20 hI (disjoint_prop_lem_12 fun l mem => log_eventually_lem_8 l (hl l mem)).symm (matrix_linear_prop_of_supp_lem subset_rfl)
    rw [convex_measure_ne_zero_lem_194 ne]
    refine convex_measure_eq_lem_6708 (matrix_linear_eq_lem_1866 _) g (funext fun ω => ?_)
    simp only [zmod_eq_lem_1160, norm_eq_lem_112]
    exact congrArg₂ (c * · + ·) (congrFun hg ω) (congrFun fix ω)
  · rintro g rfl
    obtain ⟨n, hn⟩ := (matrix_linear_eventually_lem_16 hφ).exists
    have computable_exists_lem_38 : ConvexMeasureNs78 (Finset.Ico i n) φ := fun l hl =>
      (lt_or_ge l i).elim (h_eq_hyp_890 l) fun h => hn l (by simpa [h] using hl)
    rw [convex_measure_eq_lem_4720 hφ.1 computable_exists_lem_38]
    exact matrix_linear_eq_lem_12910 _ φ g I hI (disjoint_prop_lem_12 fun l hl => log_eventually_lem_8 l (Finset.mem_Ico.1 hl).1)

omit hγ in
theorem tendsto_eventually_lem (W : primeZmodDef_40 p) [W.IsDense] (ι ι' : ℕ ↪ ℕ) : ∃ g : ℕ → convexMeasureDef_312,
    (∀ d, ∀ᶠ n in atTop, convex_measure_eq_lem_1760 (g n) (sum_eq_lem_32 p ι d) = sum_eq_lem_32 p ι' d) ∧ ∀ γ, ConvexMeasureNs1140 p γ → ∀ d, d ≠ 0 →
      Tendsto (fun n => g n • (convex_measure_nonempty_lem_14 W ι).F γ d) atTop (𝓝 ((convex_measure_nonempty_lem_14 W ι').F γ d)) := by
  choose g hg neg using fun n =>
    matrix_le_of_card_lem_4 (W := W) ι (convex_measure_eq_lem_5760 polynomial_rings_le_lem_14 (Fin.valEmbedding.trans ι')) (matrix_linear_eq_lem_3212 ι' (polynomial_rings_le_lem_14 (p := p)) n)
  have carry : ∀ n d, IsSuppSubsetPred2 p n d → convex_measure_eq_lem_1760 (g n) (sum_eq_lem_32 p ι d) = sum_eq_lem_32 p ι' d := fun n d hd =>
    (hg n d hd).trans (coeff_sum_mem_lem_34 hd).symm
  refine ⟨g, fun d => (supp_eventually_lem_8 d).mono fun n => carry n d, fun γ hγ => ?_⟩
  refine ((convex_measure_nonempty_lem_14 W ι).convex_measure_ne_zero_lem_28 (convex_measure_nonempty_lem_14 W ι') (tendsto_abs_eq_lem_8 g) 1 0 (fun d hd => ?_) (fun φ hφ _ => ?_) hγ).1
  · have h₀ : d ≠ 0 := fun h => hd (by simp [h, IsSuppSubsetPred2])
    refine tendsto_const_nhds.congr' ((supp_eventually_lem_8 d).mono fun n hn => ?_)
    exact (convex_measure_ne_zero_lem_194 h₀).trans (by simp only [convex_measure_ne_zero_lem_194 h₀, convex_measure_eq_lem_5350 _ (matrix_linear_eq_lem_1866 d), carry n d hn])
  · refine tendsto_const_nhds.congr' ((matrix_linear_eventually_lem_16 hφ).mono fun n hn => ?_)
    refine (convex_measure_eq_lem_4720 hφ.1 hn).trans ?_
    have : convex_measure_eq_lem_1760 (g n) (forms ι (hyp (Finset.range n) φ)) = forms ι' (hyp (Finset.range n) φ) :=
      funext fun ω => funext fun d => congrFun (carry n d.1 d.2.1) ω
    simp only [convex_measure_eq_lem_4720 hφ.1 hn, matrix_linear_eq_lem_9850, this, neg]
    exact congrArg (_ ⊞₂ ·) (one_smul _ _).symm

omit hγ in
theorem convex_measure_eq_lem_3048 (W : primeZmodDef_40 p) [W.IsDense] (ι ι' : ℕ ↪ ℕ) : (convex_measure_nonempty_lem_14 W ι).m = (convex_measure_nonempty_lem_14 W ι').m := by
  obtain ⟨g, -, lim⟩ := tendsto_eventually_lem W ι ι'
  have h₀ : e p 0 ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  refine Measure.ext fun I hI => ?_
  have convex_measure_ne_zero_lem_166 := (convex_measure_eq_lem_5646 (p := p)).convex_measure_prop_of_measurable_lem_4 hI
  have statement_type_bridge := (cont_eq_lem_206.tendsto _).comp ((lim _ convex_measure_ne_zero_lem_166 _ h₀).prodMk_nhds (lim 1 convex_measure_eq_lem_5646 _ h₀))
  have mass : ∀ ι, tensorLiouvilleDef_126 ((convex_measure_nonempty_lem_14 W ι).F (I.indicator 1) (e p 0)) ((convex_measure_nonempty_lem_14 W ι).F 1 (e p 0)) = (convex_measure_nonempty_lem_14 W ι).m.real I :=
    fun ι => by
      rw [ConvexMeasureNs198.lin_indep_integral_zmod_eq_zero_lem_2 _ convex_measure_ne_zero_lem_166 convex_measure_eq_lem_5646 h₀, ← integral_indicator_one hI]
      refine integral_congr_ae (.of_forall fun μ => ?_)
      by_cases h : μ ∈ I <;> simp [h]
  simp only [Function.comp_def, convex_measure_eq_lem_3466, mass] at statement_type_bridge
  exact (measureReal_eq_measureReal_iff (by finiteness) (by finiteness)).1
    (tendsto_nhds_unique tendsto_const_nhds statement_type_bridge)

theorem convex_measure_eq_lem_1936 (ι ι' : ℕ ↪ ℕ) {d : ArtinGaloisStruct14 p} (hd : d ≠ 0) :
    (convex_measure_nonempty_lem_14 W ι').F γ d = IsConvexMeasureIffPred24 (sum_eq_lem_32 p ι (e p 0)) ((convex_measure_nonempty_lem_14 W ι).F γ (e p 0)) (sum_eq_lem_32 p ι' d) := by
  have h₀ : e p 0 ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  have fix := convex_measure_eq_lem_5438 (W := W) (ι := ι) hγ h₀
  obtain ⟨h, rfl⟩ := convex_measure_eventually_lem_112 hd
  obtain ⟨g, carry, lim⟩ := tendsto_eventually_lem W ι ι'
  rw [← convex_measure_ne_zero_lem_210 hγ h h₀, ← matrix_linear_eq_lem_8070, ← (convex_measure_eq_lem_4758 (lin_indep_zmod_eq_lem_10 h₀) fix).1 _ _ (lin_indep_zmod_eq_lem_10 h₀)]
  refine congrArg _ (tendsto_nhds_unique (lim γ hγ _ h₀) (tendsto_const_nhds.congr' ?_))
  filter_upwards [carry (e p 0)] with n hn
  rw [← hn, convex_measure_exists_lem_258 fix]
end ConvexMeasureNs524

end PlacedTensorLiouville.MatrixLinearNs370
