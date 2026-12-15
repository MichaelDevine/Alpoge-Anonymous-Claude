module
public import Proofs.ConvexMeasure.ConvexMeasureNs560Iff8
public import Proofs.ConvexMeasure.ConvexMeasureNs560ConvexMeasureEqPart3
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.ConvexMeasure.ConeMeasurableEq68
public import Proofs.MatrixLinear.MatrixLinearNs2396SuppEq50Part2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs560.MatrixLinearNs546
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs560

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

variable {γ : ℝ → ℝ≥0}

omit [W.IsDense] in
private theorem zmod_eq_of_lin_indep_lem_4 {c c' : IsSubmoduleIffPred42 p 0} (hc : IsPrimeIffPred22 c) (hc' : IsPrimeIffPred22 c')
    (h : ¬ LinearIndependent (ZMod p) ![zmodZmodDef_66 c, zmodZmodDef_66 c']) :
    ∃ β : (ZMod (p ^ (0 + 1)))ˣ, c' = (β : ZMod (p ^ (0 + 1))) • c := by
  have hx := matrix_linear_iff_lem_298.1 hc
  have hy := matrix_linear_iff_lem_298.1 hc'
  rw [LinearIndependent.pair_iff] at h
  push Not at h
  obtain ⟨s, t, hst, coeff_ne_zero_of_val_lem⟩ := h
  have ht : t ≠ 0 := by
    intro ht
    subst ht
    have hs : s ≠ 0 := fun h => coeff_ne_zero_of_val_lem h rfl
    simp only [_root_.zero_smul, add_zero] at hst
    exact hx ((smul_eq_zero.1 hst).resolve_left hs)
  set b : ZMod p := -s / t with hb
  have hyb : zmodZmodDef_66 c' = b • zmodZmodDef_66 c := by
    have : t • zmodZmodDef_66 c' = -(s • zmodZmodDef_66 c) := eq_neg_of_add_eq_zero_right hst
    rw [hb, div_eq_mul_inv, mul_comm, mul_smul, neg_smul, ← this, smul_smul, inv_mul_cancel₀ ht, one_smul]
  have polynomial_rings_eq_lem_496 : b ≠ 0 := by
    intro h0
    rw [h0, _root_.zero_smul] at hyb
    exact hy hyb
  have hbij := bij_zmod_eq_lem_2 (p := p) (0 + 1)
  obtain ⟨h_ne_zero_hyp_1158, h_ne_zero_hyp_1696⟩ := hbij.2 fun _ => b
  have hd : zmodZmodDef_58 p 0 h_ne_zero_hyp_1158 = b := congrFun h_ne_zero_hyp_1696 0
  have hinj : ∀ x y : ZMod (p ^ (0 + 1)), zmodZmodDef_58 p 0 x = zmodZmodDef_58 p 0 y → x = y := by
    intro x y hxy
    refine hbij.1 (funext fun i => ?_)
    have : i = 0 := Fin.ext (by omega)
    subst this
    exact hxy
  have hu : IsUnit h_ne_zero_hyp_1158 := (prime_zmod_iff_lem_2 (p := p) (n := 0) h_ne_zero_hyp_1158).2 (by rw [hd]; exact polynomial_rings_eq_lem_496)
  refine ⟨hu.unit, ?_⟩
  ext l
  apply hinj
  have e1 := congrArg (fun v => v l) hyb
  simp only [zmodZmodDef_66, Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul] at e1
  rw [e1, IsUnit.unit_spec, Finsupp.smul_apply, smul_eq_mul, zmod_le_lem_16, hd]

omit [W.IsDense] in
private theorem matrix_linear_prop_of_lin_indep_zmod_lem {c c' : IsSubmoduleIffPred42 p 0} (h : LinearIndependent (ZMod p) ![zmodZmodDef_66 c, zmodZmodDef_66 c']) :
    Indep (polynomial_rings_iff_lem_218 ι c) (polynomial_rings_iff_lem_218 ι c') := by
  have hu := matrix_linear_eq_of_lin_indep_zmod_lem_12 (p := p) (n := 0) (ι := ι) ![c, c'] (by
    convert h using 1
    funext i
    fin_cases i <;> rfl)
  have hu2 := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hu (piFinTwoEquiv fun _ => ZMod (p ^ (0 + 1)))
  exact (convex_measure_iff_lem_102.1 hu2).2.2

omit [W.IsDense] in
private theorem matrix_linear_le_lem_122 {f : ℝ → ℝ≥0} (hf : CombinatoricsGraphNs812 p f) : primeIntegralPrimeDef p f (primeDef_52 p) = primeIntegralPrimeDef_2 p f := by
  unfold primeIntegralPrimeDef primeIntegralPrimeDef_2
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
  · simp [primeDef_52, Set.indicator_of_mem hμ]
  · simp [primeDef_52, Set.indicator_of_notMem hμ, hf.2 μ hμ]

private theorem matrix_linear_eq_zero_lem_562 {c c' : IsSubmoduleIffPred42 p 0} (hc : IsPrimeIffPred22 c) (hc' : IsPrimeIffPred22 c') {f f' : ℝ → ℝ≥0} (hf : CombinatoricsGraphNs812 p f)
    (hf' : CombinatoricsGraphNs812 p f') (hff : primeIntegralPrimeDef p f f' = 0) :
    tensorLiouvilleDef_126 (S.G f 1 1 (polynomial_rings_iff_lem_218 ι c)) (S.G f' 1 1 (polynomial_rings_iff_lem_218 ι c')) = 0 := by
  have hE : MatrixLinearNs1134 (polynomial_rings_iff_lem_218 ι c) := matrix_linear_eq_lem_4522 hc
  have h_exp_le_hyp_114 : MatrixLinearNs1134 (polynomial_rings_iff_lem_218 ι c') := matrix_linear_eq_lem_4522 hc'
  by_cases hli : LinearIndependent (ZMod p) ![zmodZmodDef_66 c, zmodZmodDef_66 c']
  · have hi := matrix_linear_prop_of_lin_indep_zmod_lem (ι := ι) hli
    have hx := (S.abs_prop_lem_10 (n := 1) hE).2 _ (Cone.gen (Or.inl ⟨f, 1, hf, le_rfl, rfl⟩))
    have hy := (S.abs_prop_lem_10 (n := 1) h_exp_le_hyp_114).2 _ (Cone.gen (Or.inl ⟨f', 1, hf', le_rfl, rfl⟩))
    exact convex_measure_eq_zero_lem_192 hi hx.1 hx.2 hy.2
  · obtain ⟨β, rfl⟩ := zmod_eq_of_lin_indep_lem_4 hc hc' hli
    have e : polynomial_rings_iff_lem_218 ι ((β : ZMod (p ^ (0 + 1))) • c) = fun ω => (β : ZMod (p ^ 1)) * polynomial_rings_iff_lem_218 ι c ω := norm_eq_lem_112 ι _ _
    rw [e, S.convex_measure_eq_of_zmod_lem_152 hf' le_rfl β hE, S.gram f f' 1 1 1 _ hf hf' le_rfl le_rfl hE, hff, mul_zero]

private theorem matrix_linear_le_lem_1190 {c c' : IsSubmoduleIffPred42 p 0} (hc : IsPrimeIffPred22 c) (hc' : IsPrimeIffPred22 c') {f : ℝ → ℝ≥0} (hf : CombinatoricsGraphNs812 p f) :
    0 ≤ tensorLiouvilleDef_126 (S.G f 1 1 (polynomial_rings_iff_lem_218 ι c)) (IsCombinatoricsGraphLtPred14 D 1 (polynomial_rings_iff_lem_218 ι c')) := by
  have hE : MatrixLinearNs1134 (polynomial_rings_iff_lem_218 ι c) := matrix_linear_eq_lem_4522 hc
  have h_exp_le_hyp_114 : MatrixLinearNs1134 (polynomial_rings_iff_lem_218 ι c') := matrix_linear_eq_lem_4522 hc'
  by_cases hli : LinearIndependent (ZMod p) ![zmodZmodDef_66 c, zmodZmodDef_66 c']
  · have hi := matrix_linear_prop_of_lin_indep_zmod_lem (ι := ι) hli
    have hx := (S.abs_prop_lem_10 (n := 1) hE).2 _ (Cone.gen (Or.inl ⟨f, 1, hf, le_rfl, rfl⟩))
    have hy := (S.abs_prop_lem_10 (n := 1) h_exp_le_hyp_114).2 _ (Cone.gen (Or.inr (Or.inl rfl)))
    exact (convex_measure_eq_zero_lem_192 hi hx.1 hx.2 hy.2).ge
  · obtain ⟨β, rfl⟩ := zmod_eq_of_lin_indep_lem_4 hc hc' hli
    have e : polynomial_rings_iff_lem_218 ι c = fun ω => ((β⁻¹ : (ZMod (p ^ 1))ˣ) : ZMod (p ^ 1)) * polynomial_rings_iff_lem_218 ι ((β : ZMod (p ^ (0 + 1))) • c) ω := by
      funext ω
      have h0 := congrFun (norm_eq_lem_112 ι (β : ZMod (p ^ (0 + 1))) c) ω
      show sum_eq_lem_32 _ ι c ω = _ * sum_eq_lem_32 _ ι ((β : ZMod (p ^ (0 + 1))) • c) ω
      rw [h0, ← mul_assoc, Units.inv_mul, one_mul]
    rw [e, S.convex_measure_eq_of_zmod_lem_152 hf le_rfl _ h_exp_le_hyp_114]
    have hK := (S.abs_prop_lem_10 (n := 1) h_exp_le_hyp_114).1
    have hGf : S.G f 1 1 (polynomial_rings_iff_lem_218 ι ((β : ZMod (p ^ (0 + 1))) • c)) ∈ {x | Cone (S.complex_analytic_eq_lem_98 1 (polynomial_rings_iff_lem_218 ι ((β : ZMod (p ^ (0 + 1))) • c))) x} :=
      Cone.gen (Or.inl ⟨f, 1, hf, le_rfl, rfl⟩)
    have val_fld_2938 : S.G (primeDef_52 p) 1 1 (polynomial_rings_iff_lem_218 ι ((β : ZMod (p ^ (0 + 1))) • c)) ∈ {x | Cone (S.complex_analytic_eq_lem_98 1 (polynomial_rings_iff_lem_218 ι ((β : ZMod (p ^ (0 + 1))) • c))) x} :=
      Cone.gen (Or.inl ⟨primeDef_52 p, 1, convex_measure_subset_lem_40, le_rfl, rfl⟩)
    have hR : IsCombinatoricsGraphLtPred14 D 1 (polynomial_rings_iff_lem_218 ι ((β : ZMod (p ^ (0 + 1))) • c)) ∈ {x | Cone (S.complex_analytic_eq_lem_98 1 (polynomial_rings_iff_lem_218 ι ((β : ZMod (p ^ (0 + 1))) • c))) x} :=
      Cone.gen (Or.inr (Or.inl rfl))
    have e2 := hK.add _ val_fld_2938 _ hR _ hGf
    rw [S.convex_measure_eq_lem_1820 h_exp_le_hyp_114, convex_measure_eq_lem_500, S.convex_measure_eq_lem_2468 hf le_rfl h_exp_le_hyp_114, S.gram f (primeDef_52 p) 1 1 1 _ hf convex_measure_subset_lem_40 le_rfl le_rfl h_exp_le_hyp_114,
      matrix_linear_le_lem_122 hf] at e2
    norm_num at e2
    linarith

private theorem matrix_linear_eq_lem_2744 (h_step_hyp_7150 : ConvexMeasureSitesNs2 p γ lam) (d : ℕ) :
    (core_arithmetic_prop_lem_1546 (Finset.range d) fun l => S.co γ lam 1 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p 0))) =
      S.IsMatrixLinearExistsPred640 (lam • primeDef_52 p - γ) ι (low p 0 d) ⊞₂ lam • core_arithmetic_prop_lem_1546 (Finset.range d) fun l => IsCombinatoricsGraphLtPred14 D 1 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p 0)) := by
  have hγ' : CombinatoricsGraphNs812 p (lam • primeDef_52 p - γ) := (CombinatoricsGraphNs812.smul convex_measure_subset_lem_40 lam).core_arithmetic_prop_lem_12 h_step_hyp_7150.pf.1.1
  have hU : MatrixLinearNs1134 fun ω (l : Fin d) => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 (l : ℕ) : IsSubmoduleIffPred42 p 0) ω := by
    have h := matrix_linear_eq_of_zmod_lem_106 (ι := ι) (1 : MatrixLinearNs806 p 0) d
    have e : (fun ω (l : Fin d) => polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem (1 : MatrixLinearNs806 p 0) l) ω) =
        fun ω (l : Fin d) => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 (l : ℕ) : IsSubmoduleIffPred42 p 0) ω := by
      funext ω l
      rw [MatrixLinearNs580.matrix_linear_ne_zero_lem_858]
    rwa [e] at h
  obtain ⟨ℒ, h_step_hyp_57356, hmem, -, -⟩ := S.convex_measure_eq_zero_of_zmod_lem_32 (E := fun (l : Fin d) => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 (l : ℕ) : IsSubmoduleIffPred42 p 0)) hU
  have IsConvexMeasureExistsPred82 : ∀ l ∈ Finset.range d, S.Z (lam • primeDef_52 p - γ) 1 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p 0)) ∈ ℒ := by
    intro l hl
    have hl' : l < d := Finset.mem_range.1 hl
    refine hmem ⟨l, hl'⟩ _ (Cone.gen ?_)
    left
    exact ⟨lam • primeDef_52 p - γ, 1, hγ', le_rfl, (congrFun (S.convex_measure_le_lem_4182 (lam • primeDef_52 p - γ) 1) _).symm⟩
  have hR : ∀ l ∈ Finset.range d, lam • IsCombinatoricsGraphLtPred14 D 1 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p 0)) ∈ ℒ := by
    intro l hl
    have hl' : l < d := Finset.mem_range.1 hl
    refine hmem ⟨l, hl'⟩ _ (Cone.smul lam (Cone.gen ?_))
    right; left; rfl
  have e1 : (core_arithmetic_prop_lem_1546 (Finset.range d) fun l => S.co γ lam 1 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p 0))) =
      core_arithmetic_prop_lem_1546 (Finset.range d) fun l =>
        S.Z (lam • primeDef_52 p - γ) 1 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p 0)) ⊞₂ lam • IsCombinatoricsGraphLtPred14 D 1 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p 0)) := rfl
  rw [e1, h_step_hyp_57356.convex_measure_eq_lem_5844 IsConvexMeasureExistsPred82 hR, convex_measure_eq_lem_336, PlacedTensorLiouville.MatrixLinearNs1650.MatrixLinearNs2396.matrix_linear_eq_lem_3950 S hγ' d]
  congr 1
  refine convex_measure_eq_lem_5068 fun l _ => ?_
  exact (congrFun (S.convex_measure_le_lem_4182 (lam • primeDef_52 p - γ) 1) _).symm

omit [Fact p.Prime] in
private theorem supp_mem_lem_12 {l d : ℕ} (h : l < d) : (convexMeasureDef_40 l : IsSubmoduleIffPred42 p 0) ∈ PlacedTensorLiouville.MatrixLinearNs1650.low p 0 d :=
  Finsupp.single_mem_supported _ _ h

private theorem matrix_linear_eq_lem_12532 (l : ℕ) : IsPrimeIffPred22 (convexMeasureDef_40 l : IsSubmoduleIffPred42 p 0) := by
  rw [matrix_linear_iff_lem_298]
  intro h
  have h1 := congrArg (fun b => b l) h
  simp [zmodZmodDef_66, zmodZmodDef_58] at h1

private def primeSumZmodDef_6 (r : ℕ) (v : ℤ) (α : Fin (r + 1)) : IsSubmoduleIffPred42 p 0 :=
  ∑ l : Fin (r + 1), (matrixDef_820 r (v : ZMod (p ^ (0 + 1))) α l) • (convexMeasureDef_40 (l : ℕ) : IsSubmoduleIffPred42 p 0)

omit [Fact p.Prime] in
private theorem matrix_linear_ne_lem_94 (r : ℕ) (v : ℤ) (α : Fin (r + 1)) : (primeSumZmodDef_6 (p := p) r v α) (α : ℕ) = 1 := by
  unfold primeSumZmodDef_6
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single α]
  · simp [matrixDef_820]
  · intro l _ hl
    have : (l : ℕ) ≠ α := fun h => hl (Fin.ext h)
    simp [this]
  · simp

private theorem matrix_linear_eq_lem_12900 (r : ℕ) (v : ℤ) (α : Fin (r + 1)) : IsPrimeIffPred22 (primeSumZmodDef_6 (p := p) r v α) := by
  rw [matrix_linear_iff_lem_298]
  intro h
  have h1 := congrArg (fun b => b (α : ℕ)) h
  simp only [zmodZmodDef_66, Finsupp.mapRange_apply, matrix_linear_ne_lem_94, Finsupp.coe_zero, Pi.zero_apply] at h1
  simp [zmodZmodDef_58] at h1

omit [Fact p.Prime] in
private theorem matrix_linear_prop_lem_764 (r : ℕ) (v : ℤ) (α : Fin (r + 1)) :
    primeSumZmodDef_6 (p := p) r v α ∈ PlacedTensorLiouville.MatrixLinearNs1650.low p 0 (r + 1) := by
  unfold primeSumZmodDef_6
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (supp_mem_lem_12 l.2)

omit [Fact p.Prime] in
private theorem zmod_eq_lem_390 (v : ℤ) (α : Fin (r + 1)) :
    (fun ω => sumDef_528 (v : ZMod (p ^ 1)) (val_iff_lem_8 ι r ω) α) = polynomial_rings_iff_lem_218 ι (primeSumZmodDef_6 (p := p) r v α) := by
  funext ω
  unfold primeSumZmodDef_6 polynomial_rings_iff_lem_218
  rw [MatrixLinearNs2036.sum_mem_lem_1086]
  simp [matrix_linear_prop_of_mvpoly_poly_lem_16, sumDef_528, Matrix.mulVec, dotProduct, ConvexMeasureNs560.val_iff_lem_8]

omit [W.IsDense] in
private theorem matrix_linear_eq_of_zmod_lem_156 {b : ℕ → ℝ → ℝ≥0} (hb : AnalyticZeroFree.ConvexMeasureNs1910 1 b) (E : towerBound → ZMod (p ^ 1)) :
    AnalyticZeroFree.primeZmodDef_20 S 1 b E = S.G (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (b 0)) 1 1 E := by
  unfold AnalyticZeroFree.primeZmodDef_20
  rw [Finset.range_one, convex_measure_mem_lem_64]
  have h1 : b 1 = 0 := hb.2.2.2 1 le_rfl
  simp [h1]

omit [W.IsDense] in
private theorem bij_exists_lem_2 {a : AbsAbsStruct r} (ha : IsConvexMeasureEqPred56 1 a) (w : Node2) :
    ∃ (c : Fin (r + 1) → IsSubmoduleIffPred42 p 0) (σ : Fin (r + 1) → Fin (r + 1)), (∀ α, IsPrimeIffPred22 (c α)) ∧
      (∀ α, c α ∈ low p 0 (r + 1)) ∧ Function.Bijective σ ∧
      IsAbsZmodPropPred8 S 1 a (val_iff_lem_8 ι r) w = core_arithmetic_prop_lem_1546 Finset.univ fun α => S.G (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a (σ α) 0)) 1 1 (polynomial_rings_iff_lem_218 ι (c α)) := by
  cases w with
  | none =>
    refine ⟨fun α => convexMeasureDef_40 (α : ℕ), Fin.rev, fun α => matrix_linear_eq_lem_12532 α, fun α => supp_mem_lem_12 α.2,
      Fin.rev_bijective, ?_⟩
    show AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S 1 (a ∘ Fin.rev) (val_iff_lem_8 ι r) = _
    unfold AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem
    congr 1
    funext α
    simp only [Function.comp_apply]
    rw [matrix_linear_eq_of_zmod_lem_156 S (ha (Fin.rev α))]
    rfl
  | some v =>
    refine ⟨primeSumZmodDef_6 r v, id, matrix_linear_eq_lem_12900 r v, matrix_linear_prop_lem_764 r v, Function.bijective_id, ?_⟩
    show AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S 1 a (fun ω => sumDef_528 (v : ZMod (p ^ 1)) (val_iff_lem_8 ι r ω)) = _
    unfold AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem
    congr 1
    funext α
    rw [matrix_linear_eq_of_zmod_lem_156 S (ha α), zmod_eq_lem_390 v α]
    rfl

private theorem matrix_linear_eq_lem_1902 (l : ℕ) : IsPrimeIffPred22 (convexMeasureDef_40 l : IsSubmoduleIffPred42 p 0) := by
  rw [matrix_linear_iff_lem_298]
  intro h
  have h1 := congrArg (fun b => b l) h
  simp [zmodZmodDef_66, zmodZmodDef_58] at h1

omit [Fact p.Prime] in
private theorem matrix_linear_le_lem_1206 {a : IsSubmoduleIffPred42 p 0} {d : ℕ} (ha : a ∈ PlacedTensorLiouville.MatrixLinearNs1650.low p 0 d) :
    PlacedTensorLiouville.MatrixLinearNs1650.mvpolyPolyDef_42 a 1 ≤ PlacedTensorLiouville.MatrixLinearNs1650.low p 0 d := by
  unfold PlacedTensorLiouville.MatrixLinearNs1650.mvpolyPolyDef_42
  rw [Submodule.span_le, Set.singleton_subset_iff]
  exact Submodule.smul_mem _ _ ha

omit [W.IsDense] in
private theorem sum_le_lem_282 {σ τ : Type} (s : Finset σ) (t : Finset τ) (u : σ → W.M.F) (v : τ → W.M.F) :
    ∑ i ∈ s, ∑ j ∈ t, tensorLiouvilleDef_126 (u i) (v j) ≤ tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 s u) (core_arithmetic_prop_lem_1546 t v) := by
  calc ∑ i ∈ s, ∑ j ∈ t, tensorLiouvilleDef_126 (u i) (v j) ≤ ∑ i ∈ s, tensorLiouvilleDef_126 (u i) (core_arithmetic_prop_lem_1546 t v) :=
        Finset.sum_le_sum fun i _ => PlacedTensorLiouville.MatrixLinearNs370.abs_sum_le_lem_160 (u i) t v
    _ = ∑ i ∈ s, tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 t v) (u i) := Finset.sum_congr rfl fun i _ => convex_measure_eq_lem_500 _ _
    _ ≤ tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 t v) (core_arithmetic_prop_lem_1546 s u) := PlacedTensorLiouville.MatrixLinearNs370.abs_sum_le_lem_160 _ s u
    _ = tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 s u) (core_arithmetic_prop_lem_1546 t v) := convex_measure_eq_lem_500 _ _

omit [W.IsDense] in
private theorem matrix_linear_eq_zero_lem_1368 {f g : ℝ → ℝ≥0} (hf : ∀ μ ∈ U, f μ = 0) (hg : ∀ μ ∉ U, g μ = 0) :
    primeIntegralPrimeDef p f g = 0 := by
  have h : ∀ μ, ((f μ : ℝ) * (g μ : ℝ)) = 0 := by
    intro μ
    by_cases hμ : μ ∈ U
    · simp [hf μ hμ]
    · simp [hg μ hμ]
  unfold primeIntegralPrimeDef
  simp [h]

omit [W.IsDense] in
private theorem matrix_linear_eq_lem_14078 {f : ℝ → ℝ≥0} (hf : CombinatoricsGraphNs812 p f) (hfU : ∀ μ ∈ U, f μ = 0) :
    primeIntegralPrimeDef p f (lam • primeDef_52 p - artinGaloisDef_1432 U) = lam * primeIntegralPrimeDef_2 p f := by
  have h : ∀ μ, ((f μ : ℝ) * ((lam • primeDef_52 p - artinGaloisDef_1432 U) μ : ℝ)) = (lam : ℝ) * (f μ : ℝ) := by
    intro μ
    by_cases hμ : μ ∈ U
    · simp [hfU μ hμ]
    · by_cases hI : μ ∈ matrix_linear_eq_lem_80 p
      · simp [artinGaloisDef_1432, Set.indicator_of_notMem hμ, primeDef_52, Set.indicator_of_mem hI, mul_comm]
      · simp [hf.2 μ hI]
  unfold primeIntegralPrimeDef primeIntegralPrimeDef_2
  simp_rw [h]
  exact integral_const_mul _ _

private theorem matrix_linear_le_lem_1188 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hUo : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p)
    {a : AbsAbsStruct r} (ha : IsConvexMeasureEqPred56 1 a) (haU : ∀ i j, ∀ μ ∈ U, a i j μ = 0) (w u : Node2) :
    0 ≤ tensorLiouvilleDef_126 (IsAbsZmodPropPred8 S 1 a (val_iff_lem_8 ι r) w) (IsAbsZmodPropPred8 S 1 (convexMeasureDef_56 r 1 (artinGaloisDef_1432 U)) (val_iff_lem_8 ι r) u) := by
  have hUT : IsConvexMeasureEqPred56 1 (convexMeasureDef_56 r 1 (artinGaloisDef_1432 U)) := convex_measure_prop_lem_216 hW hUo hUI
  obtain ⟨c, σ, hc, -, -, hz⟩ := bij_exists_lem_2 S (ι := ι) ha w
  obtain ⟨c', σ', hc', -, -, hT⟩ := bij_exists_lem_2 S (ι := ι) hUT u
  rw [hz, hT]
  refine le_trans (le_of_eq ?_) (sum_le_lem_282 _ _ _ _)
  refine (Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => ?_).symm
  refine matrix_linear_eq_zero_lem_562 S (hc α) (hc' β) (AnalyticZeroFree.Cone.convex_measure_eq_lem_460 (ha _) 0) (AnalyticZeroFree.Cone.convex_measure_eq_lem_460 (hUT _) 0)
    (matrix_linear_eq_zero_lem_1368 (U := U) (fun μ hμ => ?_) (fun μ hμ => ?_))
  · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, haU _ 0 μ hμ]
  · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, convex_measure_eq_zero_lem_1066 _ 0 μ hμ]

private theorem matrix_linear_le_lem_472
    (h_step_hyp_7150 : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) {a : AbsAbsStruct r} (ha : IsConvexMeasureEqPred56 1 a) (haU : ∀ i j, ∀ μ ∈ U, a i j μ = 0) (w : Node2) :
    0 ≤ tensorLiouvilleDef_126 (IsAbsZmodPropPred8 S 1 a (val_iff_lem_8 ι r) w) (S.matrixLinearDef_632 (artinGaloisDef_1432 U) lam ι 0 (r + 1)) := by
  obtain ⟨c, σ, hc, polynomial_rings_eq_lem_148, hσ, hz⟩ := bij_exists_lem_2 S (ι := ι) ha w
  have hneg := convex_measure_le_lem_3446 S ha (convex_measure_eq_lem_6850 (ι := ι)) w (WittSubspaceNs122.core_arithmetic_le_lem_6 (IsZmodLePred12 (p ^ (0 + 1)) ι (r + 1)))
  have h_eq_hyp_7668 : (WittSubspaceNs122.core_arithmetic_le_lem_6 (IsZmodLePred12 (p ^ (0 + 1)) ι (r + 1))).mvpoly_poly_eq_lem_14 W = convexMeasureDef_424 W (IsZmodLePred12 (p ^ (0 + 1)) ι (r + 1)) := by
    simp [WittSubspaceNs122.mvpoly_poly_eq_lem_14, WittSubspaceNs122.core_arithmetic_le_lem_6]
  rw [h_eq_hyp_7668] at hneg
  set z := IsAbsZmodPropPred8 S 1 a (val_iff_lem_8 ι r) w with h_step_hyp_5108
  have h_step_hyp_1856 : CombinatoricsGraphNs812 p (lam • primeDef_52 p - artinGaloisDef_1432 U) := CombinatoricsGraphNs812.core_arithmetic_prop_lem_12 (CombinatoricsGraphNs812.smul (convex_measure_subset_lem_40 (p := p)) lam) h_step_hyp_7150.pf.1.1
  set R := core_arithmetic_prop_lem_1546 (Finset.range (r + 1)) fun l => IsCombinatoricsGraphLtPred14 D 1 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p 0)) with h_eq_hyp_7114
  have hR : 0 ≤ tensorLiouvilleDef_126 z R := by
    rw [hz]
    refine le_trans (Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun l _ => ?_) (sum_le_lem_282 _ _ _ _)
    exact matrix_linear_le_lem_1190 S (hc α) (matrix_linear_eq_lem_1902 l) (AnalyticZeroFree.Cone.convex_measure_eq_lem_460 (ha _) 0)
  set Z' := S.IsMatrixLinearExistsPred640 (lam • primeDef_52 p - artinGaloisDef_1432 U) ι (low p 0 (r + 1)) with h_step_hyp_35088
  have IsConvexMeasureExistsPred82 : (lam : ℝ) * sumPrimeDef_8 p 1 a ≤ tensorLiouvilleDef_126 z Z' := by
    rw [hz, convex_measure_eq_lem_500]
    refine le_trans (le_of_eq ?_) (PlacedTensorLiouville.MatrixLinearNs370.abs_sum_le_lem_160 _ _ _)
    have e : ∀ α, tensorLiouvilleDef_126 Z' (S.G (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a (σ α) 0)) 1 1 (polynomial_rings_iff_lem_218 ι (c α))) =
        (lam : ℝ) * primeIntegralPrimeDef_2 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a (σ α) 0)) := by
      intro α
      have hf : CombinatoricsGraphNs812 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a (σ α) 0)) := AnalyticZeroFree.Cone.convex_measure_eq_lem_460 (ha (σ α)) 0
      rw [convex_measure_eq_lem_500, ← S.matrix_linear_eq_lem_13140 hf (hc α) le_rfl, S.matrix_linear_eq_lem_13806 hf h_step_hyp_1856 (matrix_linear_le_lem_1206 (polynomial_rings_eq_lem_148 α)),
        matrix_linear_eq_lem_8304 (hc α) le_rfl, matrix_linear_eq_lem_14078 hf (fun μ hμ => by simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, haU _ 0 μ hμ])]
      simp
    simp_rw [e, ← Finset.mul_sum]
    congr 1
    unfold sumPrimeDef_8 AnalyticZeroFree.Cone.mass_2
    simp only [Finset.range_one, Finset.sum_singleton]
    exact (hσ.sum_comp fun i => primeIntegralPrimeDef_2 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i 0))).symm
  have hsplit := matrix_linear_eq_lem_2744 S (ι := ι) h_step_hyp_7150 (r + 1)
  unfold WittSubspaceNs1120.matrixLinearDef_632
  erw [hsplit]
  have h1 := convex_measure_le_lem_3684 z (Z' ⊞₂ lam • R) (lam • convexMeasureDef_424 W (IsZmodLePred12 (p ^ (0 + 1)) ι (r + 1)))
  have h2 := convex_measure_le_lem_3684 z Z' (lam • R)
  rw [convex_measure_eq_lem_5064] at h1 h2
  have hl : (0 : ℝ) ≤ lam := NNReal.coe_nonneg _
  nlinarith [mul_nonneg hl hR, mul_nonneg hl (by linarith : (0:ℝ) ≤ tensorLiouvilleDef_126 z (convexMeasureDef_424 W (IsZmodLePred12 (p ^ (0 + 1)) ι (r + 1))) + sumPrimeDef_8 p 1 a)]

theorem matrix_linear_le_lem_132 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hUo : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (h_step_hyp_7150 : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam)
    {a : AbsAbsStruct r} (ha : IsConvexMeasureEqPred56 1 a) (haU : ∀ i j, ∀ μ ∈ U, a i j μ = 0) (w u : Node2) :
    0 ≤ tensorLiouvilleDef_126 (IsAbsZmodPropPred8 S 1 a (val_iff_lem_8 ι r) w) (IsConvexMeasureExistsPred2 S U lam ι r u) := by
  have hT := matrix_linear_le_lem_1188 S (ι := ι) hW hUo hUI ha haU w u
  have hV := matrix_linear_le_lem_472 S (ι := ι) h_step_hyp_7150 ha haU w
  unfold IsConvexMeasureExistsPred2
  refine le_trans ?_ (convex_measure_le_lem_3684 _ _ _)
  rw [convex_measure_eq_lem_5064]
  have : (0 : ℝ) ≤ (((r : ℝ≥0) / 2 : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  nlinarith

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs560.MatrixLinearNs546
