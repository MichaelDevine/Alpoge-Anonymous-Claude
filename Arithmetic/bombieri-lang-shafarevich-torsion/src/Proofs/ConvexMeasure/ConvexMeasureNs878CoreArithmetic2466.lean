module

public import Proofs.ConvexMeasure.ConvexMeasureNs878PrimeZmodLe

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ}

abbrev coreArithmeticDef_2466 (p j a b : ℕ) : towerBound → ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1)) := mvpoly_poly_eq_lem_28 (zmodDef_278 p j a) (zmodDef_278 p j b)
def zmodPrimeDef_10 (p j a b : ℕ) [Fact p.Prime] : towerBound → (Fin (j + 1) → ZMod p) × (Fin (j + 1) → ZMod p) :=
  Prod.map (IsZmodZmodLtPred10 p (j + 1)) (IsZmodZmodLtPred10 p (j + 1)) ∘ coreArithmeticDef_2466 p j a b
def convexMeasureDef_128 (W : primeZmodDef_40 p) (j m m' : ℕ) : W.M.F :=
  IsDisjointExistsPred8 W (IsPrimeIffPred4 p j 0 1 ∪ IsPrimeIffPred4 p j m m') (coreArithmeticDef_2466 p j 0 1) (coreArithmeticDef_2466 p j m m')
def convexMeasureDef_454 (W : primeZmodDef_40 p) (j m m' : ℕ) : W.M.F :=
  IsDisjointExistsPred8 W (IsPrimeIffPred4 p j 0 1 ∪ IsPrimeIffPred4 p j m m') (zmodPrimeDef_10 p j 0 1) (zmodPrimeDef_10 p j m m')
def convexMeasureDef_874 (j : ℕ) (θ : ℝ≥0) (u : W.M.F) (i : ℕ) : W.M.F := u ⊞₂ θ • convexMeasureDef_128 W j (2 * i + 2) (2 * i + 3)
def convexMeasureDef_122 (W : primeZmodDef_40 p) (j : ℕ) : W.M.F := matrixDerivDef_4 W (j + 1) (zmodDef_278 p j 0) ⊞₂ matrixDerivDef_4 W (j + 1) (zmodDef_278 p j 1)

theorem convex_measure_eq_lem_1590 {a b : ℕ} (h : a ≠ b) : GeneralPosition (IsPrimeIffPred4 p j a b) (zmodPrimeDef_10 p j a b) :=
  (prime_disjoint_ne_lem_2 h).convex_measure_eq_of_bij_lem ((IsZmodZmodLtPred10 p (j + 1)).prodCongr (IsZmodZmodLtPred10 p (j + 1))).bijective
theorem convex_measure_eq_lem_1434 (D : ConvexMeasureNs90 W) (γ γ' : ℕ → ℝ → ℝ≥0) (a b : ℕ) : convexMeasureDef_624 (IsZmodEqPred32 D γ) (IsZmodEqPred32 D γ') (zmodPrimeDef_10 p j a b) =
    convexMeasureDef_818 D (j + 1) γ (zmodDef_278 p j a) ⊞₂ convexMeasureDef_818 D (j + 1) γ' (zmodDef_278 p j b) := by
  rw [convexMeasureDef_624, IsZmodEqPred32, IsZmodEqPred32]
  congr 2 <;> exact funext fun ω => (IsZmodZmodLtPred10 p (j + 1)).symm_apply_apply _
omit [Fact p.Prime] in
theorem convex_measure_subset_lem_28 {a b d : ℕ} (ha : a < d) (hb : b < d) : IsPrimeIffPred4 p j a b ⊆ IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d :=
  Finset.union_subset (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ (Finset.mem_range.2 ha)))
    (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ (Finset.mem_range.2 hb)))
theorem convex_measure_eq_lem_792 {Γ : Type} [Fintype Γ] [AddCommGroup Γ] {e e' : towerBound → Γ} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 e e')) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => e ω + e' ω) e') :=
  let ⟨u, u', i⟩ := convex_measure_iff_lem_102.1 h
  have sh := Indep.wittSubspaceDef_454 u i fun z => Equiv.addRight z
  convex_measure_iff_lem_102.2 ⟨sh.1, u', sh.2⟩

variable [W.IsDense] {d : ℕ} {Ξ h_step_hyp_16826 : W.M.F}
theorem ConvexMeasureNs108.convex_measure_prop_lem_986 (R : ConvexMeasureNs108 W j d Ξ h_step_hyp_16826) {a b : ℕ} (ha : a < d) (hb : b < d) (hab : a ≠ b) :
    FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_coeff_ne_zero_lem 1 1 (zmodDef_278 p j a) (zmodDef_278 p j b))) := by
  obtain ⟨D⟩ := convex_measure_eq_lem_3700 (W := W)
  have u := (convex_measure_iff_lem_102.1 (convex_measure_prop_of_zmod_lem_168 one_ne_zero 1 (prime_disjoint_ne_lem_2 (p := p) (j := j) hab).deriv_norm_eventually_lem)).1
  rw [← convex_measure_eq_of_zmod_lem_620 (D := D) u]
  refine R.zmodZmodDef_58 D _ (fun _ => ConvexMeasureNs1140.const 1) _ u fun i hi ω ω' e => ?_
  rw [convex_measure_eq_of_zmod_lem_366 _ _ _ _ hi]
  exact congrArg₂ (fun x y => 1 * x + 1 * y) (congrFun e ⟨a, ha⟩) (congrFun e ⟨b, hb⟩)

omit [W.IsDense] in
theorem ConvexMeasureNs108.convex_measure_prop_lem_670 (R : ConvexMeasureNs108 W j d Ξ h_step_hyp_16826) (D : ConvexMeasureNs90 W) {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, ConvexMeasureNs1140 p (γ i)) {a : ℕ}
    (ha : a < d) : FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 (convexMeasureDef_818 D (j + 1) γ (zmodDef_278 p j a)) :=
  R.zmodZmodDef_58 D γ hγ _ (convex_measure_eq_lem_2302 a).deriv_norm_eventually_lem fun _ _ _ _ e => congrFun e ⟨a, ha⟩

theorem ConvexMeasureNs108.convex_measure_eq_lem_2286 (R : ConvexMeasureNs108 W j d Ξ h_step_hyp_16826) (hp : 3 ≤ p) {a b : ℕ} (ha : a < d) (hb : b < d) (hab : a ≠ b) :
    MatrixLinearExpansionNs Ξ (IsMvpolyPolyIdealEqZeroPred12 W fun ω => zmodDef_278 p j a ω + zmodDef_278 p j b ω) (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_coeff_ne_zero_lem 1 1 (zmodDef_278 p j a) (zmodDef_278 p j b))) := by
  have g := prime_disjoint_ne_lem_2 (p := p) (j := j) hab
  have on : ∀ {Z : towerBound → ZMod (p ^ (j + 1))}, IsConvexMeasureEqPred184 Z (coreArithmeticDef_2466 p j a b) → ConvexMeasureConeNs26 (IsPrimeIffPred4 p j a b) (IsMvpolyPolyIdealEqZeroPred12 W Z) := fun f =>
    g.convex_measure_prop_lem_1182 ((convex_measure_eq_lem_6708 (g.deriv_norm_eventually_lem.1.convex_measure_eq_lem_7476 f)).mono f)
  exact (R.two a ha b hb hab _ _ (on (convex_measure_exists_lem_434 (coreArithmeticDef_2466 p j a b) fun x => x.1 + x.2))
    (on (convex_measure_exists_lem_434 (coreArithmeticDef_2466 p j a b) fun x => (IsZmodZmodLtPred10 p _).symm (1 • IsZmodZmodLtPred10 p _ x.1 + 1 • IsZmodZmodLtPred10 p _ x.2)))).trans
    (convex_measure_eq_lem_3940 hp g.deriv_norm_eventually_lem)

theorem ConvexMeasureNs108.convex_measure_prop_lem_700 (R : ConvexMeasureNs108 W j d Ξ h_step_hyp_16826) (hp : 3 ≤ p) {m m' : ℕ} (hm : 2 ≤ m ∧ 2 ≤ m' ∧ m ≠ m') (hd : m < d ∧ m' < d)
    {u b : W.M.F} (hu : ConvexMeasureConeNs2 (coreArithmeticDef_2466 p j 0 1) u) (hb : ConvexMeasureConeNs2 (coreArithmeticDef_2466 p j 0 1) b) (coreArithmeticDef_352 : FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 b)
    (sum_ne_zero_of_abs_lem : MatrixLinearExpansionNs (convexMeasureDef_122 W j) u b) (θ : ℝ≥0) :
    MatrixLinearExpansionNs Ξ (u ⊞₂ θ • convexMeasureDef_128 W j m m') (b ⊞₂ θ • convexMeasureDef_454 W j m m') ∧ FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 (b ⊞₂ θ • convexMeasureDef_454 W j m m') := by
  have g₀ := prime_disjoint_ne_lem_2 (p := p) (j := j) zero_ne_one
  have g₁ := prime_disjoint_ne_lem_2 (p := p) (j := j) hm.2.2
  have lin_indep_submodule_disjoint_exists_lem : Disjoint (IsPrimeIffPred4 p j 0 1) (IsPrimeIffPred4 p j m m') := disjoint_eq_lem_14 (by omega)
  have g := g₀.mvpoly_poly_eq_lem_28 g₁ lin_indep_submodule_disjoint_exists_lem
  have cone := abs_prop_lem_42 R.matrix_linear_eq_lem_3368
  let A : towerBound → _ := fun ω => coreArithmeticDef_2466 p j 0 1 ω + coreArithmeticDef_2466 p j m m' ω
  let A' : towerBound → _ := fun ω => zmodPrimeDef_10 p j 0 1 ω + zmodPrimeDef_10 p j m m' ω
  obtain ⟨core_arithmetic_mem_lem_1174, -, iA⟩ := convex_measure_iff_lem_102.1 (convex_measure_eq_lem_792 (core_arithmetic_eq_lem_4472 g.deriv_norm_eventually_lem))
  obtain ⟨h_eq_hyp_3112, -, h_step_hyp_52014⟩ := convex_measure_iff_lem_102.1 (convex_measure_eq_lem_792 (core_arithmetic_eq_lem_4472 ((convex_measure_eq_lem_1590 zero_ne_one).mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1590 hm.2.2) lin_indep_submodule_disjoint_exists_lem).deriv_norm_eventually_lem))
  simp only [add_comm (coreArithmeticDef_2466 p j m m' _)] at core_arithmetic_mem_lem_1174 iA
  simp only [add_comm (zmodPrimeDef_10 p j m m' _)] at h_eq_hyp_3112 h_step_hyp_52014
  replace h_step_hyp_52014 : Indep A' (coreArithmeticDef_2466 p j 0 1) := h_step_hyp_52014.mono (fun _ _ e => e) fun _ _ e =>
    ((IsZmodZmodLtPred10 p (j + 1)).prodCongr (IsZmodZmodLtPred10 p (j + 1))).injective e
  have eA := convex_measure_eq_zero_lem_1022 (W := W) (convex_measure_prop_lem_866 core_arithmetic_mem_lem_1174).2.2
  have h_eq_hyp_9048 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_coeff_ne_zero_lem 1 1 (zmodDef_278 p j 0) (zmodDef_278 p j m)) (mvpoly_poly_coeff_ne_zero_lem 1 1 (zmodDef_278 p j 1) (zmodDef_278 p j m'))) := by
    convert h_eq_hyp_3112.comp (convex_measure_eq_lem_4216 ((IsZmodZmodLtPred10 p (j + 1)).symm.prodCongr (IsZmodZmodLtPred10 p (j + 1)).symm)) using 1
    funext ω
    simp [mvpoly_poly_coeff_ne_zero_lem, zmodPrimeDef_10]
  have eB := convex_measure_eq_zero_lem_1022 (W := W) (convex_measure_iff_lem_102.1 h_eq_hyp_9048).2.2
  have matrix_linear_le_lem_188 : IsMvpolyPolyIdealEqZeroPred12 W A' = IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_coeff_ne_zero_lem 1 1 (zmodDef_278 p j 0) (zmodDef_278 p j m)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_coeff_ne_zero_lem 1 1 (zmodDef_278 p j 1) (zmodDef_278 p j m')) := by
    rw [← eB.1]
    refine convex_measure_eq_lem_5488 (fun ω ω' e => ?_) fun ω ω' e => ?_ <;> simpa [A', mvpoly_poly_coeff_ne_zero_lem, zmodPrimeDef_10] using e
  have k₀ := R.convex_measure_prop_lem_986 (a := 0) (by omega) hd.1 (by omega)
  have k₁ := R.convex_measure_prop_lem_986 (a := 1) (by omega) hd.2 (by omega)
  have polynomial_rings_eq_lem_3802 : FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 (θ • IsMvpolyPolyIdealEqZeroPred12 W A') := cone.smul θ _ (matrix_linear_le_lem_188 ▸ cone.box _ k₀ _ k₁)
  have norm_le_lem : MatrixLinearExpansionNs Ξ (IsMvpolyPolyIdealEqZeroPred12 W A) (IsMvpolyPolyIdealEqZeroPred12 W A') := by
    rw [matrix_linear_le_lem_188, show IsMvpolyPolyIdealEqZeroPred12 W A = _ from eA.1]
    exact (convex_measure_le_lem_3902 R.matrix_linear_eq_lem_3368 k₀ k₁ (R.convex_measure_eq_lem_2286 hp (by omega) hd.1 (by omega)) (R.convex_measure_eq_lem_2286 hp (by omega) hd.2 (by omega))).2
      (eB.2.trans eA.2.symm).le
  have nu : MatrixLinearExpansionNs Ξ u b := by
    rw [MatrixLinearExpansionNs, R.two 0 (by omega) 1 (by omega) zero_ne_one _ _ (g₀.convex_measure_prop_lem_1182 hu) (g₀.convex_measure_prop_lem_1182 hb)]
    exact sum_ne_zero_of_abs_lem
  have n₁ : MatrixLinearExpansionNs Ξ (u ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W A) (b ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W A') := (convex_measure_le_lem_3902 R.matrix_linear_eq_lem_3368 coreArithmeticDef_352 polynomial_rings_eq_lem_3802 nu (core_arithmetic_prop_of_prime_lem_38 norm_le_lem θ)).2 (by
    rw [convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, convex_measure_eq_lem_500, convex_measure_eq_lem_500 u, convex_measure_eq_zero_lem_192 iA (convex_measure_eq_lem_3042 core_arithmetic_mem_lem_1174.1) (convex_measure_eq_lem_6708 core_arithmetic_mem_lem_1174.1) hu,
      convex_measure_eq_zero_lem_192 h_step_hyp_52014 (convex_measure_eq_lem_3042 h_eq_hyp_3112.1) (convex_measure_eq_lem_6708 h_eq_hyp_3112.1) hb])
  set B := WittSubspaceNs122.core_arithmetic_le_lem_6 (IsPrimeIffPred4 p j 0 1 ∪ IsPrimeIffPred4 p j m m')
  have coreArithmeticDef_1330 : IsConvexMeasureEqPred184 A (mvpoly_poly_eq_lem_28 (coreArithmeticDef_2466 p j 0 1) (coreArithmeticDef_2466 p j m m')) := convex_measure_exists_lem_434 (mvpoly_poly_eq_lem_28 _ _) fun x => x.1 + x.2
  have h_step_hyp_39374 : IsConvexMeasureEqPred184 A' (mvpoly_poly_eq_lem_28 (coreArithmeticDef_2466 p j 0 1) (coreArithmeticDef_2466 p j m m')) :=
    convex_measure_exists_lem_434 (mvpoly_poly_eq_lem_28 _ _) fun x => Prod.map (IsZmodZmodLtPred10 p _) (IsZmodZmodLtPred10 p _) x.1 + Prod.map (IsZmodZmodLtPred10 p _) (IsZmodZmodLtPred10 p _) x.2
  have ou : B.ArtinGaloisNs2186 u := convex_measure_eq_lem_4428 g.is (hu.mono (convex_measure_eq_lem_7102 _ _))
  have IsNormAbsLtPred : B.ArtinGaloisNs2186 b := convex_measure_eq_lem_4428 g.is (hb.mono (convex_measure_eq_lem_7102 _ _))
  have h_step_hyp_42044 : B.ArtinGaloisNs2186 (IsMvpolyPolyIdealEqZeroPred12 W A) := convex_measure_eq_lem_4428 g.is ((convex_measure_eq_lem_6708 core_arithmetic_mem_lem_1174.1).mono coreArithmeticDef_1330)
  have h_step_hyp_3222 : B.ArtinGaloisNs2186 (IsMvpolyPolyIdealEqZeroPred12 W A') := convex_measure_eq_lem_4428 g.is ((convex_measure_eq_lem_6708 h_eq_hyp_3112.1).mono h_step_hyp_39374)
  have combinatoricsGraphDef_234 : FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 (B.mvpoly_poly_eq_lem_14 W) := by
    rw [disjoint_eq_lem_66]
    exact R.neg _ (Finset.union_subset (convex_measure_subset_lem_28 (by omega) (by omega)) (convex_measure_subset_lem_28 hd.1 hd.2))
  have kt : FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 (B.top W) := by
    obtain ⟨D⟩ := convex_measure_eq_lem_3700 (W := W)
    have h_lt_hyp_1158 : ∀ a < d, FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 (IsMvpolyPolyIdealEqZeroPred12 W (zmodDef_278 p j a)) := fun a ha =>
      convex_measure_eq_of_zmod_lem_620 (D := D) (convex_measure_eq_lem_2302 (p := p) (j := j) a).deriv_norm_eventually_lem ▸ R.convex_measure_prop_lem_670 D (fun _ => ConvexMeasureNs1140.const 1) ha
    rw [g.is.top, (convex_measure_eq_zero_lem_1022 (g₀.mvpoly_poly_val_le_lem g₁ lin_indep_submodule_disjoint_exists_lem)).1, (convex_measure_eq_zero_lem_1022 (convex_measure_iff_lem_102.1 g₀.deriv_norm_eventually_lem).2.2).1,
      (convex_measure_eq_zero_lem_1022 (convex_measure_iff_lem_102.1 g₁.deriv_norm_eventually_lem).2.2).1]
    exact cone.box _ (cone.box _ (h_lt_hyp_1158 0 (by omega)) _ (h_lt_hyp_1158 1 (by omega))) _ (cone.box _ (h_lt_hyp_1158 m hd.1) _ (h_lt_hyp_1158 m' hd.2))
  have k₂ := cone.box _ coreArithmeticDef_352 _ polynomial_rings_eq_lem_3802
  rw [convexMeasureDef_128, convexMeasureDef_454, IsDisjointExistsPred8, IsDisjointExistsPred8, ← disjoint_eq_lem_66, convex_measure_eq_lem_928 ou h_step_hyp_42044, convex_measure_eq_lem_928 IsNormAbsLtPred h_step_hyp_3222]
  refine ⟨(convex_measure_le_lem_3902 R.matrix_linear_eq_lem_3368 k₂ (cone.smul θ _ combinatoricsGraphDef_234) n₁ (convex_measure_eq_zero_lem_328 _ _)).2 ?_, cone.box _ k₂ _ (cone.smul θ _ combinatoricsGraphDef_234)⟩
  have h₁ := convex_measure_le_lem_2950 (x := u ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W A) R.matrix_linear_eq_lem_3368 k₂ kt
  have h₂ : _ + _ = _ := convex_measure_eq_zero_lem_62 ((closed_abs_eq_lem_8 B).1.box _ ou _ ((closed_abs_eq_lem_8 B).1.smul θ _ h_step_hyp_42044))
  have h₃ : _ + _ = _ := convex_measure_eq_zero_lem_62 ((closed_abs_eq_lem_8 B).1.box _ IsNormAbsLtPred _ ((closed_abs_eq_lem_8 B).1.smul θ _ h_step_hyp_3222))
  rw [n₁, zero_mul, add_zero] at h₁
  rw [convex_measure_eq_lem_5064, convex_measure_eq_lem_5064]
  exact mul_le_mul_of_nonneg_left (by linarith) θ.2

omit [W.IsDense] in
theorem convex_measure_prop_lem_536 {u : W.M.F} (hu : ConvexMeasureConeNs2 (coreArithmeticDef_2466 p j 0 1) u) (θ : ℝ≥0) (i : ℕ) :
    ConvexMeasureConeNs26 (IsPrimeIffPred4 p j 0 1 ∪ IsPrimeIffPred4 p j (2 * i + 2) (2 * i + 3)) (convexMeasureDef_874 j θ u i) :=
  (closed_disjoint_abs_exists_lem _).1.box _ (((prime_disjoint_ne_lem_2 zero_ne_one).convex_measure_prop_lem_1182 hu).mono Finset.subset_union_left) _
    ((closed_disjoint_abs_exists_lem _).1.smul θ _
      (convex_measure_prop_of_disjoint_lem_10 (prime_disjoint_ne_lem_2 zero_ne_one) (prime_disjoint_ne_lem_2 (by omega)) (disjoint_eq_lem_14 (by omega))))

theorem IsAbsPropPred (D : ConvexMeasureNs90 W) (hp : 3 ≤ p) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, ConvexMeasureNs1140 p (γ i)) (hγ' : ∀ i, ConvexMeasureNs1140 p (γ' i))
    (θ : ℝ≥0) {u ξ : W.M.F} (hu : ConvexMeasureConeNs2 (coreArithmeticDef_2466 p j 0 1) u)
    (sum_ne_zero_of_abs_lem : MatrixLinearExpansionNs (convexMeasureDef_122 W j) u (convexMeasureDef_818 D (j + 1) γ (zmodDef_278 p j 0) ⊞₂ convexMeasureDef_818 D (j + 1) γ' (zmodDef_278 p j 1)))
    (hξ : ξ = convexMeasureDef_818 D (j + 1) (γ - fun _ _ => θ) (zmodDef_278 p j 0) ⊞₂ convexMeasureDef_818 D (j + 1) (γ' - fun _ _ => θ) (zmodDef_278 p j 1)) :
    ∃ C : ℝ, ∀ m N : ℕ, ∃ r, 0 ≤ r ∧ norm_integral_eq_of_measurable_lem (IsPolynomialRingsExistsPred102 (fun i => convexMeasureDef_874 j θ u (m + i)) N) ^ 2 + r ^ 2 ≤ norm_integral_eq_of_measurable_lem ξ ^ 2 + C / (N + 1) ∧
      ∀ x, ConvexMeasureConeNs26 (IsPrimeIffPred4 p j 0 1) x →
        convexMeasureDef_746 (convexMeasureDef_122 W j) x ξ ≤ dist x (IsPolynomialRingsExistsPred102 (fun i => convexMeasureDef_874 j θ u (m + i)) N) + r + √(C / (N + 1)) := by
  have g₀ := prime_disjoint_ne_lem_2 (p := p) (j := j) zero_ne_one
  obtain ⟨u₀, u₁, -⟩ := convex_measure_iff_lem_102.1 g₀.deriv_norm_eventually_lem
  have data := (convex_measure_prop_lem_786 (n := j + 1) D hγ θ).convexMeasureDef_624 (convex_measure_prop_lem_786 (n := j + 1) D hγ' θ)
  have pos : ∀ {γ : ℕ → ℝ → ℝ≥0}, (∀ i, ConvexMeasureNs1140 p (γ i)) → ∀ i, ConvexMeasureNs1140 p ((γ - fun _ _ => θ : ℕ → ℝ → ℝ≥0) i) :=
    fun hγ i => (hγ i).core_arithmetic_prop_lem_12 measurable_const
  have low : ∀ {γ : ℕ → ℝ → ℝ≥0}, (∀ i, ConvexMeasureNs1140 p (γ i)) → ∀ i, ConvexMeasureNs1140 p ((γ ⊓ fun _ _ => θ) i) :=
    fun hγ i => (hγ i).min measurable_const
  have split : ∀ γ : ℕ → ℝ → ℝ≥0, (γ - fun _ _ => θ) + (γ ⊓ fun _ _ => θ) = γ := fun γ => by
    funext i μ
    exact tsub_add_min
  have h_step_hyp_50782 : ConvexMeasureConeNs2 (coreArithmeticDef_2466 p j 0 1) ξ := hξ ▸ convex_measure_prop_lem_528 (convex_measure_eq_lem_2480 (pos hγ)).eqv (convex_measure_eq_lem_2480 (pos hγ')).eqv g₀.deriv_norm_eventually_lem
  have artin_galois_le_lem_2990 := (convex_measure_eq_lem_4204 D (pos hγ) (pos hγ') (low hγ) (low hγ') g₀.deriv_norm_eventually_lem).1
  rw [split, split, ← hξ, ← convex_measure_eq_lem_1434 D (γ ⊓ _)] at artin_galois_le_lem_2990
  have hip : θ * tensorLiouvilleDef_126 ξ (IsMvpolyPolyIdealEqZeroPred12 W (zmodPrimeDef_10 p j 0 1)) ≤
      tensorLiouvilleDef_126 ξ (convexMeasureDef_624 (IsZmodEqPred32 D (γ ⊓ fun _ _ => θ)) (IsZmodEqPred32 D (γ' ⊓ fun _ _ => θ)) (zmodPrimeDef_10 p j 0 1)) := by
    have one : ∀ {γ : ℕ → ℝ → ℝ≥0}, (∀ i, ConvexMeasureNs1140 p (γ i)) → ∀ {L : towerBound → ZMod (p ^ (j + 1))}, MatrixLinearNs1134 L →
        tensorLiouvilleDef_126 (convexMeasureDef_818 D _ (γ - fun _ _ => θ) L) (convexMeasureDef_818 D _ (fun _ _ => θ) L) =
          tensorLiouvilleDef_126 (convexMeasureDef_818 D _ (γ - fun _ _ => θ) L) (convexMeasureDef_818 D _ (γ ⊓ fun _ _ => θ) L) := fun {γ} hγ L hL => by
      rw [(sum_integral_mem_of_zmod_lem_6 (pos hγ) (fun _ => ConvexMeasureNs1140.const θ) 1 hL).2.2, (sum_integral_mem_of_zmod_lem_6 (pos hγ) (low hγ) 1 hL).2.2]
      refine Finset.sum_congr rfl fun i _ => congrArg _ (funext fun μ => ?_)
      rcases le_total (γ i μ) θ with h | h <;> simp [h, tsub_eq_zero_of_le]
    rw [← convex_measure_eq_lem_5064, convex_measure_eq_lem_5488 (Z := zmodPrimeDef_10 p j 0 1) (Z' := coreArithmeticDef_2466 p j 0 1) (convex_measure_exists_lem_434 _ _) fun _ _ e =>
        ((IsZmodZmodLtPred10 p (j + 1)).prodCongr (IsZmodZmodLtPred10 p (j + 1))).injective e,
      (convex_measure_eq_zero_lem_1022 (convex_measure_iff_lem_102.1 g₀.deriv_norm_eventually_lem).2.2).1, convex_measure_eq_lem_5054, ← convex_measure_eq_lem_1898 D θ u₀, ← convex_measure_eq_lem_1898 D θ u₁, convex_measure_eq_lem_1434, hξ,
      (convex_measure_eq_lem_4204 D (pos hγ) (pos hγ') (low hγ) (low hγ') g₀.deriv_norm_eventually_lem).2,
      (convex_measure_eq_lem_4204 D (pos hγ) (pos hγ') (fun _ => ConvexMeasureNs1140.const θ) (fun _ => ConvexMeasureNs1140.const θ) g₀.deriv_norm_eventually_lem).2,
      one hγ u₀, one hγ' u₁]
  refine ⟨norm_integral_eq_of_measurable_lem (convexMeasureDef_624 (IsZmodEqPred32 D ((fun _ _ => θ) - γ)) (IsZmodEqPred32 D ((fun _ _ => θ) - γ')) (zmodPrimeDef_10 p j 0 1)) ^ 2, fun m N => ?_⟩
  obtain ⟨Ξ, h_step_hyp_16826, R⟩ := convex_measure_exists_lem_546 W j (2 * (m + N) + 4)
  obtain ⟨b₁, b₂⟩ := data.IsPolynomialRingsExistsPred102 (convex_measure_eq_lem_1590 zero_ne_one) (J := fun i => IsPrimeIffPred4 p j (2 * (m + i) + 2) (2 * (m + i) + 3))
    (fun i => convex_measure_eq_lem_1590 (by omega)) (fun i => disjoint_eq_lem_14 (by omega)) (fun i i' h => disjoint_eq_lem_14 (by omega))
    (h_step_hyp_50782.mono fun _ _ e => ((IsZmodZmodLtPred10 p (j + 1)).prodCongr (IsZmodZmodLtPred10 p (j + 1))).injective e) hip N
  rw [← artin_galois_le_lem_2990] at b₁ b₂
  have cone := abs_prop_lem_42 R.matrix_linear_eq_lem_3368
  have step := fun i => R.convex_measure_prop_lem_700 hp (m := 2 * (m + min i N) + 2) (m' := 2 * (m + min i N) + 3) (by omega)
    (by omega) hu (convex_measure_prop_lem_528 (convex_measure_eq_lem_2480 hγ).eqv (convex_measure_eq_lem_2480 hγ').eqv g₀.deriv_norm_eventually_lem)
    (cone.box _ (R.convex_measure_prop_lem_670 D hγ (by omega)) _ (R.convex_measure_prop_lem_670 D hγ' (by omega))) sum_ne_zero_of_abs_lem θ
  have d3 := convex_measure_le_lem_3434 R.matrix_linear_eq_lem_3368 (fun i => (step i).2) (fun i => (step i).1) N
  rw [deriv_eq_lem_580 (v := fun i => convexMeasureDef_874 j θ u (m + i)) fun i hi => by rw [min_eq_left hi, convexMeasureDef_874],
    deriv_eq_lem_580 (u := fun i => _ ⊞₂ θ • convexMeasureDef_454 W j _ _) fun i hi => by rw [min_eq_left hi]] at d3
  refine ⟨_, convex_measure_le_lem_3508 _ _ _, d3.trans b₁, fun x hx => ?_⟩
  rw [convexMeasureDef_122, ← R.two 0 (by omega) 1 (by omega) zero_ne_one _ _ hx (g₀.convex_measure_prop_lem_1182 h_step_hyp_50782), add_assoc]
  exact (convex_measure_le_lem_1928 _ _ _ _).trans (add_le_add (convex_measure_le_lem_3152 _ _ _) ((convex_measure_le_lem_1928 _ _ _ _).trans
    (add_le_add le_rfl ((convex_measure_le_lem_3152 _ _ _).trans (Real.le_sqrt_of_sq_le b₂)))))

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
