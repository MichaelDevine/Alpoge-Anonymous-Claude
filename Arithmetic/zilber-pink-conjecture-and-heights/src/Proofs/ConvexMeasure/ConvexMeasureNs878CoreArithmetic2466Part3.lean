module

public import Proofs.ConvexMeasure.ConvexMeasureNs878PrimeZmodLePart3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878 (deriv_eq_lem_580 convex_measure_eq_of_disjoint_lem convex_measure_prop_of_disjoint_lem_10 core_arithmetic_prop_of_prime_lem_38 IsDisjointExistsPred8 convex_measure_eq_lem_4428)
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878 (convex_measure_eq_zero_lem_62)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (IsPolynomialRingsExistsPred102 convex_measure_le_lem_3152 convex_measure_le_lem_3508 convex_measure_le_lem_1928 convex_measure_eq_lem_470 convex_measure_le_lem_2950)
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (convex_measure_le_lem_3434)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370 _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878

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

theorem convex_measure_eq_lem_1590 {a b : ℕ} (h : a ≠ b) : GeneralPosition (IsPrimeIffPred4 p j a b) (zmodPrimeDef_10 p j a b) := by
  unfold zmodPrimeDef_10
  exact (prime_disjoint_ne_lem_2 h).convex_measure_eq_of_bij_lem ((IsZmodZmodLtPred10 p (j + 1)).bijective.prodMap (IsZmodZmodLtPred10 p (j + 1)).bijective)

theorem convex_measure_eq_lem_1434 (D : ConvexMeasureNs90 W) (γ γ' : ℕ → ℝ → ℝ≥0) (a b : ℕ) :
    convexMeasureDef_624 (IsZmodEqPred32 D γ) (IsZmodEqPred32 D γ') (zmodPrimeDef_10 p j a b) =
      convexMeasureDef_818 D (j + 1) γ (zmodDef_278 p j a) ⊞₂ convexMeasureDef_818 D (j + 1) γ' (zmodDef_278 p j b) := by
  simp only [convexMeasureDef_624, IsZmodEqPred32, zmodPrimeDef_10]
  congr 2 <;> funext ω <;> simp [Function.comp]

omit [Fact p.Prime] in
theorem convex_measure_subset_lem_28 {a b d : ℕ} (ha : a < d) (hb : b < d) :
    IsPrimeIffPred4 p j a b ⊆ IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d := by
  intro x hx
  simp only [IsPrimeIffPred4, IsZmodLePred12, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_range] at hx ⊢
  rcases hx with rfl | rfl
  exacts [⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩]

theorem convex_measure_eq_lem_792 {Γ : Type} [Fintype Γ] [AddCommGroup Γ] {e e' : towerBound → Γ} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 e e')) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => e ω + e' ω) e') := by
  have hf : Function.Bijective fun q : Γ × Γ => (q.1 + q.2, q.2) :=
    Function.bijective_iff_has_inverse.2 ⟨fun q => (q.1 - q.2, q.2), fun q => by simp,
        fun q => by simp⟩
  exact convex_measure_prop_of_bij_lem_18 h hf

private theorem core_arithmetic_prop_lem_222 {A B C : Type} {a : towerBound → A} {b : towerBound → B} (f : A → B → C) :
    IsConvexMeasureEqPred184 (fun ω => f (a ω) (b ω)) (mvpoly_poly_eq_lem_28 a b) :=
  fun _ _ h => congrArg (fun q : A × B => f q.1 q.2) h

private theorem convex_measure_prop_of_zmod_lem_220 {Z : towerBound → ZMod (p ^ (j + 1))} (IsConvexMeasureExistsPred82 : Loc Z) {a b : ℕ} (hab : a ≠ b)
    (h : IsConvexMeasureEqPred184 Z (mvpoly_poly_eq_lem_28 (zmodDef_278 p j a) (zmodDef_278 p j b))) : ConvexMeasureConeNs26 (IsPrimeIffPred4 p j a b) (IsMvpolyPolyIdealEqZeroPred12 W Z) :=
  ((convex_measure_eq_lem_6708 IsConvexMeasureExistsPred82).mono h).convex_measure_prop_lem_1182 (prime_disjoint_ne_lem_2 hab).matrix_linear_eq_of_finrank_lem

private theorem convex_measure_prop_of_zmod_lem_126 (c c' : ZMod p) (a b : ℕ) :
    IsConvexMeasureEqPred184 (mvpoly_poly_coeff_ne_zero_lem c c' (zmodDef_278 p j a) (zmodDef_278 p j b)) (mvpoly_poly_eq_lem_28 (zmodDef_278 p j a) (zmodDef_278 p j b)) :=
  core_arithmetic_prop_lem_222 fun x y => (IsZmodZmodLtPred10 p (j + 1)).symm (c • IsZmodZmodLtPred10 p (j + 1) x + c' • IsZmodZmodLtPred10 p (j + 1) y)

private theorem convex_measure_eq_lem_7436 (a b : ℕ) : IsConvexMeasureEqPred184 (zmodPrimeDef_10 p j a b) (coreArithmeticDef_2466 p j a b) := by
  unfold zmodPrimeDef_10; exact convex_measure_exists_lem_434 _ _

private theorem convex_measure_eq_lem_6796 (a b : ℕ) : IsConvexMeasureEqPred184 (coreArithmeticDef_2466 p j a b) (zmodPrimeDef_10 p j a b) := fun ω ω' h => by
  simpa [zmodPrimeDef_10] using congrArg (Prod.map (IsZmodZmodLtPred10 p (j + 1)).symm (IsZmodZmodLtPred10 p (j + 1)).symm) h

variable [W.IsDense] {d : ℕ} {Ξ h_step_hyp_16826 : W.M.F}

private theorem convex_measure_eq_lem_4846 (D : ConvexMeasureNs90 W) : IsMvpolyPolyIdealEqZeroPred12 W (zmodPrimeDef_10 p j 0 1) =
    convexMeasureDef_818 D (j + 1) (fun _ => 1) (zmodDef_278 p j 0) ⊞₂ convexMeasureDef_818 D (j + 1) (fun _ => 1) (zmodDef_278 p j 1) := by
  rw [convex_measure_eq_of_zmod_lem_620 (convex_measure_eq_lem_2302 0).deriv_norm_eventually_lem, convex_measure_eq_of_zmod_lem_620 (convex_measure_eq_lem_2302 1).deriv_norm_eventually_lem,
    ← ((convex_measure_eq_lem_2302 0).mvpoly_poly_val_le_lem (convex_measure_eq_lem_2302 1)
      (Finset.disjoint_singleton.2 (prime_iff_lem_12.not.2 zero_ne_one)) |> convex_measure_eq_zero_lem_1022).1]
  exact convex_measure_eq_lem_5488 (convex_measure_eq_lem_7436 0 1) (convex_measure_eq_lem_6796 0 1)

theorem ConvexMeasureNs108.convex_measure_prop_lem_986 (R : ConvexMeasureNs108 W j d Ξ h_step_hyp_16826) {a b : ℕ} (ha : a < d) (hb : b < d) (hab : a ≠ b) :
    FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_coeff_ne_zero_lem 1 1 (zmodDef_278 p j a) (zmodDef_278 p j b))) := by
  obtain ⟨D⟩ := convex_measure_eq_lem_3700 (W := W)
  have hU : MatrixLinearNs1134 (mvpoly_poly_coeff_ne_zero_lem (1 : ZMod p) 1 (zmodDef_278 p j a) (zmodDef_278 p j b)) :=
    (convex_measure_prop_lem_866 (convex_measure_prop_of_zmod_lem_168 one_ne_zero 1 (prime_disjoint_ne_lem_2 hab).deriv_norm_eventually_lem)).1
  have h := R.zmodZmodDef_58 D (fun _ => 1) (fun _ => ConvexMeasureNs1140.const 1) _ hU fun i hi => by
    rw [convex_measure_eq_of_zmod_lem_366 1 1 _ _ hi]
    intro ω ω' h
    have ha' := congrFun h ⟨a, ha⟩
    have hb' := congrFun h ⟨b, hb⟩
    simp only at ha' hb'
    simp [ha', hb']
  rwa [convex_measure_eq_of_zmod_lem_620 hU] at h

omit [W.IsDense] in
theorem ConvexMeasureNs108.convex_measure_prop_lem_670 (R : ConvexMeasureNs108 W j d Ξ h_step_hyp_16826) (D : ConvexMeasureNs90 W) {γ : ℕ → ℝ → ℝ≥0}
    (hγ : ∀ i, ConvexMeasureNs1140 p (γ i)) {a : ℕ}
    (ha : a < d) : FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 (convexMeasureDef_818 D (j + 1) γ (zmodDef_278 p j a)) := by
  refine R.zmodZmodDef_58 D γ hγ _ (convex_measure_eq_lem_2302 a).deriv_norm_eventually_lem fun i _ ω ω' h => ?_
  have := congrFun h ⟨a, ha⟩
  simpa using this

theorem ConvexMeasureNs108.convex_measure_eq_lem_2286 (R : ConvexMeasureNs108 W j d Ξ h_step_hyp_16826) (hp : 3 ≤ p) {a b : ℕ} (ha : a < d) (hb : b < d)
    (hab : a ≠ b) :
    MatrixLinearExpansionNs Ξ (IsMvpolyPolyIdealEqZeroPred12 W fun ω => zmodDef_278 p j a ω + zmodDef_278 p j b ω) (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_coeff_ne_zero_lem 1 1 (zmodDef_278 p j a) (zmodDef_278 p j b))) := by
  have hU := (prime_disjoint_ne_lem_2 (p := p) (j := j) hab).deriv_norm_eventually_lem
  have hP : MatrixLinearNs1134 (mvpoly_poly_coeff_ne_zero_lem (1 : ZMod p) 1 (zmodDef_278 p j a) (zmodDef_278 p j b)) :=
      (convex_measure_prop_lem_866 (convex_measure_prop_of_zmod_lem_168 one_ne_zero 1 hU)).1
  have hS : MatrixLinearNs1134 fun ω => zmodDef_278 p j a ω + zmodDef_278 p j b ω := (convex_measure_prop_lem_866 (convex_measure_eq_lem_792 hU)).1
  unfold MatrixLinearExpansionNs
  rw [R.two a ha b hb hab _ _ (convex_measure_prop_of_zmod_lem_220 hS.1 hab (core_arithmetic_prop_lem_222 (· + ·)))
    (convex_measure_prop_of_zmod_lem_220 hP.1 hab (convex_measure_prop_of_zmod_lem_126 1 1 a b))]
  exact convex_measure_eq_lem_3940 hp hU

theorem ConvexMeasureNs108.convex_measure_prop_lem_700 (R : ConvexMeasureNs108 W j d Ξ h_step_hyp_16826) (hp : 3 ≤ p) {m m' : ℕ} (hm : 2 ≤ m ∧ 2 ≤ m' ∧ m ≠ m')
    (hd : m < d ∧ m' < d)
    {u b : W.M.F} (hu : ConvexMeasureConeNs2 (coreArithmeticDef_2466 p j 0 1) u) (hb : ConvexMeasureConeNs2 (coreArithmeticDef_2466 p j 0 1) b) (coreArithmeticDef_352 : FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 b)
    (sum_ne_zero_of_abs_lem : MatrixLinearExpansionNs (convexMeasureDef_122 W j) u b) (θ : ℝ≥0) :
    MatrixLinearExpansionNs Ξ (u ⊞₂ θ • convexMeasureDef_128 W j m m') (b ⊞₂ θ • convexMeasureDef_454 W j m m') ∧
      FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 (b ⊞₂ θ • convexMeasureDef_454 W j m m') := by
  obtain ⟨h_le_hyp_4158, h_step_hyp_59280, hmm⟩ := hm
  obtain ⟨h_finrank_le_hyp_74, h_step_hyp_11806⟩ := hd
  have d0 : 0 < d := by omega
  have d1 : 1 < d := by omega
  have hIJ : Disjoint (IsPrimeIffPred4 p j 0 1) (IsPrimeIffPred4 p j m m') := disjoint_eq_lem_14 (by omega)
  have matrix_exists_lem_38 : FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 (convexMeasureDef_424 W (IsPrimeIffPred4 p j 0 1 ∪ IsPrimeIffPred4 p j m m')) :=
    R.neg _ (Finset.union_subset (convex_measure_subset_lem_28 d0 d1) (convex_measure_subset_lem_28 h_finrank_le_hyp_74 h_step_hyp_11806))
  have CardStruct90 := abs_prop_lem_42 R.matrix_linear_eq_lem_3368
  have i0 := (prime_disjoint_ne_lem_2 (p := p) (j := j) (show 0 ≠ m by omega)).mvpoly_poly_val_le_lem
      (prime_disjoint_ne_lem_2 (show 1 ≠ m' by omega))
    (disjoint_eq_lem_14 (by omega))
  have matrixLinearDef_988 : Indep (fun ω => zmodDef_278 p j 0 ω + zmodDef_278 p j m ω) (fun ω => zmodDef_278 p j 1 ω + zmodDef_278 p j m' ω) :=
    i0.mono (core_arithmetic_prop_lem_222 (· + ·)) (core_arithmetic_prop_lem_222 (· + ·))
  have val_fld_2604 : Indep (mvpoly_poly_coeff_ne_zero_lem (1 : ZMod p) 1 (zmodDef_278 p j 0) (zmodDef_278 p j m))
      (mvpoly_poly_coeff_ne_zero_lem (1 : ZMod p) 1 (zmodDef_278 p j 1) (zmodDef_278 p j m')) :=
    i0.mono (convex_measure_prop_of_zmod_lem_126 1 1 0 m) (convex_measure_prop_of_zmod_lem_126 1 1 1 m')
  have coreArithmeticDef_1410 : IsMvpolyPolyIdealEqZeroPred12 W (fun ω => coreArithmeticDef_2466 p j 0 1 ω + coreArithmeticDef_2466 p j m m' ω) =
      IsMvpolyPolyIdealEqZeroPred12 W (fun ω => zmodDef_278 p j 0 ω + zmodDef_278 p j m ω) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W (fun ω => zmodDef_278 p j 1 ω + zmodDef_278 p j m' ω) :=
    (convex_measure_eq_zero_lem_1022 matrixLinearDef_988).1
  have coreArithmeticDef_430 : IsMvpolyPolyIdealEqZeroPred12 W (fun ω => zmodPrimeDef_10 p j 0 1 ω + zmodPrimeDef_10 p j m m' ω) =
      IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_coeff_ne_zero_lem (1 : ZMod p) 1 (zmodDef_278 p j 0) (zmodDef_278 p j m)) ⊞₂
        IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_coeff_ne_zero_lem (1 : ZMod p) 1 (zmodDef_278 p j 1) (zmodDef_278 p j m')) := by
    rw [← (convex_measure_eq_zero_lem_1022 val_fld_2604).1]
    refine convex_measure_eq_lem_5488 (fun ω ω' h => ?_) (fun ω ω' h => ?_) <;>
      [have e := congrArg (Prod.map (IsZmodZmodLtPred10 p (j + 1)) (IsZmodZmodLtPred10 p (j + 1))) h;
        have e := congrArg (Prod.map (IsZmodZmodLtPred10 p (j + 1)).symm (IsZmodZmodLtPred10 p (j + 1)).symm) h] <;>
      exact Prod.ext (by simpa [mvpoly_poly_coeff_ne_zero_lem, zmodPrimeDef_10] using congrArg Prod.fst e)
        (by simpa [mvpoly_poly_coeff_ne_zero_lem, zmodPrimeDef_10] using congrArg Prod.snd e)
  have h_lt_hyp_1158 : FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 (IsMvpolyPolyIdealEqZeroPred12 W (fun ω => zmodPrimeDef_10 p j 0 1 ω + zmodPrimeDef_10 p j m m' ω)) :=
    coreArithmeticDef_430 ▸ CardStruct90.box _ (R.convex_measure_prop_lem_986 d0 h_finrank_le_hyp_74 (by omega)) _ (R.convex_measure_prop_lem_986 d1 h_step_hyp_11806 (by omega))
  have h_step_hyp_52440 : MatrixLinearExpansionNs Ξ (IsMvpolyPolyIdealEqZeroPred12 W (fun ω => coreArithmeticDef_2466 p j 0 1 ω + coreArithmeticDef_2466 p j m m' ω))
      (IsMvpolyPolyIdealEqZeroPred12 W (fun ω => zmodPrimeDef_10 p j 0 1 ω + zmodPrimeDef_10 p j m m' ω)) := by
    rw [coreArithmeticDef_1410, coreArithmeticDef_430]
    refine (convex_measure_le_lem_3902 R.matrix_linear_eq_lem_3368 (R.convex_measure_prop_lem_986 d0 h_finrank_le_hyp_74 (by omega)) (R.convex_measure_prop_lem_986 d1 h_step_hyp_11806 (by omega))
      (R.convex_measure_eq_lem_2286 hp d0 h_finrank_le_hyp_74 (by omega)) (R.convex_measure_eq_lem_2286 hp d1 h_step_hyp_11806 (by omega))).2 (le_of_eq ?_)
    rw [(convex_measure_eq_zero_lem_1022 matrixLinearDef_988).2, (convex_measure_eq_zero_lem_1022 val_fld_2604).2]
  have hI := prime_disjoint_ne_lem_2 (p := p) (j := j) zero_ne_one
  have convexMeasureDef_680 := hI.mvpoly_poly_eq_lem_28 (prime_disjoint_ne_lem_2 hmm) hIJ
  have h_step_hyp_15046 : ∀ {Γ : Type} {Z : towerBound → Γ}, Loc Z →
      IsConvexMeasureEqPred184 Z (mvpoly_poly_eq_lem_28 (coreArithmeticDef_2466 p j 0 1) (coreArithmeticDef_2466 p j m m')) →
      tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W Z) (convexMeasureDef_424 W (IsPrimeIffPred4 p j 0 1 ∪ IsPrimeIffPred4 p j m m')) = -norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W Z) ^ 2 := by
    intro Γ Z IsConvexMeasureExistsPred82 hf
    have hon : (WittSubspaceNs122.core_arithmetic_le_lem_6 (IsPrimeIffPred4 p j 0 1 ∪ IsPrimeIffPred4 p j m m')).ArtinGaloisNs2186 (IsMvpolyPolyIdealEqZeroPred12 W Z) :=
      convex_measure_eq_lem_4428 convexMeasureDef_680.is ((convex_measure_eq_lem_6708 IsConvexMeasureExistsPred82).mono hf)
    have := convex_measure_eq_zero_lem_62 hon
    rw [convexMeasureDef_680.is.top (W := W), disjoint_eq_lem_66] at this
    rw [convex_measure_eq_lem_5852 (W := W) IsConvexMeasureExistsPred82, ← convex_measure_eq_lem_470 (W := W) convexMeasureDef_680.deriv_norm_eventually_lem.1 hf]
    unfold CoreArithmeticNs3666.ConvexMeasureNs1122 at this
    linarith [CoreArithmeticNs3666.convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 W Z) (convexMeasureDef_424 W (IsPrimeIffPred4 p j 0 1 ∪ IsPrimeIffPred4 p j m m')),
      CoreArithmeticNs3666.convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 W Z) (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (coreArithmeticDef_2466 p j 0 1) (coreArithmeticDef_2466 p j m m')))]
  have inj_eq_lem_382 : Loc fun ω => coreArithmeticDef_2466 p j 0 1 ω + coreArithmeticDef_2466 p j m m' ω := convexMeasureDef_680.deriv_norm_eventually_lem.1.convex_measure_eq_lem_7476 (core_arithmetic_prop_lem_222 (· + ·))
  have mvpolyPolyDerivDef_68 : IsConvexMeasureEqPred184 (fun ω => zmodPrimeDef_10 p j 0 1 ω + zmodPrimeDef_10 p j m m' ω) (mvpoly_poly_eq_lem_28 (coreArithmeticDef_2466 p j 0 1) (coreArithmeticDef_2466 p j m m')) :=
    core_arithmetic_prop_lem_222 fun x y =>
      Prod.map (IsZmodZmodLtPred10 p (j + 1)) (IsZmodZmodLtPred10 p (j + 1)) x + Prod.map (IsZmodZmodLtPred10 p (j + 1)) (IsZmodZmodLtPred10 p (j + 1)) y
  have matrix_linear_mem_lem_2576 : MatrixLinearExpansionNs Ξ (convexMeasureDef_128 W j m m') (convexMeasureDef_454 W j m m') := by
    refine (convex_measure_le_lem_3902 R.matrix_linear_eq_lem_3368 h_lt_hyp_1158 matrix_exists_lem_38 h_step_hyp_52440 (convex_measure_eq_zero_lem_328 _ _)).2 (le_of_eq ?_)
    rw [h_step_hyp_15046 (convexMeasureDef_680.deriv_norm_eventually_lem.1.convex_measure_eq_lem_7476 mvpolyPolyDerivDef_68) mvpolyPolyDerivDef_68, h_step_hyp_15046 inj_eq_lem_382 (core_arithmetic_prop_lem_222 (· + ·)), h_step_hyp_52440.schemes_curves_eq_lem_2.2.1]
  have h_step_hyp_40072 : FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 (convexMeasureDef_454 W j m m') := CardStruct90.box _ h_lt_hyp_1158 _ matrix_exists_lem_38
  have val_fld_3656 : MatrixLinearExpansionNs Ξ u b := by
    unfold MatrixLinearExpansionNs; rwa [R.two 0 d0 1 d1 zero_ne_one u b (hu.convex_measure_prop_lem_1182 hI.matrix_linear_eq_of_finrank_lem) (hb.convex_measure_prop_lem_1182 hI.matrix_linear_eq_of_finrank_lem)]
  have h_step_hyp_6754 : IsMvpolyPolyIdealEqZeroPred12 W (zmodPrimeDef_10 p j 0 1) = IsMvpolyPolyIdealEqZeroPred12 W (coreArithmeticDef_2466 p j 0 1) := convex_measure_eq_lem_5488 (convex_measure_eq_lem_7436 0 1) (convex_measure_eq_lem_6796 0 1)
  have h_step_hyp_34148 : FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 (IsMvpolyPolyIdealEqZeroPred12 W (coreArithmeticDef_2466 p j 0 1)) := by
    obtain ⟨D⟩ := convex_measure_eq_lem_3700 (W := W)
    rw [← h_step_hyp_6754, convex_measure_eq_lem_4846 D]
    exact CardStruct90.box _ (R.convex_measure_prop_lem_670 D (fun _ => ConvexMeasureNs1140.const 1) d0) _
        (R.convex_measure_prop_lem_670 D (fun _ => ConvexMeasureNs1140.const 1) d1)
  have h_step_hyp_51198 := convex_measure_le_lem_2950 R.matrix_linear_eq_lem_3368 coreArithmeticDef_352 h_step_hyp_34148 (x := u)
  rw [show convexMeasureDef_746 Ξ u b = 0 from val_fld_3656, zero_mul, add_zero] at h_step_hyp_51198
  obtain ⟨B, hB, h_le_hyp_1628⟩ := (convex_measure_eq_of_disjoint_lem (W := W) hI (prime_disjoint_ne_lem_2 hmm) hIJ).1
  obtain ⟨B', hB', h_step_hyp_38100⟩ := (convex_measure_eq_of_disjoint_lem (W := W) (convex_measure_eq_lem_1590 zero_ne_one) (convex_measure_eq_lem_1590 hmm) hIJ).1
  have h_step_hyp_39484 : ConvexMeasureConeNs2 (zmodPrimeDef_10 p j 0 1) b := hb.mono (convex_measure_eq_lem_6796 0 1)
  have pu := convex_measure_eq_zero_lem_62 (convex_measure_eq_lem_4428 hB hu)
  have pb := convex_measure_eq_zero_lem_62 (convex_measure_eq_lem_4428 hB' h_step_hyp_39484)
  unfold CoreArithmeticNs3666.ConvexMeasureNs1122 at pu pb
  rw [hB.top, h_le_hyp_1628] at pu
  rw [hB'.top, h_step_hyp_38100, h_step_hyp_6754] at pb
  refine ⟨(convex_measure_le_lem_3902 R.matrix_linear_eq_lem_3368 coreArithmeticDef_352 (CardStruct90.smul θ _ h_step_hyp_40072) val_fld_3656 (core_arithmetic_prop_of_prime_lem_38 matrix_linear_mem_lem_2576 θ)).2 ?_,
    CardStruct90.box _ coreArithmeticDef_352 _ (CardStruct90.smul θ _ h_step_hyp_40072)⟩
  rw [CoreArithmeticNs3666.convex_measure_eq_lem_5064, CoreArithmeticNs3666.convex_measure_eq_lem_5064]
  exact mul_le_mul_of_nonneg_left (by unfold convexMeasureDef_128 convexMeasureDef_454; linarith) θ.coe_nonneg

omit [W.IsDense] in
theorem convex_measure_prop_lem_536 {u : W.M.F} (hu : ConvexMeasureConeNs2 (coreArithmeticDef_2466 p j 0 1) u) (θ : ℝ≥0) (i : ℕ) :
    ConvexMeasureConeNs26 (IsPrimeIffPred4 p j 0 1 ∪ IsPrimeIffPred4 p j (2 * i + 2) (2 * i + 3)) (convexMeasureDef_874 j θ u i) := by
  have C := (closed_disjoint_abs_exists_lem (X := W.M.F) (IsPrimeIffPred4 p j 0 1 ∪ IsPrimeIffPred4 p j (2 * i + 2) (2 * i + 3))).1
  exact C.box _ ((hu.convex_measure_prop_lem_1182 (prime_disjoint_ne_lem_2 (by omega)).matrix_linear_eq_of_finrank_lem).mono Finset.subset_union_left) _
    (C.smul θ _ (convex_measure_prop_of_disjoint_lem_10 (prime_disjoint_ne_lem_2 (by omega)) (prime_disjoint_ne_lem_2 (by omega))
      (disjoint_eq_lem_14 (by omega))))

theorem IsAbsPropPred (D : ConvexMeasureNs90 W) (hp : 3 ≤ p) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, ConvexMeasureNs1140 p (γ i))
    (hγ' : ∀ i, ConvexMeasureNs1140 p (γ' i)) (θ : ℝ≥0) {u ξ : W.M.F} (hu : ConvexMeasureConeNs2 (coreArithmeticDef_2466 p j 0 1) u)
    (sum_ne_zero_of_abs_lem : MatrixLinearExpansionNs (convexMeasureDef_122 W j) u (convexMeasureDef_818 D (j + 1) γ (zmodDef_278 p j 0) ⊞₂ convexMeasureDef_818 D (j + 1) γ' (zmodDef_278 p j 1)))
    (hξ : ξ = convexMeasureDef_818 D (j + 1) (γ - fun _ _ => θ) (zmodDef_278 p j 0) ⊞₂
      convexMeasureDef_818 D (j + 1) (γ' - fun _ _ => θ) (zmodDef_278 p j 1)) :
    ∃ C : ℝ, ∀ m N : ℕ, ∃ r, 0 ≤ r ∧
      norm_integral_eq_of_measurable_lem (IsPolynomialRingsExistsPred102 (fun i => convexMeasureDef_874 j θ u (m + i)) N) ^ 2 + r ^ 2 ≤ norm_integral_eq_of_measurable_lem ξ ^ 2 + C / (N + 1) ∧
      ∀ x, ConvexMeasureConeNs26 (IsPrimeIffPred4 p j 0 1) x →
        convexMeasureDef_746 (convexMeasureDef_122 W j) x ξ ≤ dist x (IsPolynomialRingsExistsPred102 (fun i => convexMeasureDef_874 j θ u (m + i)) N) + r + √(C / (N + 1)) := by
  have mvpolyPolyDef_420 := convex_measure_eq_lem_1590 (p := p) (j := j) zero_ne_one
  have hU := (prime_disjoint_ne_lem_2 (p := p) (j := j) zero_ne_one).deriv_norm_eventually_lem
  have hs : ∀ {g : ℕ → ℝ → ℝ≥0}, (∀ i, ConvexMeasureNs1140 p (g i)) →
      (∀ i, ConvexMeasureNs1140 p ((g - fun _ _ => θ : ℕ → ℝ → ℝ≥0) i)) ∧
        ∀ i, ConvexMeasureNs1140 p ((g ⊓ fun _ _ => θ : ℕ → ℝ → ℝ≥0) i) :=
    fun h => ⟨fun i => (h i).core_arithmetic_prop_lem_12 measurable_const, fun i => (h i).min measurable_const⟩
  obtain ⟨hα, hβ⟩ := hs hγ
  obtain ⟨hα', hβ'⟩ := hs hγ'
  have h1 : ∀ i, ConvexMeasureNs1140 p ((fun _ => 1 : ℕ → ℝ → ℝ≥0) i) := fun _ => ConvexMeasureNs1140.const 1
  have WittSubspaceNs386 := (convex_measure_prop_lem_786 (n := j + 1) D hγ θ).convexMeasureDef_624 (convex_measure_prop_lem_786 (n := j + 1) D hγ' θ)
  have h_exp_hyp_50 := convex_measure_eq_lem_1434 (j := j) D (γ ⊓ fun _ _ => θ) (γ' ⊓ fun _ _ => θ) 0 1
  set CombinatoricsGraphNs978 := convexMeasureDef_624 (IsZmodEqPred32 (n := j + 1) D (γ ⊓ fun _ _ => θ)) (IsZmodEqPred32 D (γ' ⊓ fun _ _ => θ)) with h_step_hyp_480
  have hb : convexMeasureDef_818 D (j + 1) γ (zmodDef_278 p j 0) ⊞₂ convexMeasureDef_818 D (j + 1) γ' (zmodDef_278 p j 1) =
      ξ ⊞₂ CombinatoricsGraphNs978 (zmodPrimeDef_10 p j 0 1) := by
    rw [hξ, h_exp_hyp_50, ← (convex_measure_eq_lem_4204 D hα hα' hβ hβ' hU).1]
    congr 2 <;> funext i μ <;> simp only [Pi.add_apply, Pi.sub_apply, Pi.inf_apply] <;>
      [rcases le_total (γ i μ) θ with h | h; rcases le_total (γ' i μ) θ with h | h] <;>
          simp [h, tsub_add_cancel_of_le, tsub_eq_zero_of_le]
  have h_step_hyp_46370 : ConvexMeasureConeNs2 (zmodPrimeDef_10 p j 0 1) ξ := by
    rw [hξ, ← convex_measure_eq_lem_1434]
    exact convex_measure_prop_lem_528 (convex_measure_eq_lem_3398 D hα).eqv (convex_measure_eq_lem_3398 D hα').eqv mvpolyPolyDef_420.deriv_norm_eventually_lem
  have hip : θ * tensorLiouvilleDef_126 ξ (IsMvpolyPolyIdealEqZeroPred12 W (zmodPrimeDef_10 p j 0 1)) ≤ tensorLiouvilleDef_126 ξ (CombinatoricsGraphNs978 (zmodPrimeDef_10 p j 0 1)) := by
    rw [convex_measure_eq_lem_4846 D, h_exp_hyp_50, hξ, (convex_measure_eq_lem_4204 D hα hα' h1 h1 hU).2, (convex_measure_eq_lem_4204 D hα hα' hβ hβ' hU).2,
      (sum_integral_mem_of_zmod_lem_6 hα h1 0 (convex_measure_eq_lem_2302 0).deriv_norm_eventually_lem).2.2, (sum_integral_mem_of_zmod_lem_6 hα' h1 0 (convex_measure_eq_lem_2302 1).deriv_norm_eventually_lem).2.2,
      (sum_integral_mem_of_zmod_lem_6 hα hβ 0 (convex_measure_eq_lem_2302 0).deriv_norm_eventually_lem).2.2, (sum_integral_mem_of_zmod_lem_6 hα' hβ' 0 (convex_measure_eq_lem_2302 1).deriv_norm_eventually_lem).2.2]
    apply le_of_eq
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;>
        rw [← MeasureTheory.integral_const_mul] <;>
      congr 1 <;> funext μ <;> simp only [Pi.sub_apply, Pi.inf_apply]
    all_goals
      rcases le_total (γ i μ) θ with h | h <;> rcases le_total (γ' i μ) θ with h' | h' <;>
        simp [tsub_eq_zero_of_le, h, h', mul_comm]
  refine ⟨norm_integral_eq_of_measurable_lem (convexMeasureDef_624 (IsZmodEqPred32 (n := j + 1) D ((fun _ _ => θ) - γ)) (IsZmodEqPred32 D ((fun _ _ => θ) - γ'))
      (zmodPrimeDef_10 p j 0 1)) ^ 2, fun m N => ?_⟩
  obtain ⟨Ξ, h_step_hyp_16826, R⟩ := convex_measure_exists_lem_546 W j (2 * (m + N) + 4)
  have B := WittSubspaceNs386.IsPolynomialRingsExistsPred102 mvpolyPolyDef_420 (J := fun i => IsPrimeIffPred4 p j (2 * (m + i) + 2) (2 * (m + i) + 3))
    (w := fun i => zmodPrimeDef_10 p j (2 * (m + i) + 2) (2 * (m + i) + 3)) (fun i => convex_measure_eq_lem_1590 (by omega))
    (fun i => disjoint_eq_lem_14 (by omega)) (fun i i' h => disjoint_eq_lem_14 (by omega)) h_step_hyp_46370 hip N
  have coreArithmeticDef_352 : FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 (ξ ⊞₂ CombinatoricsGraphNs978 (zmodPrimeDef_10 p j 0 1)) :=
    hb ▸ (abs_prop_lem_42 R.matrix_linear_eq_lem_3368).box _ (R.convex_measure_prop_lem_670 D hγ (by omega)) _ (R.convex_measure_prop_lem_670 D hγ' (by omega))
  have hbf : ConvexMeasureConeNs2 (coreArithmeticDef_2466 p j 0 1) (ξ ⊞₂ CombinatoricsGraphNs978 (zmodPrimeDef_10 p j 0 1)) := by
    rw [← hb, ← convex_measure_eq_lem_1434]
    exact (convex_measure_prop_lem_528 (convex_measure_eq_lem_3398 D hγ).eqv (convex_measure_eq_lem_3398 D hγ').eqv mvpolyPolyDef_420.deriv_norm_eventually_lem).mono (convex_measure_eq_lem_7436 0 1)
  have tensor_liouville_eventually_of_tendsto_lem_6 : MatrixLinearExpansionNs (convexMeasureDef_122 W j) u (ξ ⊞₂ CombinatoricsGraphNs978 (zmodPrimeDef_10 p j 0 1)) := hb ▸ sum_ne_zero_of_abs_lem
  let y : ℕ → W.M.F := fun i => if i ≤ N then (ξ ⊞₂ CombinatoricsGraphNs978 (zmodPrimeDef_10 p j 0 1)) ⊞₂ θ • IsDisjointExistsPred8 W (IsPrimeIffPred4 p j 0 1 ∪
    IsPrimeIffPred4 p j (2 * (m + i) + 2) (2 * (m + i) + 3)) (zmodPrimeDef_10 p j 0 1)
      (zmodPrimeDef_10 p j (2 * (m + i) + 2) (2 * (m + i) + 3)) else 0
  let x : ℕ → W.M.F := fun i => if i ≤ N then convexMeasureDef_874 j θ u (m + i) else 0
  have hxy : ∀ i, MatrixLinearExpansionNs Ξ (x i) (y i) ∧ FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 (y i) := fun i => by
    by_cases hi : i ≤ N
    · simp only [x, y, if_pos hi]
      exact R.convex_measure_prop_lem_700 hp ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩ hu hbf coreArithmeticDef_352 tensor_liouville_eventually_of_tendsto_lem_6 θ
    · simp only [x, y, if_neg hi]
      exact ⟨convex_measure_eq_zero_lem_328 _ _, (abs_prop_lem_42 R.matrix_linear_eq_lem_3368).zero⟩
  have ConvexMeasureNs918 := convex_measure_le_lem_3434 R.matrix_linear_eq_lem_3368 (fun i => (hxy i).2) (fun i => (hxy i).1) N
  have ex : IsPolynomialRingsExistsPred102 x N = IsPolynomialRingsExistsPred102 (fun i => convexMeasureDef_874 j θ u (m + i)) N := deriv_eq_lem_580 fun i hi => if_pos hi
  have mvpolyPolyMvpolyDef_202 := deriv_eq_lem_580 (u := y) (N := N) fun i hi => if_pos hi
  rw [ex] at ConvexMeasureNs918
  rw [← mvpolyPolyMvpolyDef_202] at B
  refine ⟨convexMeasureDef_746 Ξ (IsPolynomialRingsExistsPred102 (fun i => convexMeasureDef_874 j θ u (m + i)) N) (IsPolynomialRingsExistsPred102 y N), convex_measure_le_lem_3508 _ _ _,
    by nlinarith [B.1, ConvexMeasureNs918], ?_⟩
  intro z hz
  have h_step_hyp_18602 : ConvexMeasureConeNs26 (IsPrimeIffPred4 p j 0 1) ξ := h_step_hyp_46370.convex_measure_prop_lem_1182 mvpolyPolyDef_420.matrix_linear_eq_of_finrank_lem
  have e2 : convexMeasureDef_746 (convexMeasureDef_122 W j) z ξ = convexMeasureDef_746 Ξ z ξ :=
    (R.two 0 (by omega) 1 (by omega) zero_ne_one z ξ hz h_step_hyp_18602).symm
  have matrix_linear_eq_lem_12402 := Real.abs_le_sqrt B.2
  rw [abs_of_nonneg dist_nonneg] at matrix_linear_eq_lem_12402
  linarith [convex_measure_le_lem_1928 Ξ z (IsPolynomialRingsExistsPred102 (fun i => convexMeasureDef_874 j θ u (m + i)) N) ξ,
    convex_measure_le_lem_1928 Ξ (IsPolynomialRingsExistsPred102 (fun i => convexMeasureDef_874 j θ u (m + i)) N) (IsPolynomialRingsExistsPred102 y N) ξ,
    convex_measure_le_lem_3152 Ξ z (IsPolynomialRingsExistsPred102 (fun i => convexMeasureDef_874 j θ u (m + i)) N), convex_measure_le_lem_3152 Ξ (IsPolynomialRingsExistsPred102 y N) ξ]

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
