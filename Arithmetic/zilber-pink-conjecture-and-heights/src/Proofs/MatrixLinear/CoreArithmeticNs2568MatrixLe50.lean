import Mathlib
import Proofs.MatrixLinear.CoreArithmeticNs2568ModuleUnit
import Proofs.MatrixLinear.CoreArithmeticNs2568AbsLe1148
import Proofs.MatrixLinear.CoreArithmeticNs2568StrMatrixLinearIff
import Proofs.LinearRecurrence.CoreArithmeticNs2568AbsLe2350
import Proofs.MatrixLinear.CoreArithmeticNs2568MatrixLinearLe
import Proofs.MatrixLinear.CoreArithmeticNs2568SumMem1514

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568
open Matrix

section h_step_hyp_17638
variable {K : Type} [Field K] {v : Val K} {ι κ : Type}

theorem matrix_le_lem_50 {x : ι → K} {r s : ℝ} (h : ConvexMeasureSitesNs v r x) (hs : r ≤ s) : ConvexMeasureSitesNs v s x := fun i => (h i).trans hs
theorem matrix_linear_eq_of_matrix_lem_192 {A : Matrix ι κ K} {r s : ℝ} (h : MatrixLinearNs2280 v r A) (hs : r ≤ s) : MatrixLinearNs2280 v s A :=
  fun i j => (h i j).trans hs
theorem matrix_linear_eq_lem_11274 {x : ι → K} {r : ℝ} (h : ConvexMeasureSitesNs v r x) : ConvexMeasureSitesNs v r (-x) := fun i => by
  rw [Pi.neg_apply, AbsoluteValue.map_neg]; exact h i
theorem matrix_eq_lem_884 {x y : ι → K} {r : ℝ} (hx : ConvexMeasureSitesNs v r x) (hy : ConvexMeasureSitesNs v r y) : ConvexMeasureSitesNs v r (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add (matrix_linear_eq_lem_11274 hy)
theorem matrix_linear_le_of_matrix_lem_12 {A B : Matrix ι κ K} {r : ℝ} (ha : MatrixLinearNs2280 v r A) (hb : MatrixLinearNs2280 v r B) : MatrixLinearNs2280 v r (A - B) :=
  fun i => matrix_eq_lem_884 (ha i) (hb i)
theorem matrix_linear_prop_lem_1352 {c : K} {x : ι → K} {ρ r : ℝ} (hc : v.ν c ≤ ρ) (h : ConvexMeasureSitesNs v r x) (h0 : 0 ≤ r) :
    ConvexMeasureSitesNs v (ρ * r) (c • x) := fun i => by
  rw [Pi.smul_apply, smul_eq_mul, map_mul]
  exact mul_le_mul hc (h i) (v.ν.nonneg _) ((v.ν.nonneg _).trans hc)
theorem matrix_linear_prop_of_matrix_lem_250 {c : K} {A : Matrix ι κ K} {ρ r : ℝ} (hc : v.ν c ≤ ρ) (h : MatrixLinearNs2280 v r A) (h0 : 0 ≤ r) :
    MatrixLinearNs2280 v (ρ * r) (c • A) := fun i => matrix_linear_prop_lem_1352 hc (h i) h0
theorem sum_mem_lem_688 {α : Type} (s : Finset α) {f : α → ι → K} {r : ℝ} (h0 : 0 ≤ r)
    (h : ∀ a ∈ s, ConvexMeasureSitesNs v r (f a)) : ConvexMeasureSitesNs v r (∑ a ∈ s, f a) := fun i => by
  rw [Finset.sum_apply]; exact sum_le_lem_10 s h0 fun a ha => h a ha i
theorem sum_mem_of_matrix_lem_26 {α : Type} (s : Finset α) {f : α → Matrix ι κ K} {r : ℝ} (h0 : 0 ≤ r)
    (h : ∀ a ∈ s, MatrixLinearNs2280 v r (f a)) : MatrixLinearNs2280 v r (∑ a ∈ s, f a) := fun i j => by
  rw [Matrix.sum_apply]; exact sum_le_lem_10 s h0 fun a ha => h a ha i j
theorem matrix_linear_le_lem_1780 {r : ℝ} (h0 : 0 ≤ r) : ConvexMeasureSitesNs v r (0 : ι → K) := fun i => by simpa using h0
end h_step_hyp_17638

section h_step_hyp_10662
variable {n : ℕ} {K : Type} [Field K] {v : Val K}
theorem matrix_linear_eq_lem_5592 {A : CoreArithmeticNs1920 n K} {R : ℝ} (h : MatrixLinearNs2280 v R (A - 1)) (hR : 1 ≤ R) : MatrixLinearNs2280 v R A := by
  have := (matrix_linear_eq_of_matrix_lem_192 (mvpoly_poly_matrix_le_lem_16 (v := v) (n := n)) hR).add h
  rwa [add_sub_cancel] at this
theorem sum_mem_lem_1428 {α : Type} (s : Finset α) (M : α → CoreArithmeticNs1920 n K) (y : IsPolynomialRingsEqPred490 n K) :
    (∑ a ∈ s, M a) *ᵥ y = ∑ a ∈ s, M a *ᵥ y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_mulVec, ih]
theorem matrix_linear_eq_lem_12634 {T : GL (Fin n) K} {μ : K} (hμ : μ ≠ 0) {y : IsPolynomialRingsEqPred490 n K} (h : T.1 *ᵥ y = μ • y) :
    (T⁻¹).1 *ᵥ y = μ⁻¹ • y := by
  have e := congrArg ((T⁻¹).1 *ᵥ ·) h
  simp only [mulVec_mulVec, Units.inv_mul, one_mulVec, mulVec_smul] at e
  calc (T⁻¹).1 *ᵥ y = μ⁻¹ • (μ • (T⁻¹).1 *ᵥ y) := by rw [smul_smul, inv_mul_cancel₀ hμ, one_smul]
    _ = μ⁻¹ • y := by rw [← e]
end h_step_hyp_10662

section h_step_hyp_26606
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [Field K] [CharZero K] {x : IsPolynomialRingsEqPred490 n K} {π : ℤ → CoreArithmeticNs1920 n K}

theorem sum_mem_lem_1406 (IsConvexMeasureExistsPred82 : MatrixLinearNs2588 L 2 x) (hπ : ∀ j i (y : IsPolynomialRingsEqPred490 n K), y ∈ wt L x i → π j *ᵥ y = if i = j then y else 0) :
    ∑ j ∈ Finset.Icc (-2 : ℤ) 2, π j = 1 := matrix_linear_eq_lem_7420 IsConvexMeasureExistsPred82 fun i hi y hy => by
  have hi' : i ∈ Finset.Icc (-2 : ℤ) 2 := by
    obtain ⟨h1, h2⟩ := hi; push_cast at h1 h2; exact Finset.mem_Icc.2 ⟨h1, h2⟩
  rw [sum_mem_lem_1428, one_mulVec]
  simp only [hπ _ i y hy]
  rw [Finset.sum_ite_eq, if_pos hi']

theorem sum_mem_lem_320 (IsConvexMeasureExistsPred82 : MatrixLinearNs2588 L 2 x) (hπ : ∀ j i (y : IsPolynomialRingsEqPred490 n K), y ∈ wt L x i → π j *ᵥ y = if i = j then y else 0)
    {T : CoreArithmeticNs1920 n K} {f : ℤ → K} (hT : ∀ i, ∀ y ∈ wt L x i, T *ᵥ y = f i • y) :
    T = ∑ j ∈ Finset.Icc (-2 : ℤ) 2, f j • π j := matrix_linear_eq_lem_7420 IsConvexMeasureExistsPred82 fun i hi y hy => by
  have hi' : i ∈ Finset.Icc (-2 : ℤ) 2 := by
    obtain ⟨h1, h2⟩ := hi; push_cast at h1 h2; exact Finset.mem_Icc.2 ⟨h1, h2⟩
  rw [hT i y hy, sum_mem_lem_1428]
  simp only [Matrix.smul_mulVec, hπ _ i y hy, smul_ite, smul_zero]
  rw [Finset.sum_ite_eq, if_pos hi']

theorem matrix_linear_mem_lem_1850 (IsConvexMeasureExistsPred82 : MatrixLinearNs2588 L 2 x) (hπ : ∀ j i (y : IsPolynomialRingsEqPred490 n K), y ∈ wt L x i → π j *ᵥ y = if i = j then y else 0)
    (j : ℤ) (z : IsPolynomialRingsEqPred490 n K) : π j *ᵥ z ∈ wt L x j := by
  have hk : ⊤ ≤ (wt L x j).comap (π j).mulVecLin := by
    unfold MatrixLinearNs2588 at IsConvexMeasureExistsPred82
    rw [← IsConvexMeasureExistsPred82]
    refine iSup₂_le fun i _ y hy => ?_
    rw [Submodule.mem_comap, Matrix.mulVecLin_apply, hπ j i y hy]
    split_ifs with h
    · exact h ▸ hy
    · exact Submodule.zero_mem _
  exact hk Submodule.mem_top

theorem matrix_linear_eq_zero_lem_302 (hπ : ∀ j i (y : IsPolynomialRingsEqPred490 n K), y ∈ wt L x i → π j *ᵥ y = if i = j then y else 0)
    {i j : ℤ} (hij : i < j) {z : IsPolynomialRingsEqPred490 n K} (hz : z ∈ lo L x i) : π j *ᵥ z = 0 := by
  have hk : lo L x i ≤ LinearMap.ker (π j).mulVecLin := by
    refine iSup₂_le fun i' hi' y hy => ?_
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hπ j i' y hy, if_neg (by omega)]
  exact hk hz

theorem prime_norm_le_lem {i j : ℤ} (h : j ≤ i) : wt L x j ≤ lo L x i := le_iSup₂_of_le j h le_rfl
end h_step_hyp_26606

section h_step_hyp_56940
variable {l : ℕ} [Fact l.Prime]

theorem norm_le_lem_418 (q : ℚ_[l]) : (polynomialRingsDef_1212 l).ν q = ‖q‖ := rfl

theorem prime_le_lem_74 : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le

theorem matrix_linear_le_lem_560 (k : ℤ) : (polynomialRingsDef_1212 l).ν ((l : ℚ_[l]) ^ k) = (l : ℝ) ^ (-k) := by
  rw [norm_le_lem_418, norm_zpow, Padic.norm_p, _root_.inv_zpow']

theorem prime_le_lem_90 {k m : ℤ} (h : -k ≤ m) : (polynomialRingsDef_1212 l).ν ((l : ℚ_[l]) ^ k) ≤ (l : ℝ) ^ m := by
  rw [matrix_linear_le_lem_560]; exact _root_.zpow_le_zpow_right₀ prime_le_lem_74 h
end h_step_hyp_56940

section h_step_hyp_1322
variable {n l : ℕ} [Fact l.Prime] {L : MatrixMatrixSumStruct n} {x : IsPolynomialRingsEqPred490 n ℚ_[l]} {π : ℤ → CoreArithmeticNs1920 n ℚ_[l]}

theorem sum_mem_lem_1822 (IsConvexMeasureExistsPred82 : MatrixLinearNs2588 L 2 x) (hπ : ∀ j i (y : IsPolynomialRingsEqPred490 n ℚ_[l]), y ∈ wt L x i → π j *ᵥ y = if i = j then y else 0)
    {a : ℕ} {t : PolynomialRingsNs2040 n l} (ht : ∀ i, ∀ y ∈ wt L x i, t.1 *ᵥ y = (l : ℚ_[l]) ^ ((a : ℤ) * i) • y) :
    t.1 = ∑ j ∈ Finset.Icc (-2 : ℤ) 2, (l : ℚ_[l]) ^ ((a : ℤ) * j) • π j ∧
    (t⁻¹).1 = ∑ j ∈ Finset.Icc (-2 : ℤ) 2, (l : ℚ_[l]) ^ (-((a : ℤ) * j)) • π j := by
  have hl : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  refine ⟨sum_mem_lem_320 IsConvexMeasureExistsPred82 hπ ht, sum_mem_lem_320 IsConvexMeasureExistsPred82 hπ fun i y hy => ?_⟩
  rw [matrix_linear_eq_lem_12634 (_root_.zpow_ne_zero _ hl) (ht i y hy), ← _root_.zpow_neg]

theorem matrix_linear_prop_lem_1950 (IsConvexMeasureExistsPred82 : MatrixLinearNs2588 L 2 x) (hπ : ∀ j i (y : IsPolynomialRingsEqPred490 n ℚ_[l]), y ∈ wt L x i → π j *ᵥ y = if i = j then y else 0)
    {B : ℝ} (hB : 0 ≤ B) (h_dvd_hyp_116 : ∀ j, MatrixLinearNs2280 (polynomialRingsDef_1212 l) B (π j))
    {a : ℕ} {t : PolynomialRingsNs2040 n l} (ht : ∀ i, ∀ y ∈ wt L x i, t.1 *ᵥ y = (l : ℚ_[l]) ^ ((a : ℤ) * i) • y) :
    MatrixLinearNs2280 (polynomialRingsDef_1212 l) ((l : ℝ) ^ (2 * (a : ℤ)) * B) t.1 ∧ MatrixLinearNs2280 (polynomialRingsDef_1212 l) ((l : ℝ) ^ (2 * (a : ℤ)) * B) (t⁻¹).1 := by
  obtain ⟨e1, e2⟩ := sum_mem_lem_1822 IsConvexMeasureExistsPred82 hπ ht
  have h0 : 0 ≤ (l : ℝ) ^ (2 * (a : ℤ)) * B := mul_nonneg (_root_.zpow_nonneg (by positivity) _) hB
  refine ⟨?_, ?_⟩
  · rw [e1]
    refine sum_mem_of_matrix_lem_26 _ h0 fun j hj => matrix_linear_prop_of_matrix_lem_250 (prime_le_lem_90 ?_) (h_dvd_hyp_116 j) hB
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
    nlinarith
  · rw [e2]
    refine sum_mem_of_matrix_lem_26 _ h0 fun j hj => matrix_linear_prop_of_matrix_lem_250 (prime_le_lem_90 ?_) (h_dvd_hyp_116 j) hB
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
    nlinarith

theorem matrix_linear_prop_lem_1280 (IsConvexMeasureExistsPred82 : MatrixLinearNs2588 L 2 x) (hπ : ∀ j i (y : IsPolynomialRingsEqPred490 n ℚ_[l]), y ∈ wt L x i → π j *ᵥ y = if i = j then y else 0)
    {B : ℝ} (hB : 0 ≤ B) (h_dvd_hyp_116 : ∀ j, MatrixLinearNs2280 (polynomialRingsDef_1212 l) B (π j))
    {a : ℕ} {t k : PolynomialRingsNs2040 n l} (ht : ∀ i, ∀ y ∈ wt L x i, t.1 *ᵥ y = (l : ℚ_[l]) ^ ((a : ℤ) * i) • y)
    (hk : MatrixLinearNs2280 (polynomialRingsDef_1212 l) 1 k.1) (hk' : MatrixLinearNs2280 (polynomialRingsDef_1212 l) 1 (k⁻¹).1) :
    AbelianHeightsNs314 (polynomialRingsDef_1212 l) (((l : ℝ) ^ (2 * (a : ℤ)) * B) * 1 * ((l : ℝ) ^ (2 * (a : ℤ)) * B)) (t⁻¹ * k * t) := by
  obtain ⟨mvpolyPolyDef_504, bt'⟩ := matrix_linear_prop_lem_1950 IsConvexMeasureExistsPred82 hπ hB h_dvd_hyp_116 ht
  have h0 : 0 ≤ (l : ℝ) ^ (2 * (a : ℤ)) * B := mul_nonneg (_root_.zpow_nonneg (by positivity) _) hB
  refine ⟨?_, ?_⟩
  · rw [Units.val_mul, Units.val_mul]
    exact (bt'.mul hk h0 zero_le_one).mul mvpolyPolyDef_504 (by positivity) h0
  · have e : (t⁻¹ * k * t)⁻¹ = t⁻¹ * k⁻¹ * t := by group
    rw [e, Units.val_mul, Units.val_mul]
    exact (bt'.mul hk' h0 zero_le_one).mul mvpolyPolyDef_504 (by positivity) h0
end h_step_hyp_1322

section h_step_hyp_37760
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [Field K] [CharZero K]

theorem matrix_linear_mem_lem_488 {g : CoreArithmeticNs1920 n K} (hg : PureShimura.L.MatrixLinearNs2814 L g) {x y : IsPolynomialRingsEqPred490 n K} {i : ℤ} (hy : y ∈ wt L x i) :
    g *ᵥ y ∈ wt L (g *ᵥ x) i := by
  rw [matrix_linear_iff_lem_282] at hy ⊢
  have e := congrArg (· *ᵥ y) (hg x)
  simp only [← mulVec_mulVec, hy, mulVec_smul] at e
  exact e.symm

theorem matrix_linear_mem_lem_1878 {g : CoreArithmeticNs1920 n K} (hg : PureShimura.L.MatrixLinearNs2814 L g) {x y : IsPolynomialRingsEqPred490 n K} {i : ℤ} (hy : y ∈ lo L x i) :
    g *ᵥ y ∈ lo L (g *ᵥ x) i := by
  have hk : lo L x i ≤ (lo L (g *ᵥ x) i).comap g.mulVecLin :=
    iSup₂_le fun j hj z hz => by
      rw [Submodule.mem_comap, Matrix.mulVecLin_apply]
      exact prime_norm_le_lem (L := L) hj (matrix_linear_mem_lem_488 hg hz)
  exact hk hy

theorem matrix_linear_prop_lem_1656 {g : GL (Fin n) K} (hg : PureShimura.L.MatrixLinearNs2814 L g.1) {x : IsPolynomialRingsEqPred490 n K} {c : ℕ} (IsConvexMeasureExistsPred82 : MatrixLinearNs2588 L c x) :
    MatrixLinearNs2588 L c (g.1 *ᵥ x) := by
  unfold MatrixLinearNs2588 at IsConvexMeasureExistsPred82 ⊢
  have hk : (⨆ i ∈ Set.Icc (-c : ℤ) c, wt L x i) ≤
      (⨆ i ∈ Set.Icc (-c : ℤ) c, wt L (g.1 *ᵥ x) i).comap g.1.mulVecLin :=
    iSup₂_le fun j hj z hz => by
      rw [Submodule.mem_comap, Matrix.mulVecLin_apply]
      exact le_iSup₂_of_le (f := fun i (_ : i ∈ Set.Icc (-c : ℤ) c) => wt L (g.1 *ᵥ x) i) j hj le_rfl
        (matrix_linear_mem_lem_488 hg hz)
  rw [IsConvexMeasureExistsPred82] at hk
  refine eq_top_iff.2 fun z _ => ?_
  have := hk (Submodule.mem_top (x := (g⁻¹).1 *ᵥ z))
  rwa [Submodule.mem_comap, Matrix.mulVecLin_apply, mulVec_mulVec, Units.mul_inv, one_mulVec] at this

theorem finrank_le_of_submodule_lem_4 {g : GL (Fin n) K} {P Q : Submodule K (IsPolynomialRingsEqPred490 n K)} (h : ∀ y ∈ P, g.1 *ᵥ y ∈ Q) :
    Module.finrank K P ≤ Module.finrank K Q := by
  have inj : Function.Injective g.1.mulVecLin := fun y z e => by
    have := congrArg ((g⁻¹).1 *ᵥ ·) e
    simpa [Matrix.mulVecLin_apply, mulVec_mulVec] using this
  rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ inj P)]
  exact Submodule.finrank_mono fun z hz => by
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hz
    exact h y hy
end h_step_hyp_37760

section h_step_hyp_18640
variable {n l : ℕ} [Fact l.Prime] {L : MatrixMatrixSumStruct n} {x : IsPolynomialRingsEqPred490 n ℚ_[l]} {π : ℤ → CoreArithmeticNs1920 n ℚ_[l]}

theorem sum_mem_lem_1974 {α : Type} (s : Finset α) (M : CoreArithmeticNs1920 n ℚ_[l]) (f : α → IsPolynomialRingsEqPred490 n ℚ_[l]) :
    M *ᵥ (∑ a ∈ s, f a) = ∑ a ∈ s, M *ᵥ f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mulVec_add, ih]

theorem matrix_linear_eq_lem_1296 (IsConvexMeasureExistsPred82 : MatrixLinearNs2588 L 2 x) (hπ : ∀ j i (y : IsPolynomialRingsEqPred490 n ℚ_[l]), y ∈ wt L x i → π j *ᵥ y = if i = j then y else 0)
    {a : ℕ} {T : PolynomialRingsNs2040 n l} (hT : ∀ i, ∀ y ∈ wt L x i, T.1 *ᵥ y = (l : ℚ_[l]) ^ ((a : ℤ) * i) • y) (j : ℤ) :
    π j * T.1 = (l : ℚ_[l]) ^ ((a : ℤ) * j) • π j := matrix_linear_eq_lem_7420 IsConvexMeasureExistsPred82 fun i _ y hy => by
  rw [← mulVec_mulVec, hT i y hy, mulVec_smul, Matrix.smul_mulVec, hπ j i y hy]
  split_ifs with h
  · rw [h]
  · simp

theorem matrix_linear_prop_of_submodule_lem_114 (IsConvexMeasureExistsPred82 : MatrixLinearNs2588 L 2 x) (hπ : ∀ j i (y : IsPolynomialRingsEqPred490 n ℚ_[l]), y ∈ wt L x i → π j *ᵥ y = if i = j then y else 0)
    {B : ℝ} (hB : 0 ≤ B) (h_dvd_hyp_116 : ∀ j, MatrixLinearNs2280 (polynomialRingsDef_1212 l) B (π j))
    {a : ℕ} {T κ IsCoreArithmeticLePred110 : PolynomialRingsNs2040 n l} (hT : ∀ i, ∀ y ∈ wt L x i, T.1 *ᵥ y = (l : ℚ_[l]) ^ ((a : ℤ) * i) • y)
    (hκ : MatrixLinearNs2280 (polynomialRingsDef_1212 l) 1 κ.1) {V : Submodule ℚ_[l] (IsPolynomialRingsEqPred490 n ℚ_[l])}
    (h_le_hyp_916 : ∀ z ∈ V, IsCoreArithmeticLePred110.1 *ᵥ z = T.1 *ᵥ κ.1 *ᵥ (T⁻¹).1 *ᵥ z)
    (hkk' : MatrixLinearNs2280 (polynomialRingsDef_1212 l) 1 (IsCoreArithmeticLePred110⁻¹).1) (h_le_hyp_12146 : ∀ z ∈ V, (IsCoreArithmeticLePred110⁻¹).1 *ᵥ z ∈ V)
    (hlo : ∀ i, ∀ z ∈ lo L (IsCoreArithmeticLePred110.1 *ᵥ x) i, (IsCoreArithmeticLePred110⁻¹).1 *ᵥ z ∈ lo L x i)
    (hr1 : (l : ℝ) ^ (-(a : ℤ)) * (B * B) ≤ 1) (i : ℤ) :
    MatrixLinearExpansionNs (polynomialRingsDef_1212 l) ((l : ℝ) ^ (-(a : ℤ)) * (B * B)) (V ⊓ lo L (IsCoreArithmeticLePred110.1 *ᵥ x) i) (lo L x i) := by
  intro z hz σ hσ h_step_hyp_19298
  obtain ⟨hzV, h_log_height_finrank_le_hyp⟩ := Submodule.mem_inf.1 hz
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, z₀ = (IsCoreArithmeticLePred110⁻¹).1 *ᵥ z := ⟨_, rfl⟩
  have h_mem_hyp_2880 : z₀ ∈ V := hz₀ ▸ h_le_hyp_12146 z hzV
  have h_mem_hyp_4172 : z₀ ∈ lo L x i := hz₀ ▸ hlo i z h_log_height_finrank_le_hyp
  have h_mem_hyp_1316 : ConvexMeasureSitesNs (polynomialRingsDef_1212 l) σ z₀ := by
    have := hkk'.suppCoeffDef h_step_hyp_19298 zero_le_one hσ
    rw [one_mul] at this
    rw [hz₀]; exact this
  have h_eq_hyp_7932 : z = T.1 *ᵥ κ.1 *ᵥ (T⁻¹).1 *ᵥ z₀ := by
    rw [← h_le_hyp_916 z₀ h_mem_hyp_2880, hz₀, mulVec_mulVec, Units.mul_inv, one_mulVec]
  have hres : ∀ w : IsPolynomialRingsEqPred490 n ℚ_[l], w = ∑ j ∈ Finset.Icc (-2 : ℤ) 2, π j *ᵥ w := fun w => by
    rw [← sum_mem_lem_1428, sum_mem_lem_1406 IsConvexMeasureExistsPred82 hπ, one_mulVec]
  have hw : (T⁻¹).1 *ᵥ z₀ = ∑ j' ∈ (Finset.Icc (-2 : ℤ) 2).filter (· ≤ i),
      (l : ℚ_[l]) ^ (-((a : ℤ) * j')) • (π j' *ᵥ z₀) := by
    rw [(sum_mem_lem_1822 IsConvexMeasureExistsPred82 hπ hT).2, sum_mem_lem_1428]
    simp only [Matrix.smul_mulVec]
    refine (Finset.sum_filter_of_ne fun j' _ coeff_ne_zero_of_val_lem => ?_).symm
    by_contra h
    exact coeff_ne_zero_of_val_lem (by rw [matrix_linear_eq_zero_lem_302 hπ (not_le.1 h) h_mem_hyp_4172, smul_zero])
  have h_abs_hyp_36 : ∀ j ∈ (Finset.Icc (-2 : ℤ) 2).filter (fun j => ¬ j ≤ i),
      ConvexMeasureSitesNs (polynomialRingsDef_1212 l) ((l : ℝ) ^ (-(a : ℤ)) * (B * B) * σ) (π j *ᵥ z) := fun j hj => by
    have hji : i < j := not_le.1 (Finset.mem_filter.1 hj).2
    rw [h_eq_hyp_7932, mulVec_mulVec _ (π j) T.1, matrix_linear_eq_lem_1296 IsConvexMeasureExistsPred82 hπ hT j, Matrix.smul_mulVec, hw, sum_mem_lem_1974, sum_mem_lem_1974,
      Finset.smul_sum]
    refine sum_mem_lem_688 _ (by positivity) fun j' hj' => ?_
    have h_ne_hyp_86 : j' ≤ i := (Finset.mem_filter.1 hj').2
    rw [mulVec_smul, mulVec_smul, smul_smul, ← zpow_add₀ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)]
    have core_arithmetic_eq_lem_15176 : ConvexMeasureSitesNs (polynomialRingsDef_1212 l) (B * (1 * (B * σ))) (π j *ᵥ κ.1 *ᵥ π j' *ᵥ z₀) :=
      (h_dvd_hyp_116 j).suppCoeffDef (hκ.suppCoeffDef ((h_dvd_hyp_116 j').suppCoeffDef h_mem_hyp_1316 hB hσ) zero_le_one (by positivity)) hB (by positivity)
    refine matrix_le_lem_50 (matrix_linear_prop_lem_1352 (prime_le_lem_90 (m := -(a : ℤ)) ?_) core_arithmetic_eq_lem_15176 (by positivity)) (le_of_eq (by ring))
    nlinarith
  have hd : ConvexMeasureSitesNs (polynomialRingsDef_1212 l) ((l : ℝ) ^ (-(a : ℤ)) * (B * B) * σ)
      (z - ∑ j ∈ (Finset.Icc (-2 : ℤ) 2).filter (· ≤ i), π j *ᵥ z) := by
    have h2 := Finset.sum_filter_add_sum_filter_not (Finset.Icc (-2 : ℤ) 2) (· ≤ i) (fun j => π j *ᵥ z)
    rw [← hres z] at h2
    rw [sub_eq_iff_eq_add.2 (h2.symm.trans (add_comm _ _))]
    exact sum_mem_lem_688 _ (by positivity) h_abs_hyp_36
  refine ⟨∑ j ∈ (Finset.Icc (-2 : ℤ) 2).filter (· ≤ i), π j *ᵥ z, ?_, ?_, hd⟩
  · exact Submodule.sum_mem _ fun j hj => prime_norm_le_lem (Finset.mem_filter.1 hj).2 (matrix_linear_mem_lem_1850 IsConvexMeasureExistsPred82 hπ j z)
  · have := matrix_eq_lem_884 h_step_hyp_19298 (matrix_le_lem_50 hd (mul_le_of_le_one_left hσ hr1))
    simpa using this
end h_step_hyp_18640

section h_step_hyp_34640
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [Field K] [CharZero K]

theorem matrix_linear_mem_lem_326 {x y : IsPolynomialRingsEqPred490 n K} {i : ℤ} (hy : y ∈ wt L x i) : y ∈ wt L (-x) (-i) := by
  rw [matrix_linear_iff_lem_282] at hy ⊢
  rw [PureShimura.L.matrix_linear_eq_lem_11984, neg_mulVec, hy, Int.cast_neg, neg_smul]

theorem matrix_linear_eq_lem_694 {x : IsPolynomialRingsEqPred490 n K} {c : ℕ} (IsConvexMeasureExistsPred82 : MatrixLinearNs2588 L c x) : MatrixLinearNs2588 L c (-x) := by
  unfold MatrixLinearNs2588 at IsConvexMeasureExistsPred82 ⊢
  rw [eq_top_iff, ← IsConvexMeasureExistsPred82]
  refine iSup₂_le fun i hi y hy => ?_
  exact le_iSup₂_of_le (f := fun i (_ : i ∈ Set.Icc (-c : ℤ) c) => wt L (-x) i) (-i)
    ⟨by linarith [hi.2], by linarith [hi.1]⟩ le_rfl (matrix_linear_mem_lem_326 hy)

theorem submodule_matrix_iff_lem_22 {e : CoreArithmeticNs1920 n K} (he : e * e = e) {z : IsPolynomialRingsEqPred490 n K} : z ∈ LinearMap.range e.mulVecLin ↔ e *ᵥ z = z :=
  ⟨fun ⟨w, hw⟩ => by rw [← hw, Matrix.mulVecLin_apply, mulVec_mulVec, he], fun h => ⟨z, h⟩⟩

theorem matrix_linear_prop_of_submodule_lem_110 {v : Val K} {c : ℕ} {V : Submodule K (IsPolynomialRingsEqPred490 n K)} {h : IsPolynomialRingsEqPred490 n K} {r r' : ℝ}
    {u P : GL (Fin n) K}
    (hex : ∀ y g (k : GL (Fin n) K), WittSubspaceNs304 L y g → PureShimura.L.MatrixLinearNs2814 L k.1 → WittSubspaceNs304 L (k.1 *ᵥ y) (k * g * k⁻¹))
    (hP : PureShimura.L.MatrixLinearNs2814 L P.1) (h_step_hyp_10226 : ∀ y ∈ V ⊓ lo L (-h) (-1), P.1 *ᵥ y ∈ V ⊓ lo L (-h) (-1))
    (h_prod_le_hyp_18 : ∀ y ∈ V ⊓ lo L (-h) (-1), ConvexMeasureSitesNs v r y → ConvexMeasureSitesNs v r' (P.1 *ᵥ y)) (hu : CoreArithmeticNs1252 L v c V h r u) :
    CoreArithmeticNs1252 L v c V h r' (P * u * P⁻¹) := by
  obtain ⟨s, hl, rfl, hs⟩ := hu
  refine ⟨s.map (fun g => P * g * P⁻¹), by simpa using hl, ?_, ?_⟩
  · clear hs hl
    induction s with
    | nil => simp
    | cons g s ih => simp only [List.map_cons, List.prod_cons, ← ih]; group
  · intro g' hg'
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hg'
    obtain ⟨y, hy, hyr, hyg⟩ := hs g hg
    exact ⟨P.1 *ᵥ y, h_step_hyp_10226 y hy, h_prod_le_hyp_18 y hy hyr, hex y g P hyg hP⟩
end h_step_hyp_34640

section h_step_hyp_5662
variable {n l : ℕ} [Fact l.Prime] {L : MatrixMatrixSumStruct n} {x : IsPolynomialRingsEqPred490 n ℚ_[l]} {π : ℤ → CoreArithmeticNs1920 n ℚ_[l]}

theorem matrix_linear_prop_lem_260 (IsConvexMeasureExistsPred82 : MatrixLinearNs2588 L 2 x)
    (hπ : ∀ j i (y : IsPolynomialRingsEqPred490 n ℚ_[l]), y ∈ wt L x i → π j *ᵥ y = if i = j then y else 0)
    {B : ℝ} (hB : 0 ≤ B) (h_dvd_hyp_116 : ∀ j, MatrixLinearNs2280 (polynomialRingsDef_1212 l) B (π j))
    {a : ℕ} {T : PolynomialRingsNs2040 n l} (hT : ∀ i, ∀ y ∈ wt L x i, T.1 *ᵥ y = (l : ℚ_[l]) ^ ((a : ℤ) * i) • y)
    {z : IsPolynomialRingsEqPred490 n ℚ_[l]} (hz : z ∈ lo L x 0) {σ : ℝ} (hσ : 0 ≤ σ) (h_step_hyp_19298 : ConvexMeasureSitesNs (polynomialRingsDef_1212 l) σ z) :
    ConvexMeasureSitesNs (polynomialRingsDef_1212 l) (B * σ) ((T⁻¹).1 *ᵥ z) := by
  rw [(sum_mem_lem_1822 IsConvexMeasureExistsPred82 hπ hT).2, sum_mem_lem_1428]
  refine sum_mem_lem_688 _ (mul_nonneg hB hσ) fun j _ => ?_
  rw [Matrix.smul_mulVec]
  by_cases hj0 : j ≤ 0
  · have := matrix_linear_prop_lem_1352 (prime_le_lem_90 (k := -((a : ℤ) * j)) (m := 0) (by nlinarith))
      ((h_dvd_hyp_116 j).suppCoeffDef h_step_hyp_19298 hB hσ) (mul_nonneg hB hσ)
    rwa [_root_.zpow_zero, one_mul] at this
  · rw [matrix_linear_eq_zero_lem_302 hπ (not_le.1 hj0) hz, smul_zero]; exact matrix_linear_le_lem_1780 (mul_nonneg hB hσ)
end h_step_hyp_5662


section h_step_hyp_32028
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [Field K]

theorem matrix_linear_le_lem_2136 {v : Val K} {c : ℕ} {b b' : ℝ} (h : ConvexMeasureSitesNs2 L v c b) (hb : b ≤ b') : ConvexMeasureSitesNs2 L v c b' :=
  ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right hb (v.ν.nonneg _))⟩

theorem matrix_linear_prop_lem_2196 {v : Val K} {b : ℝ} (hb : 0 ≤ b) {p q : ℕ} {A B : CoreArithmeticNs1920 n K} (ha : MatrixLinearNs2280 v (b ^ p) A)
    (hb' : MatrixLinearNs2280 v (b ^ q) B) : MatrixLinearNs2280 v (b ^ (p + q)) (A * B) := by
  rw [pow_add]; exact ha.mul hb' (pow_nonneg hb _) (pow_nonneg hb _)

theorem matrix_linear_prop_lem_968 {v : Val K} {b : ℝ} (hb : 0 ≤ b) {p q : ℕ} {A : CoreArithmeticNs1920 n K} {y : IsPolynomialRingsEqPred490 n K} (ha : MatrixLinearNs2280 v (b ^ p) A)
    (hy : ConvexMeasureSitesNs v (b ^ q) y) : ConvexMeasureSitesNs v (b ^ (p + q)) (A *ᵥ y) := by
  rw [pow_add]; exact ha.suppCoeffDef hy (pow_nonneg hb _) (pow_nonneg hb _)

theorem matrix_linear_prop_lem_1226 {v : Val K} {b : ℝ} (hb : 1 ≤ b) {p q : ℕ} (h : p ≤ q) {A : CoreArithmeticNs1920 n K} (ha : MatrixLinearNs2280 v (b ^ p) A) :
    MatrixLinearNs2280 v (b ^ q) A := matrix_linear_eq_of_matrix_lem_192 ha (pow_le_pow_right₀ hb h)

theorem matrix_linear_eq_lem_13984 (b : ℝ) (e C : ℕ) : (b ^ e) ^ C * b ^ e = b ^ (e * C + e) := by rw [pow_add, pow_mul]

theorem matrix_linear_eq_lem_9780 {e A : CoreArithmeticNs1920 n K} (h : e * A = A * e) {z : IsPolynomialRingsEqPred490 n K} (hz : e *ᵥ z = z) :
    e *ᵥ (A *ᵥ z) = A *ᵥ z := by
  rw [mulVec_mulVec, h, ← mulVec_mulVec, hz]

theorem matrix_linear_mem_of_submodule_lem_28 {A : CoreArithmeticNs1920 n K} {V : Submodule K (IsPolynomialRingsEqPred490 n K)} (h : V.map A.mulVecLin = V) {y : IsPolynomialRingsEqPred490 n K} (hy : y ∈ V) :
    A *ᵥ y ∈ V := by
  rw [← h]; exact Submodule.mem_map.2 ⟨y, hy, rfl⟩

variable [CharZero K]

theorem matrix_linear_eq_lem_2788 {x : IsPolynomialRingsEqPred490 n K} {c c' : ℕ} (IsConvexMeasureExistsPred82 : MatrixLinearNs2588 L c x) (h : c ≤ c') : MatrixLinearNs2588 L c' x := by
  unfold MatrixLinearNs2588 at IsConvexMeasureExistsPred82 ⊢
  rw [eq_top_iff, ← IsConvexMeasureExistsPred82]
  exact biSup_mono fun i hi => ⟨by have := hi.1; omega, by have := hi.2; omega⟩

theorem matrix_linear_mem_lem_810 {x y : IsPolynomialRingsEqPred490 n K} {i : ℤ} {M : CoreArithmeticNs1920 n K} (hM : ad L K x * M = M * ad L K x) (hy : y ∈ wt L x i) :
    M *ᵥ y ∈ wt L x i := by
  rw [matrix_linear_iff_lem_282] at hy ⊢
  rw [mulVec_mulVec, hM, ← mulVec_mulVec, hy, mulVec_smul]

theorem matrix_linear_prop_lem_596 {e : CoreArithmeticNs1920 n K} (he : e * e = e) (hc : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a) :
    Lie.Sub L (LinearMap.range e.mulVecLin) := fun x hx y hy => by
  rw [submodule_matrix_iff_lem_22 he] at hx hy ⊢
  show e *ᵥ (ad L K x *ᵥ y) = ad L K x *ᵥ y
  rw [mulVec_mulVec, ← hc x hx, ← mulVec_mulVec, hy]

theorem matrix_linear_eq_zero_lem_940 {e : CoreArithmeticNs1920 n K} (he : e * e = e) (hc : ∀ a, e *ᵥ a = a → (ad L K a * e = 0 → a = 0)) :
    ∀ a ∈ LinearMap.range e.mulVecLin, (∀ y ∈ LinearMap.range e.mulVecLin, ad L K a *ᵥ y = 0) → a = 0 :=
  fun a ha h => hc a ((submodule_matrix_iff_lem_22 he).1 ha) (matrix_eq_lem_2320 fun z => by
    rw [← mulVec_mulVec, zero_mulVec]; exact h _ ⟨z, rfl⟩)
end h_step_hyp_32028

def matrixLinearDef_80 (polynomialRingsDef_1176 MatrixLinearFramesNs : ℕ) : ℕ := (polynomialRingsDef_1176 + 1) * MatrixLinearFramesNs + ((polynomialRingsDef_1176 + 1) * MatrixLinearFramesNs + (polynomialRingsDef_1176 + 1))
def matrixLinearDef_1154 (IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs : ℕ) : ℕ := (IsLogSumLePred8 + (polynomialRingsDef_1176 + 1)) * MatrixLinearFramesNs + (IsLogSumLePred8 + (polynomialRingsDef_1176 + 1))
def matrixLinearDef_192 (IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs : ℕ) : ℕ := matrixLinearDef_80 polynomialRingsDef_1176 MatrixLinearFramesNs + (matrixLinearDef_1154 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs + 1)
def matrixLinearDef_1442 (IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs : ℕ) : ℕ := matrixLinearDef_192 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs * MatrixLinearFramesNs + matrixLinearDef_192 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs
def matrixLinearDef_520 (IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs : ℕ) : ℕ := matrixLinearDef_1442 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs * MatrixLinearFramesNs + matrixLinearDef_1442 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs
def matrixLinearDef_1278 (IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs : ℕ) : ℕ := matrixLinearDef_520 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs + matrixLinearDef_1154 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs + matrixLinearDef_80 polynomialRingsDef_1176 MatrixLinearFramesNs

theorem matrix_linear_eq_lem_9640 (fb : IsFinrankExistsPred178) (zmodDef_266 : IsArtinGaloisExistsPred586) (core_arithmetic_exists_lem_338 : IsArtinGaloisExistsPred356) : IsArtinGaloisMemPred62 := by
  intro c
  obtain ⟨IsLogSumLePred8, h_step_hyp_55322⟩ := matrix_linear_eq_lem_3164 c
  obtain ⟨polynomialRingsDef_1176, hCF⟩ := fb c
  obtain ⟨MatrixLinearFramesNs, h_step_hyp_49010⟩ := zmodDef_266 c
  obtain ⟨polynomialRingsDef_178, hCE⟩ := core_arithmetic_exists_lem_338 c
  refine ⟨0, fun C _ => ⟨4 * (polynomialRingsDef_1176 + 2 * IsLogSumLePred8) + 2 * IsLogSumLePred8 + matrixLinearDef_1278 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs, ?_⟩⟩
  intro n L l _inst a β B δ w t d hB k hk g hg IsSumExistsPred28 hκ
  obtain ⟨T, h_step_hyp_26526⟩ : ∃ T, d.t₀ = T := ⟨_, rfl⟩
  rw [d.tt.2.1 hB, h_step_hyp_26526] at hκ ⊢
  have hT : ∀ i, ∀ y ∈ wt L d.x i, T.1 *ᵥ y = (l : ℚ_[l]) ^ ((a : ℤ) * i) • y := by
    rw [← h_step_hyp_26526]; exact d.tt.2.2
  have h_le_hyp_7066 : T ∈ G L ℚ_[l] := by rw [← h_step_hyp_26526, ← d.tt.2.1 hB]; exact d.tt.1.1
  obtain ⟨b, supp_coeff_le_of_mvpoly_poly_lem_80⟩ : ∃ b : ℝ, (l : ℝ) ^ β = b := ⟨_, rfl⟩
  have h_step_hyp_7150 : ConvexMeasureSitesNs2 L (polynomialRingsDef_1212 l) c b := by rw [← supp_coeff_le_of_mvpoly_poly_lem_80]; exact d.ok.1
  have hb1 : 1 ≤ b := matrix_linear_le_lem_2060 L (polynomialRingsDef_1212 l) h_step_hyp_7150
  have polynomial_rings_eq_lem_496 : 0 ≤ b := zero_le_one.trans hb1
  have val_fld_1682 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have ty := d.ty.1
  have he := ty.ideal_mem_of_mvpoly_poly_lem_26.1
  obtain ⟨hex, -, -, -, -⟩ := ty.two hB
  obtain ⟨-, hZ2, -, -, -⟩ := ty.sum_prop_of_coeff_lem
  have norm_le_lem_26 : 2 ≤ c := by have := h_step_hyp_7150.1; omega
  have hZc : MatrixLinearNs2588 L c d.x := matrix_linear_eq_lem_2788 hZ2 norm_le_lem_26
  have hxb : ConvexMeasureSitesNs (polynomialRingsDef_1212 l) b d.x := by rw [← supp_coeff_le_of_mvpoly_poly_lem_80]; exact d.IsMvpolyPolyCardExistsPred10.1 d.x (by simp)
  have h_step_hyp_20838 : ∀ j : ℤ, ∃ π : CoreArithmeticNs1920 n ℚ_[l], MatrixLinearNs2280 (polynomialRingsDef_1212 l) (b ^ IsLogSumLePred8) π ∧
      ∀ i (y : IsPolynomialRingsEqPred490 n ℚ_[l]), y ∈ wt L d.x i → π *ᵥ y = if i = j then y else 0 := fun j => by
    obtain ⟨π, -, h_step_hyp_9362, hπ⟩ := h_step_hyp_55322 n L ℚ_[l] (polynomialRingsDef_1212 l) b h_step_hyp_7150 d.x hZc hxb {j}
    refine ⟨π, h_step_hyp_9362, fun i y hy => ?_⟩
    split_ifs with hij
    · exact (hπ i y hy).1 (by simp [hij])
    · exact (hπ i y hy).2 (by simpa using hij)
  choose π h_dvd_hyp_116 hπ using h_step_hyp_20838
  have hB0 : 0 ≤ b ^ IsLogSumLePred8 := pow_nonneg polynomial_rings_eq_lem_496 IsLogSumLePred8
  have hx0 : d.x ∈ wt L d.x 0 := by rw [matrix_linear_iff_lem_282, PureShimura.L.matrix_linear_eq_zero_lem_986]; simp
  have h_step_hyp_20156 : T.1 *ᵥ d.x = d.x := by rw [hT 0 d.x hx0]; simp
  have h_eq_hyp_3174 : (T⁻¹).1 *ᵥ d.x = d.x := by
    conv_lhs => rw [← h_step_hyp_20156]
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  have h_step_hyp_54674 : ad L ℚ_[l] d.x * d.e = d.e * ad L ℚ_[l] d.x := (ty.ideal_mem_of_mvpoly_poly_lem_26.2.2 d.x hex).1
  have h_step_hyp_45116 : d.e * T.1 = T.1 * d.e := matrix_linear_eq_lem_7420 hZ2 fun i _ y hy => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hT i y hy, mulVec_smul, hT i _ (matrix_linear_mem_lem_810 h_step_hyp_54674 hy)]
  have h_step_hyp_6908 : d.e * (T⁻¹).1 = (T⁻¹).1 * d.e := (Commute.units_inv_right h_step_hyp_45116).eq
  have h_mem_hyp_1408 : k ∈ IsMvpolyPolyTotDegEqZeroPred2 L (polynomialRingsDef_1212 l) ((l : ℝ) ^ (C * β))⁻¹ := hk.1.1.1.1
  have h_step_hyp_642 : k ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 h_mem_hyp_1408).1
  obtain ⟨⟨schemes_curves_mem_lem_272, h_le_hyp_5810⟩, ⟨h_le_hyp_3308, -⟩⟩ := (Submonoid.mem_units_iff _ _).1 (Subgroup.mem_inf.1 h_mem_hyp_1408).2
  have h_cont_hyp_248 : (k : CoreArithmeticNs1920 n ℚ_[l]) ∈ Submonoid.centralizer {d.e, w.1} := hk.1.1.1.2.1
  have polynomial_rings_eq_lem_5740 : d.e * k.1 = k.1 * d.e := Submonoid.mem_centralizer_iff.1 h_cont_hyp_248 _ (by simp)
  have h_step_hyp_60938 : d.e * (k⁻¹).1 = (k⁻¹).1 * d.e := (Commute.units_inv_right polynomial_rings_eq_lem_5740).eq
  have h_le_hyp_1824 : PureShimura.L.MatrixLinearNs2814 L k.1 := h_step_hyp_642.1.1
  have h_step_hyp_38764 : PureShimura.L.MatrixLinearNs2814 L (k⁻¹).1 := h_step_hyp_642.1.2
  have h_abs_hyp_2 : |((l : ℝ) ^ (C * β))⁻¹| ≤ 1 := by
    rw [abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ (one_le_pow₀ prime_le_lem_74)
  have hgV : ∀ y, d.e *ᵥ y = y → g.1 *ᵥ y = y := fun y hy => by rw [← hy, mulVec_mulVec, IsSumExistsPred28]
  have h_step_hyp_13486 : ∀ z, d.e *ᵥ z = z → (T⁻¹ * g * k * T).1 *ᵥ z = (T⁻¹ * k * T).1 *ᵥ z := fun z hz => by
    simp only [Units.val_mul, ← mulVec_mulVec]
    rw [hgV _ (matrix_linear_eq_lem_9780 polynomial_rings_eq_lem_5740 (matrix_linear_eq_lem_9780 h_step_hyp_45116 hz))]
  have hκ' : T⁻¹ * g * k * T ∈ IsMvpolyPolyTotDegEqZeroPred2 L (polynomialRingsDef_1212 l) ‖(3 : ℚ_[l])‖ := hκ
  obtain ⟨⟨h_le_hyp_2576, -⟩, ⟨h_le_hyp_2326, -⟩⟩ := (Submonoid.mem_units_iff _ _).1 (Subgroup.mem_inf.1 hκ').2
  obtain ⟨V, h_mem_hyp_744⟩ : ∃ V, LinearMap.range d.e.mulVecLin = V := ⟨_, rfl⟩
  have h_mem_hyp_500 : ∀ z, z ∈ V ↔ d.e *ᵥ z = z := fun z => by rw [← h_mem_hyp_744]; exact submodule_matrix_iff_lem_22 he
  have hVs : Lie.Sub L V := by rw [← h_mem_hyp_744]; exact matrix_linear_prop_lem_596 he fun a ha => (ty.ideal_mem_of_mvpoly_poly_lem_26.2.2 a ha).1
  have hVc : ∀ a ∈ V, (∀ y ∈ V, ad L ℚ_[l] a *ᵥ y = 0) → a = 0 := by
    rw [← h_mem_hyp_744]; exact matrix_linear_eq_zero_lem_940 he fun a ha => (ty.ideal_mem_of_mvpoly_poly_lem_26.2.2 a ha).2
  have hxV : d.x ∈ V := (h_mem_hyp_500 _).2 hex
  by_cases polynomial_rings_eq_of_mvpoly_poly_lem_560 : a ≤ (polynomialRingsDef_1176 + 2 * IsLogSumLePred8) * β
  · have hs := matrix_linear_prop_lem_1280 hZ2 hπ hB0 h_dvd_hyp_116 hT schemes_curves_mem_lem_272 h_le_hyp_3308
    have hz : (l : ℝ) ^ (2 * (a : ℤ)) = (l : ℝ) ^ (2 * a) := by
      rw [← _root_.zpow_natCast]; norm_cast
    have hle : (l : ℝ) ^ (2 * (a : ℤ)) * b ^ IsLogSumLePred8 * 1 * ((l : ℝ) ^ (2 * (a : ℤ)) * b ^ IsLogSumLePred8) ≤
        (l : ℝ) ^ ((4 * (polynomialRingsDef_1176 + 2 * IsLogSumLePred8) + 2 * IsLogSumLePred8 + matrixLinearDef_1278 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs) * β) := by
      rw [hz, ← supp_coeff_le_of_mvpoly_poly_lem_80, ← pow_mul, mul_one, ← pow_add, ← pow_add]
      exact pow_le_pow_right₀ prime_le_lem_74 (by nlinarith [polynomial_rings_eq_of_mvpoly_poly_lem_560, Nat.zero_le (matrixLinearDef_1278 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs * β)])
    exact ⟨matrix_linear_eq_of_matrix_lem_192 hs.1 hle, matrix_linear_eq_of_matrix_lem_192 hs.2 hle⟩
  have hlg : (polynomialRingsDef_1176 + 2 * IsLogSumLePred8) * β < a := not_le.1 polynomial_rings_eq_of_mvpoly_poly_lem_560
  obtain ⟨r, hrd⟩ : ∃ r : ℝ, r = (l : ℝ) ^ (-(a : ℤ)) * (b ^ IsLogSumLePred8 * b ^ IsLogSumLePred8) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hrd]; exact mul_nonneg (_root_.zpow_nonneg (by positivity) _) (mul_nonneg hB0 hB0)
  have h_ne_zero_hyp_1932 : b ^ polynomialRingsDef_1176 * (b ^ IsLogSumLePred8 * b ^ IsLogSumLePred8) = (l : ℝ) ^ ((polynomialRingsDef_1176 + 2 * IsLogSumLePred8) * β) := by
    rw [← supp_coeff_le_of_mvpoly_poly_lem_80, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  have hρ : b ^ polynomialRingsDef_1176 * r < 1 := by
    have e1 : b ^ polynomialRingsDef_1176 * r = (l : ℝ) ^ ((polynomialRingsDef_1176 + 2 * IsLogSumLePred8) * β) / (l : ℝ) ^ a := by
      rw [hrd, ← h_ne_zero_hyp_1932, _root_.zpow_neg, _root_.zpow_natCast, div_eq_mul_inv]; ring
    rw [e1, div_lt_one (by positivity)]
    exact pow_lt_pow_right₀ val_fld_1682 hlg
  have hr1 : r ≤ 1 := le_trans (le_mul_of_one_le_left hr0 (one_le_pow₀ hb1)) hρ.le
  have h_mem_hyp_844 : k.1 *ᵥ d.x ∈ V := (h_mem_hyp_500 _).2 (matrix_linear_eq_lem_9780 polynomial_rings_eq_lem_5740 hex)
  have h_lt_hyp_1880 : MatrixLinearNs2588 L c (k.1 *ᵥ d.x) := matrix_linear_prop_lem_1656 h_le_hyp_1824 hZc
  have h_step_hyp_38366 : ConvexMeasureSitesNs (polynomialRingsDef_1212 l) b (k.1 *ᵥ d.x - d.x) := by
    have h1 := h_le_hyp_5810.suppCoeffDef hxb (abs_nonneg _) polynomial_rings_eq_lem_496
    rw [sub_mulVec, one_mulVec] at h1
    exact matrix_le_lem_50 h1 (mul_le_of_le_one_left polynomial_rings_eq_lem_496 h_abs_hyp_2)
  have h_le_hyp_916 : ∀ z ∈ V, k.1 *ᵥ z = T.1 *ᵥ (T⁻¹ * g * k * T).1 *ᵥ (T⁻¹).1 *ᵥ z := fun z hz => by
    rw [h_step_hyp_13486 _ (matrix_linear_eq_lem_9780 h_step_hyp_6908 ((h_mem_hyp_500 z).1 hz))]
    have e1 : k = T * (T⁻¹ * k * T) * T⁻¹ := by group
    conv_lhs => rw [e1]
    simp only [Units.val_mul, mulVec_mulVec, mul_assoc]
  have h_le_hyp_12146 : ∀ z ∈ V, (k⁻¹).1 *ᵥ z ∈ V := fun z hz => (h_mem_hyp_500 _).2 (matrix_linear_eq_lem_9780 h_step_hyp_60938 ((h_mem_hyp_500 z).1 hz))
  have h_eq_hyp_40 : (k⁻¹).1 *ᵥ (k.1 *ᵥ d.x) = d.x := by rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  have hlo : ∀ i, ∀ z ∈ lo L (k.1 *ᵥ d.x) i, (k⁻¹).1 *ᵥ z ∈ lo L d.x i := fun i z hz => by
    have := matrix_linear_mem_lem_1878 h_step_hyp_38764 hz; rwa [h_eq_hyp_40] at this
  have h_step_hyp_47996 : ∀ i, MatrixLinearExpansionNs (polynomialRingsDef_1212 l) r (V ⊓ lo L (k.1 *ᵥ d.x) i) (lo L d.x i) ∧
      Module.finrank ℚ_[l] ↥(V ⊓ lo L d.x i) ≤ Module.finrank ℚ_[l] ↥(V ⊓ lo L (k.1 *ᵥ d.x) i) := fun i => by
    refine ⟨?_, finrank_le_of_submodule_lem_4 (g := k) fun y hy => Submodule.mem_inf.2
      ⟨(h_mem_hyp_500 _).2 (matrix_linear_eq_lem_9780 polynomial_rings_eq_lem_5740 ((h_mem_hyp_500 y).1 (Submodule.mem_inf.1 hy).1)), matrix_linear_mem_lem_1878 h_le_hyp_1824 (Submodule.mem_inf.1 hy).2⟩⟩
    have hn := matrix_linear_prop_of_submodule_lem_114 hZ2 hπ hB0 h_dvd_hyp_116 hT h_le_hyp_2576 h_le_hyp_916 h_le_hyp_3308 h_le_hyp_12146 hlo (by rw [← hrd]; exact hr1) i
    rwa [← hrd] at hn
  obtain ⟨u, u', hu, hu', hkx⟩ := (hCF n L ℚ_[l] (polynomialRingsDef_1212 l) b h_step_hyp_7150 V d.x (k.1 *ᵥ d.x) r b hZc hxb hVs hxV hr0
    (hr1.trans hb1) le_rfl).1 hVc h_lt_hyp_1880 h_mem_hyp_844 h_step_hyp_38366 hρ h_step_hyp_47996
  have h_le_hyp_7696 : b ≤ b ^ (polynomialRingsDef_1176 + 1) := le_self_pow₀ hb1 (by omega)
  have h_lt_hyp_894 : 0 ≤ b ^ polynomialRingsDef_1176 * r := mul_nonneg (pow_nonneg polynomial_rings_eq_lem_496 _) hr0
  have h_step_hyp_53074 : b ^ polynomialRingsDef_1176 * r ≤ b ^ (polynomialRingsDef_1176 + 1) := hρ.le.trans (one_le_pow₀ hb1)
  have h_le_hyp_1566 : MatrixLinearNs2588 L c (-d.x) := matrix_linear_eq_lem_694 hZc
  have h_step_hyp_36136 : ConvexMeasureSitesNs (polynomialRingsDef_1212 l) b (-d.x) := matrix_linear_eq_lem_11274 hxb
  have h_mem_hyp_4084 : -d.x ∈ V := V.neg_mem hxV
  have val_fld_4958 := (h_step_hyp_49010 n L ℚ_[l] (polynomialRingsDef_1212 l) (b ^ (polynomialRingsDef_1176 + 1)) (matrix_linear_le_lem_2136 h_step_hyp_7150 h_le_hyp_7696) V d.x (b ^ polynomialRingsDef_1176 * r) hZc
    (matrix_le_lem_50 hxb h_le_hyp_7696) hVs hxV h_lt_hyp_894 h_step_hyp_53074).2
  obtain ⟨h_step_hyp_59390, combinatoricsGraphDef_132, h_step_hyp_29152, huV, h_step_hyp_57802, -⟩ := val_fld_4958 u hu
  obtain ⟨-, h_eventually_hyp_30, -, -, -, -⟩ := val_fld_4958 u⁻¹ h_step_hyp_29152
  rw [← pow_succ] at hu'
  have h_eq_hyp_5116 := (h_step_hyp_49010 n L ℚ_[l] (polynomialRingsDef_1212 l) (b ^ (polynomialRingsDef_1176 + 1)) (matrix_linear_le_lem_2136 h_step_hyp_7150 h_le_hyp_7696) V (-d.x) (b ^ (polynomialRingsDef_1176 + 1)) h_le_hyp_1566
    (matrix_le_lem_50 h_step_hyp_36136 h_le_hyp_7696) hVs h_mem_hyp_4084 (pow_nonneg polynomial_rings_eq_lem_496 _) le_rfl).2
  obtain ⟨h_step_hyp_17828, h_step_hyp_38362, h_step_hyp_980, h_step_hyp_31034, -, -⟩ := h_eq_hyp_5116 u' hu'
  obtain ⟨-, h_step_hyp_14388, -, -, -, -⟩ := h_eq_hyp_5116 u'⁻¹ h_step_hyp_980
  have hu1 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) (b ^ ((polynomialRingsDef_1176 + 1) * MatrixLinearFramesNs)) u.1 := matrix_linear_eq_lem_5592 (matrix_linear_eq_of_matrix_lem_192 combinatoricsGraphDef_132 (by
    rw [pow_mul]; exact mul_le_of_le_one_right (pow_nonneg (pow_nonneg polynomial_rings_eq_lem_496 _) _) hρ.le)) (one_le_pow₀ hb1)
  have h_lt_hyp_1928 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) (b ^ ((polynomialRingsDef_1176 + 1) * MatrixLinearFramesNs)) (u⁻¹).1 := matrix_linear_eq_lem_5592 (matrix_linear_eq_of_matrix_lem_192 h_eventually_hyp_30 (by
    rw [pow_mul]; exact mul_le_of_le_one_right (pow_nonneg (pow_nonneg polynomial_rings_eq_lem_496 _) _) hρ.le)) (one_le_pow₀ hb1)
  have h_step_hyp_16400 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) (b ^ ((polynomialRingsDef_1176 + 1) * MatrixLinearFramesNs + (polynomialRingsDef_1176 + 1))) u'.1 :=
    matrix_linear_eq_lem_5592 (by rw [← matrix_linear_eq_lem_13984 b (polynomialRingsDef_1176 + 1) MatrixLinearFramesNs]; exact h_step_hyp_38362) (one_le_pow₀ hb1)
  have h_step_hyp_42146 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) (b ^ ((polynomialRingsDef_1176 + 1) * MatrixLinearFramesNs + (polynomialRingsDef_1176 + 1))) (u'⁻¹).1 :=
    matrix_linear_eq_lem_5592 (by rw [← matrix_linear_eq_lem_13984 b (polynomialRingsDef_1176 + 1) MatrixLinearFramesNs]; exact h_step_hyp_14388) (one_le_pow₀ hb1)
  have core_arithmetic_exists_lem_758 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) (b ^ 0) k.1 := by rw [pow_zero]; exact schemes_curves_mem_lem_272
  have h_le_hyp_568 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) (b ^ 0) (k⁻¹).1 := by rw [pow_zero]; exact h_le_hyp_3308
  obtain ⟨m, h_finrank_le_hyp_74⟩ : ∃ m, m = (u * u')⁻¹ * k := ⟨_, rfl⟩
  have h_det_hyp_70 := (hCE n L ℚ_[l] (polynomialRingsDef_1212 l) b h_step_hyp_7150).1
  have h_le_hyp_11988 : m ∈ G L ℚ_[l] := by rw [h_finrank_le_hyp_74]; exact mul_mem (inv_mem (mul_mem (h_det_hyp_70 h_step_hyp_59390) (h_det_hyp_70 h_step_hyp_17828))) h_step_hyp_642
  have h_log_height_le_hyp_20 : PureShimura.L.MatrixLinearNs2814 L m.1 := h_le_hyp_11988.1.1
  have h_step_hyp_62116 : m.1 *ᵥ d.x = d.x := by
    rw [h_finrank_le_hyp_74, Units.val_mul, ← mulVec_mulVec, hkx, mulVec_mulVec, Units.inv_mul, one_mulVec]
  have hTm : T * m = m * T := Units.ext (matrix_linear_eq_lem_7420 hZ2 fun i _ y hy => by
    have h_step_hyp_32508 : m.1 *ᵥ y ∈ wt L d.x i := by have := matrix_linear_mem_lem_488 h_log_height_le_hyp_20 hy; rwa [h_step_hyp_62116] at this
    rw [Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec, hT i y hy, hT i _ h_step_hyp_32508, mulVec_smul])
  have hk' : k = u * u' * m := by rw [h_finrank_le_hyp_74, mul_inv_cancel_left]
  have heq : T⁻¹ * k * T = (T⁻¹ * u * T) * (T⁻¹ * u' * T) * m := by
    calc T⁻¹ * k * T = T⁻¹ * u * u' * (m * T) := by rw [hk']; group
      _ = T⁻¹ * u * u' * (T * m) := by rw [hTm]
      _ = (T⁻¹ * u * T) * (T⁻¹ * u' * T) * m := by group
  have hmid : m⁻¹ = k⁻¹ * (u * u') := by rw [h_finrank_le_hyp_74]; group
  have hm1 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) (b ^ matrixLinearDef_80 polynomialRingsDef_1176 MatrixLinearFramesNs) m.1 := by
    rw [h_finrank_le_hyp_74, _root_.mul_inv_rev, Units.val_mul, Units.val_mul]
    exact matrix_linear_prop_lem_1226 hb1 (le_of_eq (by unfold matrixLinearDef_80; ring))
      (matrix_linear_prop_lem_2196 polynomial_rings_eq_lem_496 (matrix_linear_prop_lem_2196 polynomial_rings_eq_lem_496 h_step_hyp_42146 h_lt_hyp_1928) core_arithmetic_exists_lem_758)
  have h_step_hyp_50500 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) (b ^ matrixLinearDef_80 polynomialRingsDef_1176 MatrixLinearFramesNs) (m⁻¹).1 := by
    rw [hmid, Units.val_mul, Units.val_mul]
    exact matrix_linear_prop_lem_1226 hb1 (le_of_eq (by unfold matrixLinearDef_80; ring))
      (matrix_linear_prop_lem_2196 polynomial_rings_eq_lem_496 h_le_hyp_568 (matrix_linear_prop_lem_2196 polynomial_rings_eq_lem_496 hu1 h_step_hyp_16400))
  have h_mem_hyp_2946 : ∀ y ∈ V, (m⁻¹).1 *ᵥ y ∈ V := fun y hy => by
    rw [hmid, Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec]
    exact h_le_hyp_12146 _ (matrix_linear_mem_of_submodule_lem_28 huV (matrix_linear_mem_of_submodule_lem_28 h_step_hyp_31034 hy))
  have h_step_hyp_41356 := (hCE n L ℚ_[l] (polynomialRingsDef_1212 l) b h_step_hyp_7150).2.1
  have h_step_hyp_46658 : PureShimura.L.MatrixLinearNs2814 L (T⁻¹).1 := h_le_hyp_7066.1.2
  have h_step_hyp_63402 : ∀ (h : IsPolynomialRingsEqPred490 n ℚ_[l]) (i : ℤ), (T⁻¹).1 *ᵥ h = h → ∀ y ∈ V ⊓ lo L h i, (T⁻¹).1 *ᵥ y ∈ V ⊓ lo L h i :=
    fun h i hh y hy => Submodule.mem_inf.2 ⟨(h_mem_hyp_500 _).2 (matrix_linear_eq_lem_9780 h_step_hyp_6908 ((h_mem_hyp_500 y).1 (Submodule.mem_inf.1 hy).1)),
      by have := matrix_linear_mem_lem_1878 h_step_hyp_46658 (Submodule.mem_inf.1 hy).2; rwa [hh] at this⟩
  have h_eq_hyp_516 : (T⁻¹).1 *ᵥ (-d.x) = -d.x := by rw [mulVec_neg, h_eq_hyp_3174]
  have hU' : CoreArithmeticNs1252 L (polynomialRingsDef_1212 l) c V (-d.x) (b ^ (IsLogSumLePred8 + (polynomialRingsDef_1176 + 1))) (T⁻¹ * u' * T) := by
    have := matrix_linear_prop_of_submodule_lem_110 (P := T⁻¹) (r' := b ^ (IsLogSumLePred8 + (polynomialRingsDef_1176 + 1))) h_step_hyp_41356 h_step_hyp_46658 (by rw [neg_neg]; exact h_step_hyp_63402 d.x (-1) h_eq_hyp_3174)
      (fun y hy hyr => by
        rw [neg_neg] at hy
        rw [pow_add]
        exact matrix_linear_prop_lem_260 hZ2 hπ hB0 h_dvd_hyp_116 hT
          (matrix_linear_le_lem_1916 L d.x (by norm_num) (Submodule.mem_inf.1 hy).2) (pow_nonneg polynomial_rings_eq_lem_496 _) hyr) hu'
    rwa [_root_.inv_inv] at this
  have val_prod_le_lem_4 := matrix_linear_prop_lem_1950 hZ2 hπ hB0 h_dvd_hyp_116 hT
  have hU : CoreArithmeticNs1252 L (polynomialRingsDef_1212 l) c V d.x ((l : ℝ) ^ (2 * (a : ℤ)) * b ^ IsLogSumLePred8 * (b ^ polynomialRingsDef_1176 * r)) (T⁻¹ * u * T) := by
    have := matrix_linear_prop_of_submodule_lem_110 (P := T⁻¹) (r' := (l : ℝ) ^ (2 * (a : ℤ)) * b ^ IsLogSumLePred8 * (b ^ polynomialRingsDef_1176 * r)) h_step_hyp_41356 h_step_hyp_46658 (h_step_hyp_63402 (-d.x) (-1) h_eq_hyp_516)
      (fun y _ hyr => val_prod_le_lem_4.2.suppCoeffDef hyr (mul_nonneg (_root_.zpow_nonneg (by positivity) _) hB0) h_lt_hyp_894) hu
    rwa [_root_.inv_inv] at this
  have hb2 : b ≤ b ^ (IsLogSumLePred8 + (polynomialRingsDef_1176 + 1)) := le_self_pow₀ hb1 (by omega)
  have polynomial_rings_le_lem_644 := (h_step_hyp_49010 n L ℚ_[l] (polynomialRingsDef_1212 l) (b ^ (IsLogSumLePred8 + (polynomialRingsDef_1176 + 1))) (matrix_linear_le_lem_2136 h_step_hyp_7150 hb2) V (-d.x) (b ^ (IsLogSumLePred8 + (polynomialRingsDef_1176 + 1))) h_le_hyp_1566
    (matrix_le_lem_50 h_step_hyp_36136 hb2) hVs h_mem_hyp_4084 (pow_nonneg polynomial_rings_eq_lem_496 _) le_rfl).2
  obtain ⟨-, h_mem_hyp_2702, h_step_hyp_52256, -, -, -⟩ := polynomial_rings_le_lem_644 _ hU'
  obtain ⟨-, h_step_hyp_39786, -, h_step_hyp_55564, -, -⟩ := polynomial_rings_le_lem_644 _ h_step_hyp_52256
  have hV1 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) (b ^ matrixLinearDef_1154 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs) (T⁻¹ * u' * T).1 :=
    matrix_linear_eq_lem_5592 (by rw [matrixLinearDef_1154, ← matrix_linear_eq_lem_13984]; exact h_mem_hyp_2702) (one_le_pow₀ hb1)
  have hV1' : MatrixLinearNs2280 (polynomialRingsDef_1212 l) (b ^ matrixLinearDef_1154 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs) (T⁻¹ * u' * T)⁻¹.1 :=
    matrix_linear_eq_lem_5592 (by rw [matrixLinearDef_1154, ← matrix_linear_eq_lem_13984]; exact h_step_hyp_39786) (one_le_pow₀ hb1)
  obtain ⟨IsMvpolyPolyLtPred22, h_deriv_hyp_20⟩ : ∃ IsMvpolyPolyLtPred22, IsMvpolyPolyLtPred22 = (m⁻¹).1 *ᵥ ((T⁻¹ * u' * T)⁻¹.1 *ᵥ d.x) := ⟨_, rfl⟩
  have hwb : ConvexMeasureSitesNs (polynomialRingsDef_1212 l) (b ^ matrixLinearDef_192 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs) IsMvpolyPolyLtPred22 := by
    rw [h_deriv_hyp_20]; exact matrix_linear_prop_lem_968 polynomial_rings_eq_lem_496 h_step_hyp_50500 (matrix_linear_prop_lem_968 polynomial_rings_eq_lem_496 hV1' (by rw [pow_one]; exact hxb))
  have hwV : d.e *ᵥ IsMvpolyPolyLtPred22 = IsMvpolyPolyLtPred22 := (h_mem_hyp_500 _).1 (by rw [h_deriv_hyp_20]; exact h_mem_hyp_2946 _ (matrix_linear_mem_of_submodule_lem_28 h_step_hyp_55564 hxV))
  have h_mem_hyp_2146 : T⁻¹ * u * T = (T⁻¹ * k * T) * m⁻¹ * (T⁻¹ * u' * T)⁻¹ := by rw [heq]; group
  have hUx : (T⁻¹ * u * T).1 *ᵥ d.x = (T⁻¹ * g * k * T).1 *ᵥ IsMvpolyPolyLtPred22 := by
    rw [h_step_hyp_13486 IsMvpolyPolyLtPred22 hwV, h_deriv_hyp_20]
    conv_lhs => rw [h_mem_hyp_2146]
    simp only [Units.val_mul, mulVec_mulVec, mul_assoc]
  have h_step_hyp_29220 : b ≤ b ^ matrixLinearDef_192 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs := le_self_pow₀ hb1 (by unfold matrixLinearDef_192; positivity)
  have h_step_hyp_1764 : ConvexMeasureSitesNs (polynomialRingsDef_1212 l) (b ^ matrixLinearDef_192 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs) ((T⁻¹ * u * T).1 *ᵥ d.x) := by
    rw [hUx]; have := h_le_hyp_2576.suppCoeffDef hwb zero_le_one (pow_nonneg polynomial_rings_eq_lem_496 _); rwa [one_mul] at this
  have h_ne_hyp_382 : ConvexMeasureSitesNs (polynomialRingsDef_1212 l) (b ^ matrixLinearDef_192 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs) ((T⁻¹ * u * T).1 *ᵥ d.x - d.x) :=
    matrix_eq_lem_884 h_step_hyp_1764 (matrix_le_lem_50 hxb h_step_hyp_29220)
  have h_mem_hyp_120 : d.x ∈ lo L (-d.x) 0 := prime_norm_le_lem le_rfl (by simpa using matrix_linear_mem_lem_326 hx0)
  have h_eq_hyp_2634 : (T⁻¹ * u * T).1 *ᵥ d.x - d.x = (T⁻¹).1 *ᵥ (u.1 *ᵥ d.x - d.x) := by
    rw [mulVec_sub, h_eq_hyp_3174]; simp only [Units.val_mul, ← mulVec_mulVec, h_step_hyp_20156]
  have h_mem_hyp_1812 : (T⁻¹ * u * T).1 *ᵥ d.x - d.x ∈ V ⊓ lo L (-d.x) (-1) := by
    rw [h_eq_hyp_2634]
    refine h_step_hyp_63402 (-d.x) (-1) h_eq_hyp_516 _ (Submodule.mem_inf.2 ⟨V.sub_mem (matrix_linear_mem_of_submodule_lem_28 huV hxV) hxV, ?_⟩)
    have := h_step_hyp_57802 0 d.x h_mem_hyp_120; rwa [zero_sub] at this
  have h_lt_hyp_20 := h_step_hyp_49010 n L ℚ_[l] (polynomialRingsDef_1212 l) (b ^ matrixLinearDef_192 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs) (matrix_linear_le_lem_2136 h_step_hyp_7150 h_step_hyp_29220) V d.x (b ^ matrixLinearDef_192 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs) hZc
    (matrix_le_lem_50 hxb h_step_hyp_29220) hVs hxV (pow_nonneg polynomial_rings_eq_lem_496 _) le_rfl
  obtain ⟨ũ, h_step_hyp_18730, h_step_hyp_8256⟩ := h_lt_hyp_20.1 _ h_mem_hyp_1812 h_ne_hyp_382
  rw [matrix_linear_eq_lem_13984] at h_step_hyp_18730
  have h_step_hyp_38566 : b ≤ b ^ matrixLinearDef_1442 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs :=
    h_step_hyp_29220.trans (pow_le_pow_right₀ hb1 (by unfold matrixLinearDef_1442; exact Nat.le_add_left _ _))
  have h_le_hyp_8378 := (h_step_hyp_49010 n L ℚ_[l] (polynomialRingsDef_1212 l) (b ^ matrixLinearDef_1442 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs) (matrix_linear_le_lem_2136 h_step_hyp_7150 h_step_hyp_38566) V d.x (b ^ matrixLinearDef_1442 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs) hZc
    (matrix_le_lem_50 hxb h_step_hyp_38566) hVs hxV (pow_nonneg polynomial_rings_eq_lem_496 _) le_rfl).2
  obtain ⟨-, h_step_hyp_18940, h_step_hyp_30792, -, -, h_step_hyp_61942⟩ := h_le_hyp_8378 ũ h_step_hyp_18730
  obtain ⟨-, h_step_hyp_16100, -, -, -, -⟩ := h_le_hyp_8378 ũ⁻¹ h_step_hyp_30792
  have h_step_hyp_37652 : ũ = T⁻¹ * u * T := h_step_hyp_61942 _ _ hU (by rw [h_step_hyp_8256, add_sub_cancel])
  have h_step_hyp_31472 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) (b ^ matrixLinearDef_520 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs) (T⁻¹ * u * T).1 :=
    matrix_linear_eq_lem_5592 (by rw [← h_step_hyp_37652, matrixLinearDef_520, ← matrix_linear_eq_lem_13984]; exact h_step_hyp_18940) (one_le_pow₀ hb1)
  have hUU' : MatrixLinearNs2280 (polynomialRingsDef_1212 l) (b ^ matrixLinearDef_520 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs) (T⁻¹ * u * T)⁻¹.1 :=
    matrix_linear_eq_lem_5592 (by rw [← h_step_hyp_37652, matrixLinearDef_520, ← matrix_linear_eq_lem_13984]; exact h_step_hyp_16100) (one_le_pow₀ hb1)
  have hfin : b ^ matrixLinearDef_1278 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs ≤ (l : ℝ) ^ ((4 * (polynomialRingsDef_1176 + 2 * IsLogSumLePred8) + 2 * IsLogSumLePred8 + matrixLinearDef_1278 IsLogSumLePred8 polynomialRingsDef_1176 MatrixLinearFramesNs) * β) := by
    rw [← supp_coeff_le_of_mvpoly_poly_lem_80, ← pow_mul]
    exact pow_le_pow_right₀ prime_le_lem_74 (by nlinarith [Nat.zero_le ((4 * (polynomialRingsDef_1176 + 2 * IsLogSumLePred8) + 2 * IsLogSumLePred8) * β)])
  rw [heq]
  refine ⟨matrix_linear_eq_of_matrix_lem_192 ?_ hfin, matrix_linear_eq_of_matrix_lem_192 ?_ hfin⟩
  · rw [Units.val_mul, Units.val_mul]
    exact matrix_linear_prop_lem_2196 polynomial_rings_eq_lem_496 (matrix_linear_prop_lem_2196 polynomial_rings_eq_lem_496 h_step_hyp_31472 hV1) hm1
  · have hinv : ((T⁻¹ * u * T) * (T⁻¹ * u' * T) * m)⁻¹ = m⁻¹ * (T⁻¹ * u' * T)⁻¹ * (T⁻¹ * u * T)⁻¹ := by group
    rw [hinv, Units.val_mul, Units.val_mul]
    exact matrix_linear_prop_lem_1226 hb1 (le_of_eq (by unfold matrixLinearDef_1278; ring)) (matrix_linear_prop_lem_2196 polynomial_rings_eq_lem_496 (matrix_linear_prop_lem_2196 polynomial_rings_eq_lem_496 h_step_hyp_50500 hV1') hUU')

theorem matrix_linear_eq_lem_4514 : IsArtinGaloisMemPred62 := matrix_linear_eq_lem_9640 matrix_linear_eq_lem_6636 matrix_linear_eq_lem_12698 linear_recurrence_eq_lem_24

end PureShimura.CoreArithmeticNs2568
