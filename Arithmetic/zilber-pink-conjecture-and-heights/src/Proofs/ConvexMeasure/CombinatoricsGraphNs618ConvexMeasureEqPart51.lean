module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618PolynomialRingsExists
public import Proofs.CoreArithmetic.CoreArithmeticNs2462CoreArithmeticLe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Abs344
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNs2250
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618ConvexMeasureLe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodZmodLe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNs1050
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticLe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLtPart5
public import Proofs.ConvexMeasure.ConvexMeasureNs506ConvexMeasureLePart3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.ConvexMeasureConeNs10
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} {n : ℕ}

theorem convex_measure_eq_lem_5152 (hW : IsConvexMeasureIffPred8) {t lam e MatrixLinearNs1520 : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : ConvexMeasureNs2138.MeasurableStruct6 t lam e MatrixLinearNs1520 k i₀ n om) (i : ℕ) (μ : ℝ) (hμ : μ ∈ matrix_linear_eq_lem_80 p) :
    Cone.absDef_344 (ConvexMeasureNs2138.polynomial_rings_mem_lem_360 t lam e om n) (ConvexMeasureNs2138.absDef_26 t lam e om n) i μ =
      (ConvexMeasureNs2138.IsConvexMeasureLtPred8 t lam e om n + (1 / 2 : ℝ≥0) • Cone.IsPrimeZmodLtPred4 (n + 1) 1) i μ := by
  have hμ0 : 0 < μ := by rw [hW.1 p] at hμ; exact lt_trans one_pos hμ.1
  have hy := ConvexMeasureNs2138.convex_measure_prop_lem_416 h hμ0
  have hn : 1 ≤ n := by
    have h1 := h.prop_fld_2204
    have h2 : 0 < 1 / (2 * e) := by have := h.polynomial_rings_lt_lem_40; positivity
    have h3 : (0 : ℝ) ≤ i₀ := Nat.cast_nonneg _
    have : (1 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  apply NNReal.eq
  rcases i with _ | m
  · obtain ⟨-, -, h3, h4⟩ := ConvexMeasureNs2138.convex_measure_lt_lem_294 h hμ0 0
    simp only [Cone.absDef_344, Pi.add_apply, Pi.smul_apply, Cone.IsPrimeZmodLtPred4, smul_eq_mul, NNReal.coe_add,
      NNReal.coe_mul, h4 (Nat.zero_le _), (h3 hn).2.2.1, (Nat.succ_pos n), ↓reduceIte]
    simp [CoreArithmeticNs2462.absDef_274]
  · obtain ⟨-, -, h3, h4⟩ := ConvexMeasureNs2138.convex_measure_lt_lem_294 h hμ0 (m + 1)
    obtain ⟨-, -, h_eq_hyp_9622, -⟩ := ConvexMeasureNs2138.convex_measure_lt_lem_294 h hμ0 m
    rcases lt_trichotomy (m + 1) n with hlt | heq | hgt
    · have hm : m < n := by omega
      simp only [Cone.absDef_344, Pi.add_apply, Pi.smul_apply, Cone.IsPrimeZmodLtPred4, smul_eq_mul, NNReal.coe_add,
        NNReal.coe_mul, NNReal.coe_min, NNReal.coe_div, h4 hlt.le, (h_eq_hyp_9622 hm).2.2.2.2, (h3 hlt).2.2.1,
        (show m + 1 < n + 1 by omega), ↓reduceIte]
      simp [CoreArithmeticNs2462.absDef_274, CoreArithmeticNs2462.integrable_integral_eq_of_tendsto_lem]
    · have hm : m < n := by omega
      have hx := CoreArithmeticNs2462.core_arithmetic_eq_lem_13814 hy
      have hu : ConvexMeasureNs2138.IsConvexMeasureLtPred8 t lam e om n (m + 1) μ = 0 := by
        simp [ConvexMeasureNs2138.IsConvexMeasureLtPred8, ConvexMeasureNs2138.matrix_linear_le_lem_32, hμ0, heq]
      simp only [Cone.absDef_344, Pi.add_apply, Pi.smul_apply, Cone.IsPrimeZmodLtPred4, smul_eq_mul, NNReal.coe_add,
        NNReal.coe_mul, NNReal.coe_min, NNReal.coe_div, h4 heq.le, (h_eq_hyp_9622 hm).2.2.2.2, hu,
        (show m + 1 < n + 1 by omega), ↓reduceIte]
      have hx' : CoreArithmeticNs2462.absDef_274 e (ConvexMeasureNs2138.polynomial_rings_exists_lem_10 t μ) (ConvexMeasureNs2138.absDef_232 lam μ) (ConvexMeasureNs2138.coeff_eq_lem_8 om μ) n (m + 1) = 1 / 2 := by
        rw [heq]; exact hx
      simp only [CoreArithmeticNs2462.absDef_274, CoreArithmeticNs2462.integrable_integral_eq_of_tendsto_lem] at hx'
      convert hx' using 1 <;> norm_num
    · have ha : ConvexMeasureNs2138.polynomial_rings_mem_lem_360 t lam e om n (m + 1) μ = 0 := by
        simp [ConvexMeasureNs2138.polynomial_rings_mem_lem_360, ConvexMeasureNs2138.matrix_linear_le_lem_32, hμ0, show ¬ m + 1 ≤ n by omega]
      have hu : ConvexMeasureNs2138.IsConvexMeasureLtPred8 t lam e om n (m + 1) μ = 0 := by
        simp [ConvexMeasureNs2138.IsConvexMeasureLtPred8, ConvexMeasureNs2138.matrix_linear_le_lem_32, hμ0, show ¬ m + 1 < n by omega]
      simp [Cone.absDef_344, Cone.IsPrimeZmodLtPred4, ha, hu, show ¬ m + 1 < n + 1 by omega]

theorem convex_measure_eq_lem_3614 (hW : IsConvexMeasureIffPred8) {t lam e MatrixLinearNs1520 : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : ConvexMeasureNs2138.MeasurableStruct6 t lam e MatrixLinearNs1520 k i₀ n om) (i : ℕ) (μ : ℝ) (hμ : μ ∈ matrix_linear_eq_lem_80 p) :
    Cone.primeDef_194 (ConvexMeasureNs2138.polynomial_rings_mem_lem_360 t lam e om n) (ConvexMeasureNs2138.absDef_26 t lam e om n) i μ =
      (ConvexMeasureNs2138.IsConvexMeasureLtPred34 t lam e om n + (1 / 2 : ℝ≥0) • Cone.IsPrimeZmodLtPred4 n 1) i μ := by
  have hμ0 : 0 < μ := by rw [hW.1 p] at hμ; exact lt_trans one_pos hμ.1
  apply NNReal.eq
  rcases lt_or_ge i n with hlt | IsSumExistsPred28
  · obtain ⟨-, -, h3, -⟩ := ConvexMeasureNs2138.convex_measure_lt_lem_294 h hμ0 i
    obtain ⟨-, -, -, h4⟩ := ConvexMeasureNs2138.convex_measure_lt_lem_294 h hμ0 (i + 1)
    simp only [Cone.primeDef_194, Pi.add_apply, Pi.smul_apply, Cone.IsPrimeZmodLtPred4, smul_eq_mul, NNReal.coe_add,
      NNReal.coe_mul, NNReal.coe_max, NNReal.coe_div, h4 (by omega), (h3 hlt).2.2.2.2, (h3 hlt).2.2.2.1,
      hlt, ↓reduceIte]
    simp [CoreArithmeticNs2462.IsConvexMeasureEqPred134, CoreArithmeticNs2462.integrable_integral_eq_of_tendsto_lem]
  · have ha : ConvexMeasureNs2138.polynomial_rings_mem_lem_360 t lam e om n (i + 1) μ = 0 := by
      simp [ConvexMeasureNs2138.polynomial_rings_mem_lem_360, ConvexMeasureNs2138.matrix_linear_le_lem_32, hμ0, show ¬ i + 1 ≤ n by omega]
    have hc : ConvexMeasureNs2138.absDef_26 t lam e om n i μ = 0 := by
      simp [ConvexMeasureNs2138.absDef_26, ConvexMeasureNs2138.matrix_linear_le_lem_32, hμ0, show ¬ i < n by omega]
    have hu : ConvexMeasureNs2138.IsConvexMeasureLtPred34 t lam e om n i μ = 0 := by
      simp [ConvexMeasureNs2138.IsConvexMeasureLtPred34, ConvexMeasureNs2138.matrix_linear_le_lem_32, hμ0, show ¬ i < n by omega]
    simp [Cone.primeDef_194, Cone.IsPrimeZmodLtPred4, ha, hc, hu, show ¬ i < n by omega]

theorem convex_measure_eq_lem_3014 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) : ConvexMeasureNs1910 (n + 1) a :=
  ⟨ha.1, ha.2.1, ha.2.2.1, fun m hm => ha.2.2.2 m (by omega)⟩

theorem convex_measure_eq_lem_5382 {m : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 m a) (t : ℝ≥0) : ConvexMeasureNs1910 m (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun i => (hm i).const_smul t, ⟨t * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; gcongr; exact hB i μ
  · simp only [Pi.smul_apply, smul_eq_mul]; gcongr; exact hanti i μ
  · simp [hz i hi]

theorem convex_measure_lt_of_measurable_lem {m j : ℕ} (hj : j ≤ m) : ConvexMeasureNs1910 m (Cone.IsPrimeZmodLtPred4 j 1) := by
  refine ⟨fun i => ?_, ⟨1, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Cone.IsPrimeZmodLtPred4]; split_ifs <;> exact measurable_const
  · simp only [Cone.IsPrimeZmodLtPred4]; split_ifs <;> simp
  · simp only [Cone.IsPrimeZmodLtPred4]; split_ifs with h1 h2 <;> simp; omega
  · simp [Cone.IsPrimeZmodLtPred4, show ¬ i < j by omega]

theorem convex_measure_le_lem_184 (hW : IsConvexMeasureIffPred8) {t lam e MatrixLinearNs1520 : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : ConvexMeasureNs2138.MeasurableStruct6 t lam e MatrixLinearNs1520 k i₀ n om) (m : ℕ) (μ : ℝ) (hμ : μ ∈ matrix_linear_eq_lem_80 p) :
    ConvexMeasureNs2138.IsConvexMeasureLtPred34 t lam e om n m μ ≤ ConvexMeasureNs2138.IsConvexMeasureLtPred8 t lam e om n m μ ∧
      ConvexMeasureNs2138.IsConvexMeasureLtPred8 t lam e om n (m + 1) μ ≤ ConvexMeasureNs2138.IsConvexMeasureLtPred34 t lam e om n m μ := by
  have hμ0 : 0 < μ := by rw [hW.1 p] at hμ; exact lt_trans one_pos hμ.1
  have hy := ConvexMeasureNs2138.convex_measure_prop_lem_416 h hμ0
  rcases lt_or_ge m n with hm | hm
  · obtain ⟨-, -, h3, -⟩ := ConvexMeasureNs2138.convex_measure_lt_lem_294 h hμ0 m
    have hpi := CoreArithmeticNs2462.core_arithmetic_le_lem_4976 hy m hm
    refine ⟨?_, ?_⟩
    · rw [← NNReal.coe_le_coe, (h3 hm).2.2.1, (h3 hm).2.2.2.1]; linarith [hpi.2.2.1]
    · rcases lt_or_ge (m + 1) n with hm' | hm'
      · obtain ⟨-, -, h_eq_hyp_9622, -⟩ := ConvexMeasureNs2138.convex_measure_lt_lem_294 h hμ0 (m + 1)
        rw [← NNReal.coe_le_coe, (h_eq_hyp_9622 hm').2.2.1, (h3 hm).2.2.2.1]; linarith [hpi.2.2.2]
      · have hu : ConvexMeasureNs2138.IsConvexMeasureLtPred8 t lam e om n (m + 1) μ = 0 := by
          simp [ConvexMeasureNs2138.IsConvexMeasureLtPred8, ConvexMeasureNs2138.matrix_linear_le_lem_32, hμ0, show ¬ m + 1 < n by omega]
        rw [hu]; simp
  · have hu : ∀ j, n ≤ j → ConvexMeasureNs2138.IsConvexMeasureLtPred8 t lam e om n j μ = 0 := fun j hj => by
      simp [ConvexMeasureNs2138.IsConvexMeasureLtPred8, ConvexMeasureNs2138.matrix_linear_le_lem_32, hμ0, show ¬ j < n by omega]
    have core_arithmetic_eq_lem_15176 : ConvexMeasureNs2138.IsConvexMeasureLtPred34 t lam e om n m μ = 0 := by
      simp [ConvexMeasureNs2138.IsConvexMeasureLtPred34, ConvexMeasureNs2138.matrix_linear_le_lem_32, hμ0, show ¬ m < n by omega]
    rw [hu m hm, hu (m + 1) (by omega), core_arithmetic_eq_lem_15176]; exact ⟨le_rfl, le_rfl⟩

theorem prime_zmod_eq_lem_16 [Fact p.Prime] {W : primeZmodDef_40 p} (x y : W.M.F) : CoreArithmeticNs176.mid x y = (1 / 2 : ℝ≥0) • (x ⊞₂ y) := by
  simp only [box, smul_smul]
  norm_num

open ConvexMeasureNs2138 in
theorem convex_measure_prop_of_prime_zmod_lem_32 [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) (hW : IsConvexMeasureIffPred8) {t lam e MatrixLinearNs1520 : ℝ}
    {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} (h : MeasurableStruct6 t lam e MatrixLinearNs1520 k i₀ n om) {v : ℤ} {h_step_hyp_41600 h_zmod_hyp_8 : towerBound → ZMod (p ^ n)}
    (h_step_hyp_59994 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 h_step_hyp_41600 h_zmod_hyp_8)) {ρ : Type} [Fintype ρ] [DecidableEq ρ] {E₁ E₂ : towerBound → ZMod (p ^ (n + 1))}
    {R R' : towerBound → ρ} (hu : MatrixLinearNs1134 fun o => (E₁ o, E₂ o, R o, R' o))
    (zmod_eq_fld_2 : ∀ o, (((E₁ o).val : ℕ) : ZMod (p ^ n)) = h_step_hyp_41600 o + (v : ZMod (p ^ n)) * h_zmod_hyp_8 o)
    (zmod_eq_fld : ∀ o, (((E₂ o).val : ℕ) : ZMod (p ^ n)) = h_zmod_hyp_8 o) :
    CoreArithmeticNs176.mid ((primeZmodDef_20 S (n + 1) (polynomial_rings_mem_lem_360 t lam e om n) E₁ ⊞₂ primeZmodDef_20 S (n + 1) (absDef_26 t lam e om n) E₂) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W R)
        ((primeZmodDef_20 S (n + 1) (polynomial_rings_mem_lem_360 t lam e om n) (fun o => E₁ o + (p : ZMod (p ^ (n + 1))) * E₂ o) ⊞₂
          primeZmodDef_20 S (n + 1) (absDef_26 t lam e om n) E₂) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W R') =
      Cone.zmodDef_164 S n (IsConvexMeasureLtPred8 t lam e om n) (IsConvexMeasureLtPred34 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8 ((v : ZMod p) : OnePoint (ZMod p)) ⊞₂
        (1 / 2 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 W (fun o => (E₁ o, h_zmod_hyp_8 o, R o, R' o)) := by
  classical
  obtain ⟨hX, hY, hc, ha⟩ := convex_measure_prop_lem_820 h
  have hn : n ≠ 0 := by
    have h1 := h.prop_fld_2204
    have h2 : 0 < 1 / (2 * e) := by have := h.polynomial_rings_lt_lem_40; positivity
    have h3 : (0 : ℝ) ≤ i₀ := Nat.cast_nonneg _
    have : (1 : ℝ) ≤ n := by linarith
    have : 1 ≤ n := by exact_mod_cast this
    omega
  have h_lt_hyp_562 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ (mvpoly_poly_eq_lem_28 E₂ (mvpoly_poly_eq_lem_28 R R'))) := hu
  obtain ⟨h_step_hyp_23638, h_prod_mem_hyp_4, hi1⟩ := convex_measure_iff_lem_102.1 h_lt_hyp_562
  obtain ⟨h_step_hyp_29610, h_eq_hyp_1778, norm_le_lem_352⟩ := convex_measure_iff_lem_102.1 h_prod_mem_hyp_4
  obtain ⟨hR, hR', h_step_hyp_55344⟩ := convex_measure_iff_lem_102.1 h_eq_hyp_1778
  have h_step_hyp_10342 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 E₁ E₂) (mvpoly_poly_eq_lem_28 R R')) := by
    have := h_lt_hyp_562.comp (convex_measure_eq_lem_4216 (Equiv.prodAssoc _ _ _).symm)
    convert this using 1
    funext ω; rfl
  obtain ⟨h_step_hyp_44968, -, h_step_hyp_10678⟩ := convex_measure_iff_lem_102.1 h_step_hyp_10342
  have hi12 : Indep E₁ E₂ := (convex_measure_iff_lem_102.1 h_step_hyp_44968).2.2
  obtain ⟨h_step_hyp_30186, h_step_hyp_44758⟩ := ConvexMeasureNs506.shift (f := fun o => (p : ZMod (p ^ (n + 1))) * E₂ o) h_step_hyp_23638 hi12
    (fun ω ω' hω => by simp only [hω])
  have hF : MatrixLinearNs1134 fun ω (α : Fin 2) => (![E₁, E₂] α) ω := by
    have := h_step_hyp_44968.comp (convex_measure_eq_lem_4216 (finTwoArrowEquiv (ZMod (p ^ (n + 1)))).symm)
    convert this using 1
    funext ω α
    fin_cases α <;> rfl
  obtain ⟨ℒ, h_step_hyp_57356, hmem, hN, -⟩ := S.convex_measure_eq_zero_of_zmod_lem_32 (E := ![E₁, E₂]) hF
  have h_step_hyp_56540 : IsConvexMeasureEqPred184 (fun ω (α : Fin 2) => (![E₁, E₂] α) ω) (mvpoly_poly_eq_lem_28 E₁ E₂) := by
    intro ω ω' hω
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at hω
    funext α
    fin_cases α <;> simp [hω.1, hω.2]
  have h_ne_zero_hyp_354 : ∀ x ∈ ℒ, ConvexMeasureConeNs14 x ∧ ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E₁ E₂) x := fun x hx => ⟨(hN x hx).1, (hN x hx).2.mono h_step_hyp_56540⟩
  have m1 : ∀ s, ConvexMeasureNs1910 (n + 1) s → primeZmodDef_20 S (n + 1) s E₁ ∈ ℒ := fun s hs => hmem 0 _ (Cone.abs_mem_lem_258 S hs)
  have log_sum_prod_exists_lem : ∀ s, ConvexMeasureNs1910 (n + 1) s → primeZmodDef_20 S (n + 1) s E₂ ∈ ℒ := fun s hs => hmem 1 _ (Cone.abs_mem_lem_258 S hs)
  have hf1 : IsConvexMeasureEqPred184 E₁ (mvpoly_poly_eq_lem_28 E₁ E₂) := fun ω ω' hω => (Prod.mk.injEq _ _ _ _ ▸ hω).1
  have hf2 : IsConvexMeasureEqPred184 E₂ (mvpoly_poly_eq_lem_28 E₁ E₂) := fun ω ω' hω => (Prod.mk.injEq _ _ _ _ ▸ hω).2
  have hfp : IsConvexMeasureEqPred184 (fun o => E₁ o + (p : ZMod (p ^ (n + 1))) * E₂ o) (mvpoly_poly_eq_lem_28 E₁ E₂) :=
    fun ω ω' hω => by
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at hω
      simp only [hω.1, hω.2]
  have hfR : IsConvexMeasureEqPred184 R (mvpoly_poly_eq_lem_28 R R') := fun ω ω' hω => (Prod.mk.injEq _ _ _ _ ▸ hω).1
  have h_step_hyp_43886 : IsConvexMeasureEqPred184 R' (mvpoly_poly_eq_lem_28 R R') := fun ω ω' hω => (Prod.mk.injEq _ _ _ _ ▸ hω).2
  have hc1 := convex_measure_eq_lem_3014 hc
  have hX1 := convex_measure_eq_lem_3014 hX
  have h_le_hyp_11368 := convex_measure_eq_lem_3014 hY
  have hB1 : ConvexMeasureNs1910 (n + 1) (Cone.IsPrimeZmodLtPred4 (n + 1) 1) :=
    convex_measure_lt_of_measurable_lem le_rfl
  have val_fld_2436 : ConvexMeasureNs1910 (n + 1) (Cone.IsPrimeZmodLtPred4 n 1) :=
    convex_measure_lt_of_measurable_lem n.le_succ
  set a := polynomial_rings_mem_lem_360 t lam e om n with h_step_hyp_7092
  set c := absDef_26 t lam e om n with h_step_hyp_13634
  set h_zmod_hyp_4 : towerBound → ZMod (p ^ (n + 1)) := fun o => E₁ o + (p : ZMod (p ^ (n + 1))) * E₂ o with h_step_hyp_8080
  set A := primeZmodDef_20 S (n + 1) a E₁ with h_step_hyp_56000
  set C := primeZmodDef_20 S (n + 1) c E₂ with h_step_hyp_20810
  set A' := primeZmodDef_20 S (n + 1) a h_zmod_hyp_4 with h_step_hyp_29980
  have cont_mem_lem_4 := (S.abs_prop_lem_10 h_step_hyp_23638).2 _ (Cone.abs_mem_lem_258 S (E := E₁) ha)
  have polynomialRingsDef_228 := (S.abs_prop_lem_10 h_step_hyp_29610).2 _ (Cone.abs_mem_lem_258 S (E := E₂) hc1)
  have h_step_hyp_17902 := (S.abs_prop_lem_10 h_step_hyp_30186).2 _ (Cone.abs_mem_lem_258 S (E := h_zmod_hyp_4) ha)
  have h_step_hyp_18502 := Cone.zmod_eq_lem_454 S ha hc h_step_hyp_44968 1 1
  have h_coeff_eq_hyp_48 : (fun ω => ((1 : (ZMod (p ^ (n + 1)))ˣ) : ZMod (p ^ (n + 1))) * E₁ ω +
      (p : ZMod (p ^ (n + 1))) * ((1 : (ZMod (p ^ (n + 1)))ˣ) : ZMod (p ^ (n + 1))) * E₂ ω) = h_zmod_hyp_4 := by
    funext ω; simp [h_step_hyp_8080]
  rw [h_coeff_eq_hyp_48] at h_step_hyp_18502
  set X := A ⊞₂ C with h_step_hyp_37742
  set X' := A' ⊞₂ C with h_step_hyp_55192
  have h_step_hyp_15192 : primeZmodDef_20 S (n + 1) (Cone.absDef_344 a c) E₁ =
      primeZmodDef_20 S (n + 1) (IsConvexMeasureLtPred8 t lam e om n) E₁ ⊞₂ (1 / 2 : ℝ≥0) • primeZmodDef_20 S (n + 1) (Cone.IsPrimeZmodLtPred4 (n + 1) 1) E₁ := by
    rw [Cone.convex_measure_eq_lem_4094 S (fun i μ hμ => convex_measure_eq_lem_5152 hW h i μ hμ), Cone.convex_measure_eq_lem_6886 S hX1 (convex_measure_eq_lem_5382 hB1 _) h_step_hyp_23638,
      Cone.artin_galois_mem_lem_746 S hB1 _ h_step_hyp_23638]
  have h_step_hyp_33864 : primeZmodDef_20 S (n + 1) (Cone.primeDef_194 a c) E₂ =
      primeZmodDef_20 S (n + 1) (IsConvexMeasureLtPred34 t lam e om n) E₂ ⊞₂ (1 / 2 : ℝ≥0) • primeZmodDef_20 S (n + 1) (Cone.IsPrimeZmodLtPred4 n 1) E₂ := by
    rw [Cone.convex_measure_eq_lem_4094 S (fun i μ hμ => convex_measure_eq_lem_3614 hW h i μ hμ), Cone.convex_measure_eq_lem_6886 S h_le_hyp_11368 (convex_measure_eq_lem_5382 val_fld_2436 _) h_step_hyp_29610,
      Cone.artin_galois_mem_lem_746 S val_fld_2436 _ h_step_hyp_29610]
  set complexAnalyticDef_64 := primeZmodDef_20 S (n + 1) (IsConvexMeasureLtPred8 t lam e om n) E₁ with h_step_hyp_51686
  set CoreArithmeticStruct98 := primeZmodDef_20 S (n + 1) (IsConvexMeasureLtPred34 t lam e om n) E₂ with h_step_hyp_46176
  set B₁ := primeZmodDef_20 S (n + 1) (Cone.IsPrimeZmodLtPred4 (n + 1) 1) E₁ with h_step_hyp_33204
  set B₂ := primeZmodDef_20 S (n + 1) (Cone.IsPrimeZmodLtPred4 n 1) E₂ with h_step_hyp_52780
  have h_eq_hyp_1748 := m1 _ hX1
  have h_eq_hyp_704 := log_sum_prod_exists_lem _ h_le_hyp_11368
  have h_eq_hyp_7610 := h_step_hyp_57356.smul (1 / 2) _ (m1 _ hB1)
  have h_eq_hyp_2218 := h_step_hyp_57356.smul (1 / 2) _ (log_sum_prod_exists_lem _ val_fld_2436)
  have h_mem_hyp_2804 : (complexAnalyticDef_64 ⊞₂ (1 / 2 : ℝ≥0) • B₁) ⊞₂ (CoreArithmeticStruct98 ⊞₂ (1 / 2 : ℝ≥0) • B₂) ∈ ℒ :=
    h_step_hyp_57356.box _ (h_step_hyp_57356.box _ h_eq_hyp_1748 _ h_eq_hyp_7610) _ (h_step_hyp_57356.box _ h_eq_hyp_704 _ h_eq_hyp_2218)
  have matrix_linear_mem_lem_822 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 R R') (IsMvpolyPolyIdealEqZeroPred12 W R) := (convex_measure_eq_lem_6708 hR.1).mono hfR
  have h_step_hyp_5174 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 R R') (IsMvpolyPolyIdealEqZeroPred12 W R') := (convex_measure_eq_lem_6708 hR'.1).mono h_step_hyp_43886
  have h_eq_hyp_100 := fun {Γ : Type} (Z : towerBound → Γ) => (closed_abs_eq_lem_2 (X := W.M.F) Z).1
  have prop_fld_2348 : ConvexMeasureConeNs14 X := (convex_measure_eq_lem_350 hi12 cont_mem_lem_4.1 cont_mem_lem_4.2 polynomialRingsDef_228.2).2 polynomialRingsDef_228.1
  have h_eq_hyp_3230 : ConvexMeasureConeNs14 X' := (convex_measure_eq_lem_350 h_step_hyp_44758 h_step_hyp_17902.1 h_step_hyp_17902.2 polynomialRingsDef_228.2).2 polynomialRingsDef_228.1
  have combinatorics_graph_mem_lem_228 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E₁ E₂) X := (h_eq_hyp_100 _).box _ (cont_mem_lem_4.2.mono hf1) _ (polynomialRingsDef_228.2.mono hf2)
  have h_step_hyp_58412 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E₁ E₂) X' := (h_eq_hyp_100 _).box _ (h_step_hyp_17902.2.mono hfp) _ (polynomialRingsDef_228.2.mono hf2)
  have h_step_hyp_50316 : ConvexMeasureConeNs14 (X ⊞₂ X') := by
    have e2 : X ⊞₂ X' = (2 : ℝ≥0) • CoreArithmeticNs176.mid X X' := rfl
    rw [e2, h_step_hyp_18502, h_step_hyp_15192, h_step_hyp_33864]
    exact (hN _ h_mem_hyp_2804).1.smul 2
  have core_arithmetic_eq_of_matrix_lem_356 := (convex_measure_eq_lem_7626 h_step_hyp_10678 prop_fld_2348 h_eq_hyp_3230 h_step_hyp_50316 combinatorics_graph_mem_lem_228 h_step_hyp_58412 matrix_linear_mem_lem_822 h_step_hyp_5174).2.2
  have hL : CoreArithmeticNs176.mid ((primeZmodDef_20 S (n + 1) (polynomial_rings_mem_lem_360 t lam e om n) E₁ ⊞₂ primeZmodDef_20 S (n + 1) (absDef_26 t lam e om n) E₂) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W R)
      ((primeZmodDef_20 S (n + 1) (polynomial_rings_mem_lem_360 t lam e om n) (fun o => E₁ o + (p : ZMod (p ^ (n + 1))) * E₂ o) ⊞₂
        primeZmodDef_20 S (n + 1) (absDef_26 t lam e om n) E₂) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W R') =
      ((complexAnalyticDef_64 ⊞₂ (1 / 2 : ℝ≥0) • B₁) ⊞₂ (CoreArithmeticStruct98 ⊞₂ (1 / 2 : ℝ≥0) • B₂)) ⊞₂
        ((1 / 2 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 W R ⊞₂ (1 / 2 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 W R') := by
    show CoreArithmeticNs176.mid (X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W R) (X' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W R') = _
    rw [prime_zmod_eq_lem_16, core_arithmetic_eq_of_matrix_lem_356, convex_measure_eq_lem_5054, ← prime_zmod_eq_lem_16, h_step_hyp_18502, h_step_hyp_15192, h_step_hyp_33864, convex_measure_eq_lem_5054]
  have h_step_hyp_62280 : zmodZmodDef p n ∘ E₁ = fun o => h_step_hyp_41600 o + (v : ZMod (p ^ n)) * h_zmod_hyp_8 o := funext zmod_eq_fld_2
  have h_step_hyp_54934 : zmodZmodDef p n ∘ E₂ = h_zmod_hyp_8 := funext zmod_eq_fld
  have h_step_hyp_42074 : zmodZmodDef p (n + 1) ∘ E₁ = E₁ := by funext o; simp [zmodZmodDef]
  have h_step_hyp_8112 : primeZmodDef_20 S n (IsConvexMeasureLtPred8 t lam e om n) (fun o => h_step_hyp_41600 o + (v : ZMod (p ^ n)) * h_zmod_hyp_8 o) = complexAnalyticDef_64 := by
    rw [← h_step_hyp_62280, h_step_hyp_51686, (Cone.convex_measure_eq_lem_5850 S hX n.le_succ h_step_hyp_23638).2]
  have h_step_hyp_35984 : primeZmodDef_20 S n (IsConvexMeasureLtPred34 t lam e om n) h_zmod_hyp_8 = CoreArithmeticStruct98 := by
    rw [← h_step_hyp_54934, h_step_hyp_46176, (Cone.convex_measure_eq_lem_5850 S hY n.le_succ h_step_hyp_29610).2]
  have h_mem_hyp_3332 : IsMvpolyPolyIdealEqZeroPred12 W E₁ = B₁ := by rw [h_step_hyp_33204, Cone.convex_measure_eq_lem_1766 S hW le_rfl h_step_hyp_23638, h_step_hyp_42074]
  have h_step_hyp_55628 : IsMvpolyPolyIdealEqZeroPred12 W h_zmod_hyp_8 = B₂ := by rw [h_step_hyp_52780, Cone.convex_measure_eq_lem_1766 S hW n.le_succ h_step_hyp_29610, h_step_hyp_54934]
  have hframe : Cone.ConvexMeasureNs2250 h_step_hyp_41600 h_zmod_hyp_8 ((v : ZMod p) : OnePoint (ZMod p))
      (fun o => h_step_hyp_41600 o + (v : ZMod (p ^ n)) * h_zmod_hyp_8 o) h_zmod_hyp_8 := by
    refine ⟨!![1, (v : ZMod (p ^ n)); 0, 1], by simp, ?_, ?_, 1, fun ω => ?_⟩
    · funext ω; simp [matrix_linear_prop_of_mvpoly_poly_lem_16, Fin.sum_univ_two]
    · funext ω; simp [matrix_linear_prop_of_mvpoly_poly_lem_16, Fin.sum_univ_two]
    · have hd : p ∣ p ^ n := dvd_pow_self p hn
      simp only [zmodZmodDef_58, pow_zero, Nat.div_one]
      simp only [absZmodDef_14, Units.val_one, one_mul]
      rw [← ZMod.cast_eq_val, ← ZMod.cast_eq_val, ZMod.cast_add hd, ZMod.cast_add hd, ZMod.cast_mul hd,
        ZMod.cast_mul hd, ZMod.cast_intCast hd, ZMod.cast_natCast hd, ZMod.natCast_zmod_val]
  have h_step_hyp_45128 : Cone.zmodDef_164 S n (IsConvexMeasureLtPred8 t lam e om n) (IsConvexMeasureLtPred34 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8 ((v : ZMod p) : OnePoint (ZMod p)) =
      complexAnalyticDef_64 ⊞₂ CoreArithmeticStruct98 := by
    rw [Cone.convex_measure_eq_of_zmod_lem_466 S hX hY (fun m μ hμ => convex_measure_le_lem_184 hW h m μ hμ) h_step_hyp_59994 hframe, h_step_hyp_8112, h_step_hyp_35984]
  have h_step_hyp_4608 : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 h_zmod_hyp_8 (mvpoly_poly_eq_lem_28 R R')) (mvpoly_poly_eq_lem_28 E₂ (mvpoly_poly_eq_lem_28 R R')) := fun ω ω' hω => by
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at hω ⊢
    refine ⟨?_, hω.2⟩
    rw [← zmod_eq_fld, ← zmod_eq_fld, hω.1]
  have h_step_hyp_3272 : Indep E₁ (mvpoly_poly_eq_lem_28 h_zmod_hyp_8 (mvpoly_poly_eq_lem_28 R R')) := hi1.mono (fun ω ω' h => h) h_step_hyp_4608
  have h_step_hyp_18294 : Indep h_zmod_hyp_8 (mvpoly_poly_eq_lem_28 R R') :=
    norm_le_lem_352.mono (fun ω ω' hω => by rw [← zmod_eq_fld, ← zmod_eq_fld, hω]) (fun ω ω' h => h)
  have val_fld_4034 : IsMvpolyPolyIdealEqZeroPred12 W (fun o => (E₁ o, h_zmod_hyp_8 o, R o, R' o)) = B₁ ⊞₂ (B₂ ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 W R ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W R')) := by
    rw [show (fun o => (E₁ o, h_zmod_hyp_8 o, R o, R' o)) = mvpoly_poly_eq_lem_28 E₁ (mvpoly_poly_eq_lem_28 h_zmod_hyp_8 (mvpoly_poly_eq_lem_28 R R')) from rfl,
      (convex_measure_eq_zero_lem_1022 h_step_hyp_3272).1, (convex_measure_eq_zero_lem_1022 h_step_hyp_18294).1, (convex_measure_eq_zero_lem_1022 h_step_hyp_55344).1, h_mem_hyp_3332, h_step_hyp_55628]
  have h_step_hyp_19448 : ConvexMeasureConeNs2 E₁ ((1 / 2 : ℝ≥0) • B₁) :=
    (h_eq_hyp_100 _).smul _ _ ((S.abs_prop_lem_10 h_step_hyp_23638).2 _ (Cone.abs_mem_lem_258 S (E := E₁) hB1)).2
  have h_step_hyp_16248 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E₂ (mvpoly_poly_eq_lem_28 R R')) ((1 / 2 : ℝ≥0) • B₂) :=
    ((h_eq_hyp_100 _).smul _ _ ((S.abs_prop_lem_10 h_step_hyp_29610).2 _ (Cone.abs_mem_lem_258 S (E := E₂) val_fld_2436)).2 : ConvexMeasureConeNs2 E₂ _).mono
      (fun ω ω' hω => (Prod.mk.injEq _ _ _ _ ▸ hω).1)
  set G := (1 / 2 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 W R ⊞₂ (1 / 2 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 W R' with h_step_hyp_34592
  have h_step_hyp_22592 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 R R') G := (h_eq_hyp_100 _).box _ ((h_eq_hyp_100 _).smul _ _ matrix_linear_mem_lem_822) _ ((h_eq_hyp_100 _).smul _ _ h_step_hyp_5174)
  have h_step_hyp_15408 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E₂ (mvpoly_poly_eq_lem_28 R R')) G := h_step_hyp_22592.mono (fun ω ω' hω => (Prod.mk.injEq _ _ _ _ ▸ hω).2)
  have h_le_hyp_13582 := (convex_measure_eq_lem_3186 hi1 (hN _ h_eq_hyp_7610).1 h_step_hyp_19448 h_step_hyp_16248 h_step_hyp_15408).2
  have h_computable_hyp_56 : (1 / 2 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 W (fun o => (E₁ o, h_zmod_hyp_8 o, R o, R' o)) =
      ((1 / 2 : ℝ≥0) • B₁ ⊞₂ (1 / 2 : ℝ≥0) • B₂) ⊞₂ G := by
    rw [val_fld_4034, convex_measure_eq_lem_5054, convex_measure_eq_lem_5054, convex_measure_eq_lem_5054, h_le_hyp_13582]
  have hcomm := h_step_hyp_57356.convex_measure_eq_lem_4540 h_eq_hyp_1748 h_eq_hyp_7610 h_eq_hyp_704 h_eq_hyp_2218
  have mU : complexAnalyticDef_64 ⊞₂ CoreArithmeticStruct98 ∈ ℒ := h_step_hyp_57356.box _ h_eq_hyp_1748 _ h_eq_hyp_704
  have matrix_linear_iff_lem_784 : (1 / 2 : ℝ≥0) • B₁ ⊞₂ (1 / 2 : ℝ≥0) • B₂ ∈ ℒ := h_step_hyp_57356.box _ h_eq_hyp_7610 _ h_eq_hyp_2218
  have hfin := (convex_measure_eq_lem_7626 h_step_hyp_10678 (h_ne_zero_hyp_354 _ mU).1 (h_ne_zero_hyp_354 _ matrix_linear_iff_lem_784).1 (h_ne_zero_hyp_354 _ (h_step_hyp_57356.box _ mU _ matrix_linear_iff_lem_784)).1 (h_ne_zero_hyp_354 _ mU).2
    (h_ne_zero_hyp_354 _ matrix_linear_iff_lem_784).2 (h_eq_hyp_100 _).zero h_step_hyp_22592).2.2
  rw [convex_measure_eq_lem_2852, convex_measure_eq_lem_2438] at hfin
  rw [hL, hcomm, h_step_hyp_45128, h_computable_hyp_56, hfin]


end AnalyticZeroFree.ConvexMeasureConeNs10
