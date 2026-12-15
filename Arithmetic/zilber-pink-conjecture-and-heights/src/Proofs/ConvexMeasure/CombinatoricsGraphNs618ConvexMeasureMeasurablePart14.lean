module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart47
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogExpSqrt
public import Proofs.ArtinGalois.CombinatoricsGraphNs618FamilyConvexMeasureNs2052
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixMatrixEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field AnalyticZeroFree


variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ConvexMeasureNs490

open Classical in
theorem convex_measure_prop_of_measurable_prime_lem (w : CombinatoricsGraphNs232 L) {P : Nat.Primes} (hP : P ∈ w.IsMultiplicativeSpectrumPoint) (h_step_hyp_8564 : 7 ≤ (P : ℕ)) {l : ℝ} (polynomial_rings_mem_of_mvpoly_poly_lem_170 : 2 ≤ l)
    {U : ℝ → ℝ≥0} (h_step_hyp_16730 : Measurable U) (val_fld_4958 : ∀ μ, U μ ≤ 1) {f g : ℝ → ℝ≥0} (hfm : Measurable f)
    (hgm : Measurable g) (h_step_hyp_44570 : ∀ μ, (f μ : ℝ) ≤ 3) (hg3 : ∀ μ, (g μ : ℝ) ≤ 3)
    (h_mem_hyp_2010 : ∀ e₁ e₂ : towerBound → ZMod (P : ℕ), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 e₁ e₂) →
      IsConvexMeasureExistsPred82 (P : ℕ) (fun i => ((convexMeasureDef_106 i : ℕ) : ℤ))
               (fun v => l.toNNReal • w.combinatoricsGraphDef_32.zmod_eq_of_measurable_lem_2 P U fun ω => e₁ ω + ((convexMeasureDef_106 v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
        l.toNNReal • (w.combinatoricsGraphDef_32.zmod_eq_of_measurable_lem_2 P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.combinatoricsGraphDef_32.zmod_eq_of_measurable_lem_2 P g (fun ω => e₁ ω + 2 * e₂ ω)))
    {E₆ E' : towerBound → ZMod ((P : ℕ) ^ 1)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₆ E')) {y : Fin 3 → w.W.M.F} {d : Fin 3 → ℝ}
    (hy : ∀ v, dist (w.zmodZmodDef P (y v)) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P 1 (fun (_ : Unit) => convexMeasureDef_644 U)
      (fun (_ : Unit) ω => E₆ ω - ((6 - convexMeasureDef_106 v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E' ω)) ≤ d v)
    {IsPolynomialRingsLtPred96 : w.W.M.F} {δ : ℝ}
    (hF : ∀ nd : Fin 3 → OnePoint (PrimeZmodPrimeStruct P), Function.Injective nd →
      (∀ v, IsMatrixMatrixEqPred14 (w.ι P hP) ((MatrixLinearNs1712.IsMatrixDetCoprimeNeZeroPred (convexMeasureDef_106 v)).map (Int.cast : ℤ → 𝓞 L)) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd v)) = 0) →
      ∀ s : OnePoint (PrimeZmodPrimeStruct P), s ∉ Set.range nd →
      (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s).1 * ((((6, 1) : ℤ × ℤ).2 : ℤ) : PrimeZmodPrimeStruct P) = (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s).2 * ((((6, 1) : ℤ × ℤ).1 : ℤ) : PrimeZmodPrimeStruct P) →
      ∀ z : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F,
        dist (w.zmodZmodDef P IsPolynomialRingsLtPred96) (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z s) ≤
          ∑ v, dist (w.zmodZmodDef P (l.toNNReal • y v)) (z (nd v)) + 2 * ((3 : ℕ) : ℝ) + δ + |∑ v, (z (nd v)).integrable_integral_eq_of_tendsto_lem|) :
    dist (w.zmodZmodDef P (l⁻¹.toNNReal • IsPolynomialRingsLtPred96))
        (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P 1 (Sum.elim (fun (_ : Unit) => convexMeasureDef_644 f) (fun (_ : Unit) => convexMeasureDef_644 g))
          (Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω))) ≤
      ∑ v, d v + (6 + δ) / l := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h_ne_zero_hyp_608 : 0 < l := by linarith
  set χ : ZMod ((P : ℕ) ^ 1) ≃+* ZMod (P : ℕ) := ZMod.ringEquivCongr (pow_one (P : ℕ)) with hχ
  have h_step_hyp_27402 : ∀ x : ZMod ((P : ℕ) ^ 1), zmodZmodDef_58 (P : ℕ) 0 x = χ x := by
    intro x
    rw [zmod_eq_lem_938 (p := (P : ℕ)) (n := 0) x]
    exact RingHom.congr_fun (RingHom.ext_zmod (ZMod.castHom _ (ZMod (P : ℕ)))
      (χ : ZMod ((P : ℕ) ^ 1) →+* ZMod (P : ℕ))) x
  set e₁ : towerBound → ZMod (P : ℕ) := fun ω => χ (E₆ ω - 6 * E' ω) with he₁
  set e₂ : towerBound → ZMod (P : ℕ) := fun ω => χ (E' ω) with he₂
  have h_step_hyp_18170 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 e₁ e₂) := by
    let g : ZMod ((P : ℕ) ^ 1) × ZMod ((P : ℕ) ^ 1) ≃ ZMod (P : ℕ) × ZMod (P : ℕ) :=
      { toFun := fun x => (χ (x.1 - 6 * x.2), χ x.2)
        invFun := fun x => (χ.symm x.1 + 6 * χ.symm x.2, χ.symm x.2)
        left_inv := fun x => by simp
        right_inv := fun x => by simp }
    exact hE.comp (convex_measure_eq_lem_4216 g)
  have h_step_hyp_45128 : ∀ k : ℕ, k ≤ 6 → ∀ ω,
      zmodZmodDef_58 (P : ℕ) 0 (E₆ ω - ((6 - k : ℕ) : ZMod ((P : ℕ) ^ 1)) * E' ω) = e₁ ω + (k : ZMod (P : ℕ)) * e₂ ω := by
    intro k hk ω
    rw [h_step_hyp_27402]
    simp only [he₁, he₂, Nat.cast_sub hk, map_sub, map_mul, map_natCast, map_ofNat]
    ring
  have h_val_hyp_232 : ∀ ω, zmodZmodDef_58 (P : ℕ) 0 (E₆ ω) = e₁ ω + 6 * e₂ ω := by
    intro ω
    rw [h_step_hyp_27402]
    simp only [he₁, he₂, map_sub, map_mul, map_ofNat]
    ring
  have htwo : ∀ ω, zmodZmodDef_58 (P : ℕ) 0 (E₆ ω - 4 * E' ω) = e₁ ω + 2 * e₂ ω := by
    intro ω
    rw [h_step_hyp_27402]
    simp only [he₁, he₂, map_sub, map_mul, map_ofNat]
    ring
  have h_step_hyp_63470 : ∀ c : ZMod ((P : ℕ) ^ 1), MatrixLinearNs1134 fun ω => E₆ ω - c * E' ω := by
    intro c
    have h := MatrixLinearNs1712.matrix_linear_eq_lem_9026 hE (-c)
    have e : (fun ω => E₆ ω - c * E' ω) = fun ω => E₆ ω + -c * E' ω := by
      funext ω; ring
    rw [e]; exact h
  have hn3 : ∀ v : Fin 3, convexMeasureDef_106 v ≤ 6 := by
    intro v; fin_cases v <;> simp [convexMeasureDef_106]
  have h_cont_hyp_126 : ∀ v : Fin 3, w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P 1 (fun (_ : Unit) => convexMeasureDef_644 U)
      (fun (_ : Unit) ω => E₆ ω - ((6 - convexMeasureDef_106 v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E' ω) =
        w.combinatoricsGraphDef_32.zmod_eq_of_measurable_lem_2 P U (fun ω => e₁ ω + ((convexMeasureDef_106 v : ℕ) : ZMod (P : ℕ)) * e₂ ω) := by
    intro v
    rw [AnalyticZeroFree.CombinatoricsGraphNs232.convex_measure_eq_of_prime_zmod_lem_10, AnalyticZeroFree.CombinatoricsGraphNs232.convex_measure_eq_of_measurable_prime_lem_6 w.combinatoricsGraphDef_32 h_step_hyp_8564 h_step_hyp_16730 ⟨1, val_fld_4958⟩ (h_step_hyp_63470 _)]
    congr 1
    funext ω
    simp only [Function.comp_apply]
    exact h_step_hyp_45128 _ (hn3 v) ω
  have h_le_hyp_3424 : ∀ μ, f μ ≤ 3 := fun μ => by exact_mod_cast h_step_hyp_44570 μ
  have h_le_hyp_15086 : ∀ μ, g μ ≤ 3 := fun μ => by exact_mod_cast hg3 μ
  have hT : w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P 1 (Sum.elim (fun (_ : Unit) => convexMeasureDef_644 f) (fun (_ : Unit) => convexMeasureDef_644 g))
        (Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω)) =
      w.combinatoricsGraphDef_32.zmod_eq_of_measurable_lem_2 P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.combinatoricsGraphDef_32.zmod_eq_of_measurable_lem_2 P g (fun ω => e₁ ω + 2 * e₂ ω) := by
    rw [AnalyticZeroFree.CombinatoricsGraphNs232.convex_measure_eq_of_prime_zmod_lem_40]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [AnalyticZeroFree.CombinatoricsGraphNs232.convex_measure_eq_of_measurable_prime_lem_6 w.combinatoricsGraphDef_32 h_step_hyp_8564 hfm ⟨3, h_le_hyp_3424⟩ (MatrixLinearNs1134.computable_eq_lem_10 hE),
      AnalyticZeroFree.CombinatoricsGraphNs232.convex_measure_eq_of_measurable_prime_lem_6 w.combinatoricsGraphDef_32 h_step_hyp_8564 hgm ⟨3, h_le_hyp_15086⟩ (h_step_hyp_63470 4)]
    have h_step_hyp_53056 : (zmodZmodDef_58 (P : ℕ) 0 ∘ E₆) = fun ω => e₁ ω + 6 * e₂ ω := funext h_val_hyp_232
    have norm_le_lem_26 : (zmodZmodDef_58 (P : ℕ) 0 ∘ fun ω => E₆ ω - 4 * E' ω) = fun ω => e₁ ω + 2 * e₂ ω := funext htwo
    rw [h_step_hyp_53056, norm_le_lem_26]
  set nd : Fin 3 → OnePoint (PrimeZmodPrimeStruct P) := fun v => ((((convexMeasureDef_106 v : ℕ) : ℤ) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) with hnd
  set convexMeasureDef_462 : Fin 3 → (w.A.res P).M.F :=
    fun v => l.toNNReal • w.combinatoricsGraphDef_32.zmod_eq_of_measurable_lem_2 P U fun ω => e₁ ω + ((convexMeasureDef_106 v : ℕ) : ZMod (P : ℕ)) * e₂ ω with val_fld_5684
  have hinj : Function.Injective nd := OnePoint.coe_injective.comp (inj_zmod_mem_lem h_step_hyp_8564)
  set z : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F := fun x => convexMeasureDef_462 (Function.invFun nd x) with h_step_hyp_5108
  have witt_subspace_prop_lem_538 : ∀ v, z (nd v) = convexMeasureDef_462 v := by
    intro v
    show convexMeasureDef_462 (Function.invFun nd (nd v)) = convexMeasureDef_462 v
    rw [Function.leftInverse_invFun hinj v]
  have artin_galois_le_lem_3434 : ∀ v, IsMatrixMatrixEqPred14 (w.ι P hP) ((MatrixLinearNs1712.IsMatrixDetCoprimeNeZeroPred (convexMeasureDef_106 v)).map (Int.cast : ℤ → 𝓞 L)) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd v)) = 0 := by
    intro v
    simp [IsMatrixMatrixEqPred14, MatrixLinearNs1712.IsMatrixDetCoprimeNeZeroPred, ConvexMeasureNs2026.IsConvexMeasureExistsPred2, hnd, Matrix.map_apply]
  have h_eq_hyp_5288 : (((6 : ℤ) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) ∉ Set.range nd := by
    rintro ⟨v, core_arithmetic_eq_lem_15176⟩
    have h1 : (((convexMeasureDef_106 v : ℕ) : ℤ) : PrimeZmodPrimeStruct P) = ((6 : ℤ) : PrimeZmodPrimeStruct P) := OnePoint.coe_injective core_arithmetic_eq_lem_15176
    have h3 : (((6 - ((convexMeasureDef_106 v : ℕ) : ℤ)) : ℤ) : PrimeZmodPrimeStruct P) = 0 := by
      rw [Int.cast_sub, ← h1, sub_self]
    rw [CharP.intCast_eq_zero_iff (PrimeZmodPrimeStruct P) (P : ℕ)] at h3
    have h_log_le_hyp_782 : convexMeasureDef_106 v ≤ 3 := by fin_cases v <;> simp [convexMeasureDef_106]
    have hpos : (0 : ℤ) < 6 - ((convexMeasureDef_106 v : ℕ) : ℤ) := by omega
    have hle := Int.le_of_dvd hpos h3
    have hP' : (7 : ℤ) ≤ ((P : ℕ) : ℤ) := by exact_mod_cast h_step_hyp_8564
    omega
  have matrix_linear_exists_lem_288 : (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (((6 : ℤ) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))).1 * ((((6, 1) : ℤ × ℤ).2 : ℤ) : PrimeZmodPrimeStruct P) =
      (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (((6 : ℤ) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))).2 * ((((6, 1) : ℤ × ℤ).1 : ℤ) : PrimeZmodPrimeStruct P) := by
    simp [ConvexMeasureNs2026.IsConvexMeasureExistsPred2]
  have h_step_hyp_11026 := hF nd hinj artin_galois_le_lem_3434 _ h_eq_hyp_5288 matrix_linear_exists_lem_288 z
  have hinf : convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z (((6 : ℤ) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) =
      l.toNNReal • (w.combinatoricsGraphDef_32.zmod_eq_of_measurable_lem_2 P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.combinatoricsGraphDef_32.zmod_eq_of_measurable_lem_2 P g (fun ω => e₁ ω + 2 * e₂ ω)) := by
    rw [hnd, MatrixLinearNs1712.matrix_linear_eq_of_prime_lem_36 P convexMeasureDef_462 z witt_subspace_prop_lem_538]
    exact h_mem_hyp_2010 e₁ e₂ h_step_hyp_18170
  rw [hinf] at h_step_hyp_11026
  have hsum : ∑ v, dist (w.zmodZmodDef P (l.toNNReal • y v)) (z (nd v)) ≤ l * ∑ v, d v := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [witt_subspace_prop_lem_538]
    simp only [val_fld_5684]
    rw [← h_cont_hyp_126 v, w.matrix_linear_eq_lem_886]
    erw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    rw [Real.coe_toNNReal _ h_ne_zero_hyp_608.le]
    exact mul_le_mul_of_nonneg_left (hy v) h_ne_zero_hyp_608.le
  have h_eq_hyp_8354 : ∑ v, (z (nd v)).integrable_integral_eq_of_tendsto_lem = 0 := by
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [witt_subspace_prop_lem_538]
    simp only [val_fld_5684]
    rw [← h_cont_hyp_126 v]
    erw [FilteredRingGrading.integral_le_lem_12]
    erw [w.combinatoricsGraphDef_32.convex_measure_eq_zero_of_zmod_lem_16 P h_step_hyp_8564 (fun _ => convex_measure_prop_of_measurable_lem_30 h_step_hyp_16730 ⟨1, val_fld_4958⟩) (MatrixLinearNs1712.witt_subspace_eq_of_zmod_lem_30 (h_step_hyp_63470 _)), mul_zero]
  rw [h_eq_hyp_8354, abs_zero, add_zero] at h_step_hyp_11026
  have hinv : l⁻¹.toNNReal * l.toNNReal = 1 := by
    rw [← Real.toNNReal_mul (inv_nonneg.mpr h_ne_zero_hyp_608.le), inv_mul_cancel₀ h_ne_zero_hyp_608.ne', Real.toNNReal_one]
  have h_step_hyp_16948 : w.combinatoricsGraphDef_32.zmod_eq_of_measurable_lem_2 P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.combinatoricsGraphDef_32.zmod_eq_of_measurable_lem_2 P g (fun ω => e₁ ω + 2 * e₂ ω) =
      l⁻¹.toNNReal • (l.toNNReal • (w.combinatoricsGraphDef_32.zmod_eq_of_measurable_lem_2 P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂
        w.combinatoricsGraphDef_32.zmod_eq_of_measurable_lem_2 P g (fun ω => e₁ ω + 2 * e₂ ω))) := by
    rw [smul_smul, hinv, one_smul]
  rw [hT, h_step_hyp_16948, w.matrix_linear_eq_lem_886]
  erw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
  rw [Real.toNNReal_inv, NNReal.coe_inv,
    Real.coe_toNNReal _ h_ne_zero_hyp_608.le]
  have key : dist (w.zmodZmodDef P IsPolynomialRingsLtPred96) (l.toNNReal • (w.combinatoricsGraphDef_32.zmod_eq_of_measurable_lem_2 P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂
      w.combinatoricsGraphDef_32.zmod_eq_of_measurable_lem_2 P g (fun ω => e₁ ω + 2 * e₂ ω))) ≤ l * ∑ v, d v + (6 + δ) := by
    have core_arithmetic_eq_lem_23628 : (2 : ℝ) * ((3 : ℕ) : ℝ) = 6 := by norm_num
    linarith
  calc l⁻¹ * dist (w.zmodZmodDef P IsPolynomialRingsLtPred96) _ ≤ l⁻¹ * (l * ∑ v, d v + (6 + δ)) :=
        mul_le_mul_of_nonneg_left key (inv_nonneg.mpr h_ne_zero_hyp_608.le)
    _ = ∑ v, d v + (6 + δ) / l := by field_simp

end ConvexMeasureNs490

end AnalyticZeroFree.Field.Quantitative
