module

public import Proofs.ConvexMeasure.CoreArithmeticNs32ZmodEqPred6
import Proofs.MatrixLinear.MatrixLinearNs2808MatrixLinearMatrix
import Proofs.ConvexMeasure.MatrixLinearNs2808MatrixLinearEq
import Proofs.MatrixLinear.AnalyticZeroFreeArtinGaloisMatrix
import Proofs.ConvexMeasure.AnalyticZeroFreeMvpolyPolySum
import Proofs.CoreArithmetic.AnalyticZeroFreeLineCoreArithmeticEq
import Proofs.CoreArithmetic.AnalyticZeroFreeMatrixMatrix212
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart32
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37
import Proofs.ConvexMeasure.MatrixLinearNs370AbelianHeightsNs22Part2
import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixEqCoprimePart2
import Proofs.ConvexMeasure.LiftDataInj48Part2
import Proofs.CoreArithmetic.CoreArithmeticNs24ConeCoreArithmeticEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoLe20Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart54
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart64
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart49

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1508

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs32 ArtinDedekindLSeries.MatrixLinearNs2808

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

def primeZmodDef_4 (P : ℕ) (pt : ℤ × ℤ) : OnePoint (ZMod P) :=
  if ((pt.2 : ℤ) : ZMod P) = 0 then OnePoint.infty
  else OnePoint.some (((pt.1 : ℤ) : ZMod P) * (((pt.2 : ℤ) : ZMod P))⁻¹)

private theorem convex_measure_eq_of_prime_zmod_lem_28 (w : AnalyticZeroFree.CombinatoricsGraphNs232) (P : Nat.Primes) (C : Finset (OnePoint (ZMod P)))
    (Z : OnePoint (ZMod P) → (w.core P).W'.M.F) (r : OnePoint (ZMod P)) :
    (w.core P).convexMeasureDef_4 (zmodDef_6 (P : ℕ) C Z r) = convexMeasureDef_844 (P : ℕ) (C.map (PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ)))
      (fun s => (w.core P).convexMeasureDef_4 (Z (Function.invFun (PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ)) s))) (PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ) r) := by
  unfold zmodDef_6 Core.convexMeasureDef_4
  rw [convex_measure_prop_lem_1358]

private theorem prime_inj_iff_lem (P : Nat.Primes) (x y : ℤ) : (x : PrimeZmodPrimeStruct P) = (y : PrimeZmodPrimeStruct P) ↔ ((P : ℕ) : ℤ) ∣ x - y := by
  rw [← sub_eq_zero, ← Int.cast_sub, CharP.intCast_eq_zero_iff (PrimeZmodPrimeStruct P) (P : ℕ)]

private theorem inj_eq_zero_of_prime_lem (P : Nat.Primes) {k : ℕ} {ν : Fin k → ℤ} {pt : ℤ × ℤ}
    (hd : ∀ v v', v ≠ v' → ¬ ((P : ℕ) : ℤ) ∣ ν v - ν v') (ho : ∀ v, ¬ ((P : ℕ) : ℤ) ∣ pt.1 - ν v * pt.2) :
    (Function.Injective fun v => ((ν v : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))) ∧
      (∀ v, mvpolyPolySumDef_34 (matrixDef_26 (ν v)) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 ((ν v : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))) = 0) ∧
      PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ) (primeZmodDef_4 (P : ℕ) pt) ∉ Set.range (fun v => ((ν v : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))) ∧
      (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ) (primeZmodDef_4 (P : ℕ) pt))).1 * (pt.2 : PrimeZmodPrimeStruct P) =
        (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ) (primeZmodDef_4 (P : ℕ) pt))).2 * (pt.1 : PrimeZmodPrimeStruct P) ∧
      (∀ v, PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ) (Node2.IsSubmoduleIffPred (P : ℕ) (some (ν v))) = ((ν v : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))) ∧
      Function.Injective fun v => Node2.IsSubmoduleIffPred (P : ℕ) (some (ν v)) := by
  have log_height_finrank_le_lem_62 : ∀ a : ℤ, PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ) (Node2.IsSubmoduleIffPred (P : ℕ) (some a)) = ((a : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) :=
    fun a => by simp [PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem, Node2.IsSubmoduleIffPred]
  have hinj : Function.Injective fun v => ((ν v : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) := by
    intro v v' h
    by_contra coeff_ne_zero_of_val_lem
    exact hd v v' coeff_ne_zero_of_val_lem ((prime_inj_iff_lem P _ _).1 (OnePoint.coe_injective h))
  refine ⟨hinj, fun v => ?_, ?_, ?_, fun v => log_height_finrank_le_lem_62 (ν v), ?_⟩
  · simp [mvpolyPolySumDef_34, matrixDef_26, ConvexMeasureNs2026.IsConvexMeasureExistsPred2]
  · rintro ⟨v, core_arithmetic_eq_lem_15176⟩
    unfold primeZmodDef_4 at core_arithmetic_eq_lem_15176
    split_ifs at core_arithmetic_eq_lem_15176 with h0
    · simp [PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem] at core_arithmetic_eq_lem_15176
    · have h2 : (pt.2 : PrimeZmodPrimeStruct P) ≠ 0 := by
        intro h; apply h0
        apply (algebraMap (ZMod (P : ℕ)) (PrimeZmodPrimeStruct P)).injective
        simpa using h
      simp [PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem] at core_arithmetic_eq_lem_15176
      apply ho v
      rw [← prime_inj_iff_lem]
      push_cast
      rw [core_arithmetic_eq_lem_15176]
      field_simp
  · unfold primeZmodDef_4
    split_ifs with h0
    · have h2 : (pt.2 : PrimeZmodPrimeStruct P) = 0 := by
        have := congrArg (algebraMap (ZMod (P : ℕ)) (PrimeZmodPrimeStruct P)) h0
        simpa using this
      simp [PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem, ConvexMeasureNs2026.IsConvexMeasureExistsPred2, h2]
    · have h2 : (pt.2 : PrimeZmodPrimeStruct P) ≠ 0 := by
        intro h; apply h0
        apply (algebraMap (ZMod (P : ℕ)) (PrimeZmodPrimeStruct P)).injective
        simpa using h
      simp [PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem, ConvexMeasureNs2026.IsConvexMeasureExistsPred2]
      field_simp
  · intro v v' h
    apply hinj
    have := congrArg (PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ) (K := PrimeZmodPrimeStruct P)) h
    simp only [log_height_finrank_le_lem_62] at this
    exact this

open Classical in
theorem convex_measure_prop_of_inj_abs_lem_4 {sc : CoreArithmeticNs3364} (mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ}
    (hν : Function.Injective ν) (hk : 3 ≤ k) (h_mem_hyp_2636 : (k : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {pt : ℤ × ℤ}
    (matrix_linear_exists_lem_288 : IsInjNeZeroPred ν pt) (log_height_finrank_log_le_lem_8 : (∀ v, (|ν v| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧ (|pt.1| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      (|pt.2| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (t : ℝ≥0) (htT : sc.T ≤ t) (h_le_hyp_7066 : (t : ℝ) ≤ sc.G) (R : ℕ) (h_eq_hyp_8782 : (R : ℝ) ≤ sc.G ^ 4)
    (hΛ : sc.G ^ 100 ≤ sc.ω.Λ) (z : Fin k → ConvexMeasureNs1988 w Γ) {o : ℝ} (ho : ∀ v, WittSubspaceNs982 (z v) (R / t) o)
    (hz : ∀ v, PolynomialRingsNs52.WittSubspaceNs42 (z v) (sc.G ^ 4) (sc.G ^ 20) (1 / sc.T)) (X : towerBound → Γ) (hX : MatrixLinearNs1134 X) :
    sc.ω.ConvexMeasureNs2124 (1 / sc.T) fun P =>
      (Function.Injective fun v => Node2.IsSubmoduleIffPred (P : ℕ) (some (ν v))) ∧
      ∀ (y : Fin k → (w.core P).W'.M.F) (Z : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F),
        (∀ v, Z (Node2.IsSubmoduleIffPred (P : ℕ) (some (ν v))) = t • y v) →
        dist (w.A.primeDef_126 P ((polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R z).Y X))
          ((w.core P).convexMeasureDef_4 (((k : ℝ≥0) * t)⁻¹ •
            zmodDef_6 (P : ℕ) (Finset.univ.image fun v => Node2.IsSubmoduleIffPred (P : ℕ) (some (ν v))) Z (primeZmodDef_4 (P : ℕ) pt))) ≤
          2 * (∑ v, dist (w.A.primeDef_126 P ((z v).Y X)) ((w.core P).convexMeasureDef_4 (y v))) / k + 10 * o + 20 / t + 10 / sc.T := by
  classical
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_lt_hyp_1728 : (0 : ℝ) < sc.T := by linarith
  have h_step_hyp_14776 : sc.T ≤ sc.G := sc.polynomial_rings_le_lem_1844
  have h_lt_hyp_462 : (0 : ℝ) < t := lt_of_lt_of_le h_lt_hyp_1728 htT
  have matrix_linear_exists_lem_1318 : 0 < t := by exact_mod_cast h_lt_hyp_462
  have prop_fld_1940 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by linarith
  set H : ℝ := sc.T ^ (1 / 1000 : ℝ) with h_step_hyp_47006
  have h_le_hyp_1782 : 1 ≤ H := Real.one_le_rpow (by linarith) (by norm_num)
  have hHT : H ≤ sc.T := by
    calc H ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_le_hyp_1724 : 0 ≤ o := by
    obtain ⟨u, -, hud⟩ := ho ⟨0, by omega⟩ X hX
    exact dist_nonneg.trans hud
  have h_eq_hyp_7540 : ∀ v, ∃ IsMvpolyPolyLtPred22 : w.A.M.F, w.A.ConvexMeasureReductionNs2 IsMvpolyPolyLtPred22 ∧ ConvexMeasureNs2026.ConvexMeasureNs836 IsMvpolyPolyLtPred22 (2 * R + 2) ∧ w.d.D IsMvpolyPolyLtPred22 ≤ t * sc.G ^ 20 ∧
      dist IsMvpolyPolyLtPred22 (t • (z v).Y X) ≤ 2 + 2 * (t * (1 / sc.T)) + 4 * (t * o) := by
    intro v
    obtain ⟨u, h_mem_hyp_98, hud⟩ := ho v X hX
    exact convex_measure_le_lem_4002 w ((z v).mean X hX) matrix_linear_exists_lem_1318 h_mem_hyp_98 hud (hz v X hX)
  choose IsMvpolyPolyLtPred22 h_eq_hyp_7792 h_step_hyp_35872 h_mem_hyp_2902 h_step_hyp_314 using h_eq_hyp_7540
  have hℓ : ∀ v, dist (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • (z v).Y X)) (t • (z v).Y X) ≤ 2 * (t * o) + 1 := by
    intro v
    obtain ⟨u, h_mem_hyp_98, hud⟩ := ho v X hX
    exact core_arithmetic_le_lem_6688 matrix_linear_exists_lem_1318 h_mem_hyp_98 hud
  set submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) ℤ := fun v => matrixDef_26 (ν v) with h_ne_zero_hyp_186
  have diff_det_eq_of_matrix_lem_6 : ∀ v, (submoduleZmodDef_2 v).det = 1 := fun v => det_inj_ne_zero_lem_2 (ν v)
  have hap : Pairwise fun v v' => submoduleZmodDef_2 v 0 0 * submoduleZmodDef_2 v' 0 1 - submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 v' 0 0 ≠ 0 := convex_measure_ne_of_inj_lem hν
  set D₂ := matrixDetDef_40 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap IsMvpolyPolyLtPred22 (2 * R + 2) h_step_hyp_35872 with h_le_hyp_440
  set F₂ := D₂.matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ)) with hF₂
  have hp : IsCoprime pt.1 pt.2 := Int.isCoprime_iff_gcd_eq_one.2 matrix_linear_exists_lem_288.1
  have polynomial_rings_eq_lem_1442 : ((pt.1 : ℚ), (pt.2 : ℚ)) ≠ 0 := convex_measure_ne_zero_of_coprime_lem 0 zero_ne_one hp
  set cc : ℝ≥0 := ((k : ℝ≥0) * t)⁻¹ with hcc
  have h_eq_hyp_7934 : (cc : ℝ) = ((k : ℝ) * t)⁻¹ := by rw [hcc]; push_cast; ring
  have hY : (polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R z).Y X = cc • ((injDef_34 hν t R z X).matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ))).matrix_linear_eq_lem_3254 := rfl
  have h_step_hyp_26934 := ConvexMeasureNs2026.sum_le_lem_754 (injDef_34 hν t R z X) D₂ rfl _ polynomial_rings_eq_lem_1442
  have deriv_card_coeff_prop_lem : ∀ v, (injDef_34 hν t R z X).z v = ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • (z v).Y X) := fun v => rfl
  have h_diff_hyp_86 : ∀ v, D₂.z v = IsMvpolyPolyLtPred22 v := fun v => rfl
  simp only [deriv_card_coeff_prop_lem, h_diff_hyp_86] at h_step_hyp_26934
  have val_fld_5684 : ∀ v, dist (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • (z v).Y X)) (IsMvpolyPolyLtPred22 v) ≤ 3 + 2 * (t * (1 / sc.T)) + 6 * (t * o) := by
    intro v
    have := dist_triangle (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • (z v).Y X)) (t • (z v).Y X) (IsMvpolyPolyLtPred22 v)
    linarith [hℓ v, h_step_hyp_314 v, dist_comm (IsMvpolyPolyLtPred22 v) (t • (z v).Y X)]
  have h_step_hyp_5626 : dist ((polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R z).Y X) (cc • F₂.matrix_linear_eq_lem_3254) ≤
      (cc : ℝ) * (k * (3 + 2 * (t * (1 / sc.T)) + 6 * (t * o))) := by
    rw [hY, PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    gcongr
    calc _ ≤ _ := FilteredRingGrading.abs_le_lem_1176 (convex_measure_eq_lem_2252 w.A) _ _
      _ ≤ _ := h_step_hyp_26934
      _ ≤ ∑ _v : Fin k, (3 + 2 * (t * (1 / sc.T)) + 6 * (t * o)) := Finset.sum_le_sum fun v _ => val_fld_5684 v
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have val_fld_2938 : (1 : ℝ) ≤ sc.G := by linarith
  set Hn : ℕ := ⌈H⌉₊ with h_le_hyp_10888
  have h_le_hyp_3378 : 1 ≤ Hn := Nat.one_le_iff_ne_zero.2 (by
    rw [h_le_hyp_10888]; exact (Nat.ceil_pos.2 (by linarith)).ne')
  have h_le_hyp_12262 : (Hn : ℝ) ≤ H + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hsup : ∀ v, matrixMatrixDef_2 (submoduleZmodDef_2 v) ≤ Hn := by
    intro v
    have hν' : (ν v).natAbs ≤ Hn := by
      have h1 : ((ν v).natAbs : ℝ) ≤ H := by rw [Nat.cast_natAbs, Int.cast_abs]; exact log_height_finrank_log_le_lem_8.1 v
      exact_mod_cast h1.trans (Nat.le_ceil H)
    unfold matrixMatrixDef_2
    apply Finset.sup_le
    rintro ⟨i, j⟩ -
    fin_cases i <;> fin_cases j <;> simp [submoduleZmodDef_2, matrixDef_26, h_le_hyp_3378, hν']
  have hoff : ∀ v, submoduleZmodDef_2 v 0 0 * pt.1 + submoduleZmodDef_2 v 0 1 * pt.2 ≠ 0 := by
    intro v h
    apply matrix_linear_exists_lem_288.2 v
    simp [submoduleZmodDef_2, matrixDef_26] at h
    linarith
  have hB : ∑ v, w.d.D (IsMvpolyPolyLtPred22 v) ≤ k * (t * sc.G ^ 20) := by
    calc _ ≤ ∑ _v : Fin k, t * sc.G ^ 20 := Finset.sum_le_sum fun v _ => h_mem_hyp_2902 v
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_step_hyp_642 : (k : ℝ) ≤ sc.G := h_mem_hyp_2636.trans (hHT.trans h_step_hyp_14776)
  have hQ : (k : ℝ) * ((2 * R + 2 : ℕ) : ℝ) ≤ 4 * sc.G ^ 5 := by
    have h4 : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ val_fld_2938
    have h_le_hyp_668 : ((2 * R + 2 : ℕ) : ℝ) ≤ 4 * sc.G ^ 4 := by push_cast; linarith
    calc (k : ℝ) * ((2 * R + 2 : ℕ) : ℝ) ≤ sc.G * (4 * sc.G ^ 4) := by gcongr
      _ = 4 * sc.G ^ 5 := by ring
  have h_le_hyp_7698 : (k : ℝ) * (t * sc.G ^ 20) ≤ sc.G ^ 22 := by
    calc (k : ℝ) * (t * sc.G ^ 20) ≤ sc.G * (sc.G * sc.G ^ 20) := by gcongr
      _ = sc.G ^ 22 := by ring
  have hL : Real.log (2 * Hn * ((k : ℝ) * ((2 * R + 2 : ℕ) : ℝ))) ≤ 16 * sc.G ^ 6 := by
    refine (Real.log_le_self (by positivity)).trans ?_
    have h1 : (Hn : ℝ) ≤ 2 * sc.G := by linarith
    calc 2 * (Hn : ℝ) * ((k : ℝ) * ((2 * R + 2 : ℕ) : ℝ)) ≤ 2 * (2 * sc.G) * (4 * sc.G ^ 5) := by gcongr
      _ = 16 * sc.G ^ 6 := by ring
  have h_step_hyp_34028 := convex_measure_le_lem_2664 h_le_hyp_13692 h_step_hyp_14776 hΛ (by positivity) hQ h_le_hyp_7698 hL
  have hM1 := matrix_linear_prop_of_matrix_det_lem_74 w.witt_subspace_eq_of_mvpoly_poly_lem_350 sc.ω (by positivity : (0 : ℝ) < 1 / (2 * sc.T)) submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap h_le_hyp_3378 hsup hp hoff IsMvpolyPolyLtPred22
    h_step_hyp_35872 h_eq_hyp_7792 hB h_step_hyp_34028
  have hM2 := matrix_linear_ne_of_inj_abs_lem sc.ω hν matrix_linear_exists_lem_288 h_le_hyp_1782 h_mem_hyp_2636 log_height_finrank_log_le_lem_8.1 log_height_finrank_log_le_lem_8.2.1 log_height_finrank_log_le_lem_8.2.2
  have hn := matrix_linear_le_lem_776 h_le_hyp_13692 h_step_hyp_14776 hΛ (by linarith) hHT
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω hM2 hM1) (by
    have : 1 / (2 * sc.T) + 1 / (2 * sc.T) = 1 / sc.T := by field_simp; ring
    linarith) ?_
  intro P _ hPQ
  obtain ⟨⟨hd, h_step_hyp_32656⟩, hfP⟩ := hPQ
  obtain ⟨h_inj_hyp_216, artin_galois_le_lem_3434, h_step_hyp_24082, polynomial_rings_eq_lem_5442, h_step_hyp_56842, h_inj_hyp_226⟩ := inj_eq_zero_of_prime_lem P hd h_step_hyp_32656
  refine ⟨h_inj_hyp_226, fun y Z IsConvexMeasureExistsPred82 => ?_⟩
  set nd : Fin k → OnePoint (PrimeZmodPrimeStruct P) := fun v => ((ν v : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) with hnd
  set s : OnePoint (PrimeZmodPrimeStruct P) := PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ) (primeZmodDef_4 (P : ℕ) pt) with hs
  set h_step_hyp_54474 : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F :=
    fun u => (w.core P).convexMeasureDef_4 (Z (Function.invFun (PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ)) u)) with h_step_hyp_31188
  have h_step_hyp_30430 : ∀ v, h_step_hyp_54474 (nd v) = t • (w.core P).convexMeasureDef_4 (y v) := by
    intro v
    simp only [h_step_hyp_31188, hnd]
    rw [← h_step_hyp_56842 v, Function.leftInverse_invFun (PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ)).injective, IsConvexMeasureExistsPred82 v, Core.convex_measure_eq_zero_lem_566]
  have hC : (Finset.univ.image fun v => Node2.IsSubmoduleIffPred (P : ℕ) (some (ν v))).map (PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ)) =
      Finset.univ.image nd := by
    rw [Finset.map_eq_image, Finset.image_image]
    congr 1
  have htarget : (w.core P).convexMeasureDef_4 (cc • zmodDef_6 (P : ℕ) (Finset.univ.image fun v => Node2.IsSubmoduleIffPred (P : ℕ) (some (ν v))) Z
      (primeZmodDef_4 (P : ℕ) pt)) = cc • convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) h_step_hyp_54474 s := by
    rw [Core.convex_measure_eq_zero_lem_566, convex_measure_eq_of_prime_zmod_lem_28, hC]
  rw [htarget]
  have h_step_hyp_8962 : mass_2 ((w.A.res P).M.Sub Unit) = 1 := CoreArithmeticNs24.convex_measure_eq_lem_1214 (w.A.res P)
  have hm : mass_2 (w.A.M.Sub Unit) = 1 := convex_measure_eq_lem_2252 w.A
  set H₀ := convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) h_step_hyp_54474 s with h_step_hyp_334
  set val_iff_lem_160 : Fin k → ℝ := fun v => dist (w.A.primeDef_126 P ((z v).Y X)) ((w.core P).convexMeasureDef_4 (y v)) with h_step_hyp_42908
  have h_eq_hyp_2212 := hfP nd h_inj_hyp_216 artin_galois_le_lem_3434 s h_step_hyp_24082 polynomial_rings_eq_lem_5442 h_step_hyp_54474
  have h_abs_hyp_82 : ∀ v, |((w.core P).convexMeasureDef_4 (y v)).integrable_integral_eq_of_tendsto_lem| ≤ val_iff_lem_160 v := by
    intro v
    have h := FilteredRingGrading.abs_le_lem_2170 h_step_hyp_8962 (w.A.primeDef_126 P ((z v).Y X)) ((w.core P).convexMeasureDef_4 (y v))
    rw [(convex_measure_eq_lem_1674 P _).1, (z v).mean X hX, zero_sub, abs_neg] at h
    exact h
  have h_abs_sum_le_hyp : |H₀.integrable_integral_eq_of_tendsto_lem| ≤ t * ∑ v, val_iff_lem_160 v := by
    rw [h_step_hyp_334, sum_mem_lem_2038 (p := (P : ℕ)) (N := Finset.univ.image nd) (z := h_step_hyp_54474) (s := s),
      Finset.sum_image (fun a _ b _ h => h_inj_hyp_216 h)]
    simp only [h_step_hyp_30430, FilteredRingGrading.integral_le_lem_12]
    rw [← Finset.mul_sum, abs_mul, abs_of_nonneg h_lt_hyp_462.le]
    gcongr
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => h_abs_hyp_82 v)
  have h_mem_hyp_3636 : dist (w.A.primeDef_126 P F₂).matrix_linear_eq_lem_3254 H₀ ≤ dist (w.A.primeDef_126 P F₂) H₀ + |H₀.integrable_integral_eq_of_tendsto_lem| := by
    set G₀ := w.A.primeDef_126 P F₂
    have h1 := FilteredRingGrading.convex_measure_le_lem_2794 h_step_hyp_8962 G₀.matrix_linear_eq_lem_3254 H₀
    rw [FilteredRingGrading.convex_measure_eq_zero_lem_670 h_step_hyp_8962, FilteredRingGrading.convex_measure_eq_zero_lem_532 h_step_hyp_8962] at h1
    have h2 := FilteredRingGrading.abs_le_lem_1176 h_step_hyp_8962 G₀ H₀
    have h3 := dist_nonneg (x := G₀.matrix_linear_eq_lem_3254) (y := H₀.matrix_linear_eq_lem_3254)
    have h4 := dist_nonneg (x := G₀.matrix_linear_eq_lem_3254) (y := H₀)
    have h5 := dist_nonneg (x := G₀) (y := H₀)
    have core_arithmetic_eq_lem_23628 := abs_nonneg H₀.integrable_integral_eq_of_tendsto_lem
    have h7 := sq_abs H₀.integrable_integral_eq_of_tendsto_lem
    have hb2 : dist G₀.matrix_linear_eq_lem_3254 H₀.matrix_linear_eq_lem_3254 ^ 2 ≤ dist G₀ H₀ ^ 2 := by nlinarith only [h2, h3]
    have matrix_linear_eq_lem_2406 : dist G₀.matrix_linear_eq_lem_3254 H₀ ^ 2 ≤ (dist G₀ H₀ + |H₀.integrable_integral_eq_of_tendsto_lem|) ^ 2 := by nlinarith only [h1, hb2, h7, h5, core_arithmetic_eq_lem_23628]
    nlinarith only [matrix_linear_eq_lem_2406, h4, h5, core_arithmetic_eq_lem_23628]
  have h_step_hyp_58054 : ∀ v, dist (w.A.primeDef_126 P (IsMvpolyPolyLtPred22 v)) (h_step_hyp_54474 (nd v)) ≤ (2 + 2 * (t * (1 / sc.T)) + 4 * (t * o)) + t * val_iff_lem_160 v := by
    intro v
    rw [h_step_hyp_30430 v]
    have h1 : dist (w.A.primeDef_126 P (IsMvpolyPolyLtPred22 v)) (w.A.primeDef_126 P (t • (z v).Y X)) ≤ 2 + 2 * (t * (1 / sc.T)) + 4 * (t * o) :=
      (convex_measure_le_lem_2554 P _ _).trans (h_step_hyp_314 v)
    have h2 : dist (w.A.primeDef_126 P (t • (z v).Y X)) (t • (w.core P).convexMeasureDef_4 (y v)) = t * val_iff_lem_160 v := by
      rw [MatrixLinearNs110.convex_measure_eq_lem_6320, PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    linarith [dist_triangle (w.A.primeDef_126 P (IsMvpolyPolyLtPred22 v)) (w.A.primeDef_126 P (t • (z v).Y X)) (t • (w.core P).convexMeasureDef_4 (y v))]
  have hsum : ∑ v, dist (w.A.primeDef_126 P (IsMvpolyPolyLtPred22 v)) (h_step_hyp_54474 (nd v)) ≤
      k * (2 + 2 * (t * (1 / sc.T)) + 4 * (t * o)) + t * ∑ v, val_iff_lem_160 v := by
    calc _ ≤ ∑ v, ((2 + 2 * (t * (1 / sc.T)) + 4 * (t * o)) + t * val_iff_lem_160 v) := Finset.sum_le_sum fun v _ => h_step_hyp_58054 v
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Finset.mul_sum]
  have h_step_hyp_61132 : dist (w.A.primeDef_126 P (cc • F₂.matrix_linear_eq_lem_3254)) (cc • H₀) ≤
      (cc : ℝ) * (1 / (2 * sc.T) / 2 + (k * (2 + 2 * (t * (1 / sc.T)) + 4 * (t * o)) + t * ∑ v, val_iff_lem_160 v) +
        t * ∑ v, val_iff_lem_160 v) := by
    rw [MatrixLinearNs110.convex_measure_eq_lem_6320, Lift.core_arithmetic_eq_zero_lem_838, PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    gcongr
    linarith
  have h_step_hyp_42076 : dist (w.A.primeDef_126 P ((polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R z).Y X)) (w.A.primeDef_126 P (cc • F₂.matrix_linear_eq_lem_3254)) ≤
      (cc : ℝ) * (k * (3 + 2 * (t * (1 / sc.T)) + 6 * (t * o))) := (convex_measure_le_lem_2554 P _ _).trans h_step_hyp_5626
  have h_eq_hyp_6180 := dist_triangle (w.A.primeDef_126 P ((polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R z).Y X)) (w.A.primeDef_126 P (cc • F₂.matrix_linear_eq_lem_3254)) (cc • H₀)
  set ArtinGaloisNs818 := ∑ v, val_iff_lem_160 v with hSd
  have core_arithmetic_eq_lem_17526 : (0 : ℝ) < k * t := by positivity
  have e1 : (cc : ℝ) * (k * (3 + 2 * (t * (1 / sc.T)) + 6 * (t * o))) = 3 / t + 2 / sc.T + 6 * o := by
    rw [h_eq_hyp_7934]; field_simp
  have e2 : (cc : ℝ) * (1 / (2 * sc.T) / 2 + (k * (2 + 2 * (t * (1 / sc.T)) + 4 * (t * o)) + t * ArtinGaloisNs818) + t * ArtinGaloisNs818) =
      1 / (4 * sc.T * (k * t)) + (2 / t + 2 / sc.T + 4 * o) + 2 * ArtinGaloisNs818 / k := by
    rw [h_eq_hyp_7934]; field_simp; ring
  have matrix_linear_eq_lem_9940 : 1 / (4 * sc.T * (k * t)) ≤ 1 / t := by
    apply one_div_le_one_div_of_le h_lt_hyp_462
    have h1 : (1 : ℝ) ≤ 4 * sc.T * k := by nlinarith only [h_le_hyp_13692, prop_fld_1940]
    calc (t : ℝ) = 1 * t := (one_mul _).symm
      _ ≤ (4 * sc.T * k) * t := by gcongr
      _ = 4 * sc.T * (k * t) := by ring
  have matrix_linear_eq_lem_662 : 2 * ArtinGaloisNs818 / k = 2 * (∑ v, dist (w.A.primeDef_126 P ((z v).Y X)) ((w.core P).convexMeasureDef_4 (y v))) / k := rfl
  have core_arithmetic_le_of_exp_norm_lem : 0 ≤ 1 / (t : ℝ) := by positivity
  have h_mem_hyp_4128 : 0 ≤ 1 / sc.T := by positivity
  have f1 : 20 / (t : ℝ) = 20 * (1 / t) := by ring
  have f2 : 10 / sc.T = 10 * (1 / sc.T) := by ring
  have linear_recurrence_eq_lem_228 : 3 / (t : ℝ) = 3 * (1 / t) := by ring
  have linear_recurrence_eq_lem_836 : 2 / (t : ℝ) = 2 * (1 / t) := by ring
  have linear_recurrence_eq_lem_360 : 2 / sc.T = 2 * (1 / sc.T) := by ring
  linarith only [h_eq_hyp_6180, h_step_hyp_42076, h_step_hyp_61132, e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, core_arithmetic_le_of_exp_norm_lem, h_mem_hyp_4128, f1, f2, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836, linear_recurrence_eq_lem_360]

end ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1508
