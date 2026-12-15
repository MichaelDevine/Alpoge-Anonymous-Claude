module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesDepth
public import Proofs.ArtinGalois.ArtinGaloisNs1420PrimeZmodEventually
public import Proofs.ArtinGalois.ArtinGaloisNs378ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisAuxNsAuxConvexMeasureEq
public import Proofs.ArtinGalois.ArtinGaloisNs2810CardExists112
public import Proofs.ArtinGalois.ArtinGaloisNs1276ConvexMeasureEq
public import Proofs.ArtinGalois.ArtinGaloisNs868ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisNs3020ArtinGaloisNe
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral
public import Proofs.ArtinGalois.ArtinGaloisNs1576CombinatoricsGraphEq
public import Proofs.ArtinGalois.QuantitativeCardLt12
public import Proofs.ArtinGalois.QuantitativeArtinGaloisEqPart13
public import Proofs.ArtinGalois.QuantitativeCoreArithmeticLe
public import Proofs.CoreArithmetic.AnalyticZeroFreeExpPrimeLe
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart8

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs2928
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs868

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem artin_galois_prop_of_prime_card_lem_4 {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {c : ℕ} {B : ℝ} {κ : Type} [Fintype κ] [DecidableEq κ]
    [DecidableEq (L ≃ₐ[ℚ] L)] {m q q' : ℕ} [NeZero q] [NeZero q'] (S : κ → ConvexMeasureNs884 L)
    (hc : 1 ≤ c) (hS : ∀ k, ArtinGaloisNs2378 w sc c B m (S k)) (hsum : ArtinGaloisNs2378 w sc c B m (∑ k, S k))
    (hdisj : ∀ k l, k ≠ l → sumDef_634 m (S k) (S l) = 0) (matrix_linear_le_lem_662 : ∀ k τ j μ, S k τ j μ = 0 ∨ S k τ j μ = 1)
    (hcard : (Fintype.card κ : ℝ) ≤ sc.T ^ (1 / 4 : ℝ)) (h_step_hyp_44066 : 2 ≤ Fintype.card κ) (hq : ConvexMeasureNs1540 w sc m q)
    (hq' : ConvexMeasureNs1540 w sc m q') (h_step_hyp_62604 : (Fintype.card w.D : ℝ) * q' ≤ sc.τ * q / 8) (X : towerBound → convexMeasureDef_696 w.D q')
    (h_eq_hyp_9606 : κ → towerBound → convexMeasureDef_696 w.D q) (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X fun o k => h_eq_hyp_9606 k o)) :
    ∀ P ∈ sc.ω.S, ∃ (E : κ × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ (CoreArithmeticNs3364.depth sc m).n))
      (E' : Unit × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ (CoreArithmeticNs3364.depth sc m).n)),
      w.IsPrimeZmodPropPred2 P (CoreArithmeticNs3364.depth sc m).n sc.τ E (fun k => w.artinGaloisDef_1058 1 (h_eq_hyp_9606 k)) ∧
      w.IsPrimeZmodPropPred2 P (CoreArithmeticNs3364.depth sc m).n sc.τ E' (fun _ => w.artinGaloisDef_1058 1 X) ∧
      dist ((core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P (CoreArithmeticNs3364.depth sc m).n (S i.1 i.2) (E i)) ⊞₂
          w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W (fun o k => w.zmodDef_188 1 (h_eq_hyp_9606 k) (fun o' => -w.artinGaloisDef_1058 1 X o') o)))
        ((core_arithmetic_prop_lem_1546 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) =>
            w.combinatoricsGraphDef_32.cone_2 P (CoreArithmeticNs3364.depth sc m).n ((∑ k, S k) p.2) (E' p)) ⊞₂ w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W (fun o k => w.zmodDef_188 1 (h_eq_hyp_9606 k) (fun o' => -w.artinGaloisDef_1058 1 X o') o))) ≤
        sc.e * sc.T ^ 2 ∧
      |tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P (CoreArithmeticNs3364.depth sc m).n (S i.1 i.2) (E i))
               (w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W (fun o k => w.zmodDef_188 1 (h_eq_hyp_9606 k) (fun o' => -w.artinGaloisDef_1058 1 X o') o)))| ≤ sc.e * sc.T ^ 2 := by
  classical
  intro P hP
  obtain ⟨k₀⟩ : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨hm1, hmn, g, h_step_hyp_6722, -, -⟩ := hS k₀
  have h_eq_hyp_998 : P ∈ w.IsMultiplicativeSpectrumPoint := h_step_hyp_6722.2.2.1.2.1 hP
  rw [CoreArithmeticNs3364.artin_galois_eq_lem_5298 hm1 hmn]
  have hT := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  have h_le_hyp_8702 := sc.core_arithmetic_lt_lem_244
  have he0 := sc.polynomial_rings_lt_lem_40
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_8
  have hdc : (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328 := w.finrank_card_le_lem_22
  have prop_fld_2202 : w.artinGaloisDef_1328 ^ 10 ≤ sc.T := h_step_hyp_6722.2.2.2
  have hc1 : 1 ≤ w.artinGaloisDef_1328 := core_arithmetic_eq_lem_3242.trans hdc
  have h_le_hyp_5664 : (sc.T ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = sc.T := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
    norm_num
  have h_le_hyp_14932 : (Fintype.card κ : ℝ) ^ 4 ≤ sc.T := (pow_le_pow_left₀ (by positivity) hcard 4).trans h_le_hyp_5664.le
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast (by omega : 1 ≤ Fintype.card κ)
  have h_mem_hyp_2636 : (Fintype.card κ : ℝ) ≤ sc.T := (le_self_pow₀ schemes_curves_mem_lem_272 (by norm_num)).trans h_le_hyp_14932
  have h_dvd_hyp_98 : 8 * (Fintype.card κ : ℝ) * Fintype.card w.D ≤ sc.T := witt_subspace_le_lem_14 hT schemes_curves_mem_lem_272 h_le_hyp_14932 core_arithmetic_eq_lem_3242 hdc prop_fld_2202
  have h_le_hyp_6428 : ((((P : ℕ) ^ m) : ℕ) : ℝ) / q' ≤ sc.τ / sc.T := artin_galois_le_of_prime_lem_52 w hc (hS k₀) hq' hP
  have h_dvd_hyp_224 : ((((P : ℕ) ^ m) : ℕ) : ℝ) / q ≤ sc.τ / sc.T := artin_galois_le_of_prime_lem_52 w hc (hS k₀) hq hP
  have hτ1 : sc.τ ≤ 1 := by
    have he1 : sc.e ≤ 1 := sc.tot_deg_le_lem_36.trans (by rw [div_le_one val_fld_2864]; linarith)
    have : (sc.e / sc.T) ^ 4 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one val_fld_2864).2 (by linarith))
    linarith [sc.prop_fld_2020]
  have h_step_hyp_60502 : sc.τ / sc.T ≤ sc.τ / 100 := div_le_div_of_nonneg_left h_le_hyp_8702.le (by norm_num) hT
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have val_fld_4070 : 0 < ((P : ℕ) ^ m) := pow_pos P.2.pos m
  have h_step_hyp_18246 : 2 * ((((P : ℕ) ^ m) : ℕ) : ℝ) ≤ q := by
    have : ((((P : ℕ) ^ m) : ℕ) : ℝ) / q ≤ 1 / 100 := h_dvd_hyp_224.trans (h_step_hyp_60502.trans (by linarith))
    rw [div_le_iff₀ polynomial_rings_eq_lem_1442] at this
    linarith
  have h_le_hyp_9528 : ((P : ℕ) ^ m) ≤ q := by exact_mod_cast (show ((((P : ℕ) ^ m) : ℕ) : ℝ) ≤ q by linarith)
  have h_le_hyp_7776 : ((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) ≤ q := Nat.mul_div_le q ((P : ℕ) ^ m)
  have h_lt_hyp_1706 : q < ((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) + ((P : ℕ) ^ m) := by
    have h1 := Nat.div_add_mod q ((P : ℕ) ^ m)
    have h2 := Nat.mod_lt q val_fld_4070
    omega
  have h_le_hyp_2884 : (q : ℝ) ≤ 2 * (((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) : ℕ) := by
    have : (q : ℝ) < (((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) : ℕ) + (((P : ℕ) ^ m) : ℕ) := by exact_mod_cast h_lt_hyp_1706
    linarith
  have h_ne_zero_hyp_730 : (0 : ℝ) < (((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) : ℕ) := by linarith
  haveI : NeZero ((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) := ⟨by exact_mod_cast h_ne_zero_hyp_730.ne'⟩
  obtain ⟨h_step_hyp_56156, hU', h_le_hyp_8424⟩ := ArtinGaloisNs2810.card_exists_lem_112 w h_le_hyp_9528 X h_eq_hyp_9606 hU
  have h_step_hyp_52740 : (P : ℕ) ^ m ≤ q' := by
    have h_ne_zero_hyp_1986 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
    have : ((((P : ℕ) ^ m) : ℕ) : ℝ) / q' ≤ 1 := h_le_hyp_6428.trans (h_step_hyp_60502.trans (by linarith))
    rw [div_le_one h_ne_zero_hyp_1986] at this
    exact_mod_cast this
  obtain ⟨E', h_step_hyp_4754, hind, matrix_eq_zero_lem_168, h_ideal_hyp_78⟩ := ArtinGaloisNs1420.prime_zmod_eventually_lem w h_eq_hyp_998 (n := m) (q := ((P : ℕ) ^ m * (q / (P : ℕ) ^ m)))
    (q' := q') (Or.inl (Dvd.intro _ rfl)) h_step_hyp_52740 X h_step_hyp_56156 hU'
  have h_step_hyp_60008 : 8 * (Fintype.card w.D : ℝ) ≤ sc.T := by
    linarith [mul_le_mul_of_nonneg_right schemes_curves_mem_lem_272 (show (0 : ℝ) ≤ 8 * Fintype.card w.D by positivity)]
  have t1 : (Fintype.card w.D : ℝ) * ((((P : ℕ) ^ m) : ℕ) : ℝ) / q' ≤ sc.τ / 8 := by
    calc (Fintype.card w.D : ℝ) * ((((P : ℕ) ^ m) : ℕ) : ℝ) / q'
        = (Fintype.card w.D : ℝ) * (((((P : ℕ) ^ m) : ℕ) : ℝ) / q') := by ring
      _ ≤ (Fintype.card w.D : ℝ) * (sc.τ / sc.T) := mul_le_mul_of_nonneg_left h_le_hyp_6428 (by positivity)
      _ ≤ sc.τ / 8 := by
          rw [← mul_div_assoc, div_le_div_iff₀ val_fld_2864 (by norm_num)]
          linarith [mul_le_mul_of_nonneg_left h_step_hyp_60008 h_le_hyp_8702.le]
  have t2 : (Fintype.card w.D : ℝ) * q' / (((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) : ℕ) ≤ sc.τ / 4 := by
    rw [div_le_iff₀ h_ne_zero_hyp_730]
    have := mul_le_mul_of_nonneg_left h_le_hyp_2884 h_le_hyp_8702.le
    linarith
  have matrix_linear_le_lem_2088 : (Fintype.card κ : ℝ) * Fintype.card w.D * ((((P : ℕ) ^ m) : ℕ) : ℝ) / q ≤ sc.τ / 8 := by
    calc (Fintype.card κ : ℝ) * Fintype.card w.D * ((((P : ℕ) ^ m) : ℕ) : ℝ) / q
        = ((Fintype.card κ : ℝ) * Fintype.card w.D) * (((((P : ℕ) ^ m) : ℕ) : ℝ) / q) := by ring
      _ ≤ ((Fintype.card κ : ℝ) * Fintype.card w.D) * (sc.τ / sc.T) :=
          mul_le_mul_of_nonneg_left h_dvd_hyp_224 (by positivity)
      _ ≤ sc.τ / 8 := by
          rw [← mul_div_assoc, div_le_div_iff₀ val_fld_2864 (by norm_num)]
          linarith [mul_le_mul_of_nonneg_left h_dvd_hyp_98 h_le_hyp_8702.le]
  have h_step_hyp_9808 : Loc (fun o k => w.zmodDef_188 1 (h_eq_hyp_9606 k) (fun o' => -w.artinGaloisDef_1058 1 X o') o) :=
    Loc.comp' hU.1 (fun p k => coreArithmeticDef_818 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (p.2 k) (-AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) p.1))
  have h_eq_hyp_606 : Loc (fun o k => w.zmodDef_188 1 (h_step_hyp_56156 k) (fun o' => -w.artinGaloisDef_1058 1 X o') o) :=
    Loc.comp' hU'.1 (fun p k => coreArithmeticDef_818 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (p.2 k) (-AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) p.1))
  have h_eq_hyp_2418 : Function.Injective (fun (z : κ → convexMeasureDef_696 w.D ((P : ℕ) ^ m * (q / (P : ℕ) ^ m))) (k : κ) (j : w.D) => (((z k j).val : ℕ) : ZMod q)) := by
    intro z z' h
    funext k j
    have h1 := congrFun (congrFun h k) j
    simp only at h1
    apply ZMod.val_injective
    have a1 : (((z k j).val : ℕ) : ZMod q).val = (z k j).val :=
      ZMod.val_cast_of_lt ((ZMod.val_lt _).trans_le h_le_hyp_7776)
    have a2 : (((z' k j).val : ℕ) : ZMod q).val = (z' k j).val :=
      ZMod.val_cast_of_lt ((ZMod.val_lt _).trans_le h_le_hyp_7776)
    rw [← a1, ← a2, h1]
  have hΓ : Real.log (Fintype.card (κ → convexMeasureDef_696 w.D q)) ≤ sc.T ^ 2 := by
    simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    have hlq : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
    have h1 := mul_le_mul h_mem_hyp_2636 hq.2 (by positivity) val_fld_2864.le
    have h2 : sc.T * sc.T = sc.T ^ 2 := by ring
    linarith
  have hδ : card_abs_prod_le_lem (fun o => (fun k => w.zmodDef_188 1 (h_eq_hyp_9606 k) (fun o' => -w.artinGaloisDef_1058 1 X o') o) ≠
      fun k j => (((w.zmodDef_188 1 (h_step_hyp_56156 k) (fun o' => -w.artinGaloisDef_1058 1 X o') o j).val : ℕ) : ZMod q)) ≤ sc.T * sc.τ := by
    refine (ArtinGaloisNs1276.convex_measure_eq_of_abs_lem_6 w h_le_hyp_7776 X h_eq_hyp_9606 h_step_hyp_56156 hU').trans ?_
    have matrix_linear_lt_lem_352 : (Fintype.card κ : ℝ) * Fintype.card w.D * q' / (((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) : ℕ) ≤ Fintype.card κ * (sc.τ / 4) := by
      rw [mul_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left t2 (by positivity)
    have : (Fintype.card κ : ℝ) * (sc.τ / 4) ≤ sc.T * (sc.τ / 4) := mul_le_mul_of_nonneg_right h_mem_hyp_2636 (by positivity)
    have h5 := h_le_hyp_8424.trans matrix_linear_le_lem_2088
    have core_arithmetic_eq_lem_23628 : sc.τ ≤ sc.T * sc.τ := le_mul_of_one_le_left h_le_hyp_8702.le (by linarith)
    linarith
  have hdy : dist (w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W fun o k => w.zmodDef_188 1 (h_eq_hyp_9606 k) (fun o' => -w.artinGaloisDef_1058 1 X o') o))
      (w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W fun o k => w.zmodDef_188 1 (h_step_hyp_56156 k) (fun o' => -w.artinGaloisDef_1058 1 X o') o)) ≤ 4 * sc.e / Real.sqrt sc.T := by
    refine (w.artin_galois_le_of_prime_lem_32 P _ _).trans ?_
    rw [← PolynomialRingsNs2332.ArtinGaloisNs760.ArtinGaloisNs1576.combinatorics_graph_eq_of_inj_lem_6 w.W _ h_eq_hyp_2418 (fun o k => w.zmodDef_188 1 (h_step_hyp_56156 k) (fun o' => -w.artinGaloisDef_1058 1 X o') o)]
    exact sqrt_le_of_log_card_lem_2 w sc h_step_hyp_9808 (Loc.comp' h_eq_hyp_606 fun z k j => (((z k j).val : ℕ) : ZMod q)) hδ le_rfl hΓ
  have h_le_hyp_12494 : 1 ≤ Real.sqrt sc.T := Real.one_le_sqrt.2 (by linarith)
  have h_step_hyp_47216 : 4 * sc.e / Real.sqrt sc.T ≤ 4 * sc.e := div_le_self (by positivity) h_le_hyp_12494
  have h_sum_hyp_174 : ∀ i : κ × (L ≃ₐ[ℚ] L), ConvexMeasureNs1910 m (S i.1 i.2) := fun i => by
    obtain ⟨-, -, g', -, -, h_step_hyp_62040⟩ := hS i.1
    exact (h_step_hyp_62040 i.2).1
  have h_val_hyp_138 : ∀ (i : κ × (L ≃ₐ[ℚ] L)) j μ, S i.1 i.2 j μ ≤ 1 := fun i j μ => by
    obtain ⟨-, -, g', -, -, h_step_hyp_62040⟩ := hS i.1
    exact (h_step_hyp_62040 i.2).2.2 j μ
  have h_step_hyp_7524 : ∀ k l τ, k ≠ l → sumIntegralDef m (S k τ) (S l τ) = 0 := by
    intro k l τ artin_galois_exists_lem_838
    have h0 := hdisj k l artin_galois_exists_lem_838
    unfold sumDef_634 at h0
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun τ _ => convex_measure_le_lem_310 _ _ _)).1 h0 τ (Finset.mem_univ _)
  have h_ne_hyp_72 : ∀ k l τ, k ≠ l → AnalyticZeroFree.Cone.matrixMatrixDef_4 (P : ℕ) m (S k τ) (S l τ) = 0 := fun k l τ artin_galois_exists_lem_838 => by
    rw [AnalyticZeroFree.artin_galois_eq_of_prime_lem_82 w.matrix_linear_mem_lem_64 (le_refl _) 
      (ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs2814.ArtinGaloisNs3020.artin_galois_ne_zero_of_prime_lem_10 hc (hS k) hP τ)
      (ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs2814.ArtinGaloisNs3020.artin_galois_ne_zero_of_prime_lem_10 hc (hS l) hP τ)]
    exact h_step_hyp_7524 k l τ artin_galois_exists_lem_838
  have h_step_hyp_49948 : MatrixLinearNs1134 (fun o i => E' i o) := by convert h_step_hyp_4754.1
  have h_step_hyp_47220 := ArtinGaloisAuxNs.convex_measure_eq_lem_124 w h_eq_hyp_998 (fun i : κ × (L ≃ₐ[ℚ] L) => S i.1 i.2) h_sum_hyp_174 h_val_hyp_138 (fun i => matrix_linear_le_lem_662 i.1 i.2) h_ne_hyp_72 (CombinatoricsGraphNs104.convex_measure_eq_lem_7358 (ArtinGaloisNs378.artin_galois_eq_lem_9460 w X h_step_hyp_56156 hU')) E' h_step_hyp_49948 hind
    (fun (i : κ × (L ≃ₐ[ℚ] L)) (z : κ → convexMeasureDef_696 w.D ((P : ℕ) ^ m * (q / (P : ℕ) ^ m))) => w.matrix_linear_exists_lem_470 P m (i.2 • AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (z i.1))) matrix_eq_zero_lem_168
  have hIp := ArtinGaloisAuxNs.artin_galois_prop_of_prime_zmod_lem_20 w h_eq_hyp_998 (fun i : κ × (L ≃ₐ[ℚ] L) => S i.1 i.2) h_sum_hyp_174 h_val_hyp_138 (fun i => matrix_linear_le_lem_662 i.1 i.2) h_ne_hyp_72 (CombinatoricsGraphNs104.convex_measure_eq_lem_7358 (ArtinGaloisNs378.artin_galois_eq_lem_9460 w X h_step_hyp_56156 hU')) E' h_step_hyp_49948
    hind (fun (i : κ × (L ≃ₐ[ℚ] L)) (z : κ → convexMeasureDef_696 w.D ((P : ℕ) ^ m * (q / (P : ℕ) ^ m))) => w.matrix_linear_exists_lem_470 P m (i.2 • AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (z i.1))) matrix_eq_zero_lem_168
  refine ⟨fun i o => E' ((), i.2) o + w.matrix_linear_exists_lem_470 P m (i.2 • AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (w.zmodDef_188 1 (h_step_hyp_56156 i.1) (fun o' => -w.artinGaloisDef_1058 1 X o') o)),
    E', ?_, ?_, ?_, ?_⟩
  · have h := artin_galois_eq_of_prime_zmod_lem_44 w h_ideal_hyp_78 h_le_hyp_8424
    exact ⟨h.1, fun α τ' => (h.2 α τ').trans (by linarith)⟩
  · exact ⟨h_step_hyp_4754.1, fun α τ' => (h_step_hyp_4754.2 α τ').trans (by linarith)⟩
  · refine (artin_galois_le_lem_1042 _ _ _
      (w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W fun o k => w.zmodDef_188 1 (h_step_hyp_56156 k) (fun o' => -w.artinGaloisDef_1058 1 X o') o)) ?_).trans ?_
    · simp only [Finset.sum_apply]
      exact h_step_hyp_47220
    · have h_step_hyp_55402 : (8 : ℝ) ≤ sc.T ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 2)
      linarith [mul_le_mul_of_nonneg_left h_step_hyp_55402 he0.le]
  · refine (abs_le_lem_1808 _ _ _ hIp).trans ?_
    have hnb := convex_measure_le_lem_1508 w P (fun i : κ × (L ≃ₐ[ℚ] L) => S i.1 i.2) h_sum_hyp_174 h_val_hyp_138 _ matrix_eq_zero_lem_168
    have diff_on_diff_exists_lem_8 : (m : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T := by
      obtain ⟨-, h_step_hyp_49020⟩ := sc.computable_exists_lem_38 P hP
      have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
      have h_ne_zero_hyp_608 : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg hP1
      have h_eq_hyp_1020 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by linarith) h_step_hyp_49020
      have hmn' : (m : ℝ) ≤ sc.n := by exact_mod_cast hmn
      calc (m : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.n * Real.log ((P : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hmn' h_ne_zero_hyp_608
        _ ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left h_eq_hyp_1020 (by positivity)
        _ ≤ sc.T := sc.log_le_fld_60
    have hsq : Real.sqrt ((m : ℝ) * Real.log ((P : ℕ) : ℝ)) ≤ Real.sqrt sc.T := Real.sqrt_le_sqrt diff_on_diff_exists_lem_8
    have h_step_hyp_8424 : (Fintype.card (κ × (L ≃ₐ[ℚ] L)) : ℝ) = Fintype.card κ * Fintype.card w.D := by
      rw [Fintype.card_prod, Nat.cast_mul, ArtinGaloisNs1748.card_eq_lem_112 w]
    have h_lt_hyp_2200 : norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ fun i : κ × (L ≃ₐ[ℚ] L) => w.combinatoricsGraphDef_32.cone_2 P m (S i.1 i.2)
        (fun o => E' ((), i.2) o + w.matrix_linear_exists_lem_470 P m (i.2 • AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (w.zmodDef_188 1 (h_step_hyp_56156 i.1) (fun o' => -w.artinGaloisDef_1058 1 X o') o)))) ≤
        Fintype.card κ * Fintype.card w.D * Real.sqrt sc.T := by
      rw [← h_step_hyp_8424]
      exact hnb.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
    have h_sum_hyp_338 : 0 < Real.sqrt sc.T := by linarith
    calc _ ≤ (Fintype.card κ * Fintype.card w.D * Real.sqrt sc.T) * (4 * sc.e / Real.sqrt sc.T) :=
          mul_le_mul h_lt_hyp_2200 hdy dist_nonneg (by positivity)
      _ = 4 * (Fintype.card κ * Fintype.card w.D) * sc.e := by field_simp
      _ ≤ sc.e * sc.T ^ 2 := by
          have h_step_hyp_26376 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
          have h4 : 4 * ((Fintype.card κ : ℝ) * Fintype.card w.D) ≤ sc.T ^ 2 := by linarith
          linarith [mul_le_mul_of_nonneg_right h4 he0.le]

end ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs2928
