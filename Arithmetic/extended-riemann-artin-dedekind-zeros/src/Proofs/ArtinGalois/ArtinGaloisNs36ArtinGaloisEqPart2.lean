module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesDepth
public import Proofs.ArtinGalois.ArtinGaloisNs36AbsLe100
public import Proofs.ArtinGalois.ArtinGaloisNs36AbsLe436
public import Proofs.ArtinGalois.ArtinGaloisNs3054ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisAuxNsAuxConvexMeasureEq
public import Proofs.ArtinGalois.ArtinGaloisNs1420PrimeZmodEventually
public import Proofs.ArtinGalois.ArtinGaloisNs2928ArtinGaloisPrime
public import Proofs.ArtinGalois.ArtinGaloisNs2398CombinatoricsGraphLe
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeAbsZmodStruct

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs36
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {c : ℕ} {B : ℝ}
  (R : ArtinGaloisNs36 w sc c B)

theorem artin_galois_eq_lem_2848 {κ : Type} [Fintype κ] [DecidableEq κ] {q q' : ℕ} [NeZero q] [NeZero q']
    (X : towerBound → convexMeasureDef_696 w.D q') (h_eq_hyp_9606 : κ → towerBound → convexMeasureDef_696 w.D q) (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X fun o k => h_eq_hyp_9606 k o)) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X fun o k => w.zmodDef_188 1 (h_eq_hyp_9606 k) (fun o' => -w.artinGaloisDef_1058 1 X o') o) := by
  obtain ⟨hX, hY, hXY⟩ := convex_measure_iff_lem_102.1 hU
  have hs := Indep.wittSubspaceDef_454 hY hXY.symm fun x : convexMeasureDef_696 w.D q' =>
    Equiv.addRight (fun _ : κ => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) q (-core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) x))
  exact convex_measure_iff_lem_102.2 ⟨hX, hs.1, hs.2.symm⟩

set_option maxHeartbeats 800000 in
theorem IsInjProdExistsPred {κ : Type} [Fintype κ] [DecidableEq κ] {m q q' : ℕ} [NeZero q] [NeZero q'] (S : κ → ConvexMeasureNs884 L)
    (hc : 1 ≤ c) (norm_le_lem_26 : 2 ≤ c) (hS : ∀ k, ArtinGaloisNs2378 w sc c B m (S k)) (hsum : ArtinGaloisNs2378 w sc c B m (∑ k, S k))
    (hdisj : ∀ k l, k ≠ l → sumDef_634 m (S k) (S l) = 0) (matrix_linear_le_lem_662 : ∀ k τ j μ, S k τ j μ = 0 ∨ S k τ j μ = 1)
    (hcard : (Fintype.card κ : ℝ) ≤ sc.T ^ (1 / 4 : ℝ)) (hq : ConvexMeasureNs1540 w sc m q) (hq' : ConvexMeasureNs1540 w sc m q')
    (h_step_hyp_62604 : (Fintype.card w.D : ℝ) * q' ≤ sc.τ * q / 8) (X : towerBound → convexMeasureDef_696 w.D q') (h_eq_hyp_9606 : κ → towerBound → convexMeasureDef_696 w.D q)
    (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X fun o k => h_eq_hyp_9606 k o)) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X fun o k => w.zmodDef_188 1 (h_eq_hyp_9606 k) (fun o' => -w.artinGaloisDef_1058 1 X o') o) ∧
      dist ((core_arithmetic_prop_lem_1546 Finset.univ fun k => R.matrix_linear_exists_lem_470 (S k) q (h_eq_hyp_9606 k)) ⊞₂
          IsMvpolyPolyIdealEqZeroPred12 w.W (fun o k => w.zmodDef_188 1 (h_eq_hyp_9606 k) (fun o' => -w.artinGaloisDef_1058 1 X o') o))
        (R.matrix_linear_exists_lem_470 (∑ k, S k) q' X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W (fun o k => w.zmodDef_188 1 (h_eq_hyp_9606 k) (fun o' => -w.artinGaloisDef_1058 1 X o') o)) ≤
        sc.e * sc.T ^ 2 * Fintype.card κ ∧
      tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 Finset.univ fun k => R.matrix_linear_exists_lem_470 (S k) q (h_eq_hyp_9606 k))
               (IsMvpolyPolyIdealEqZeroPred12 w.W (fun o k => w.zmodDef_188 1 (h_eq_hyp_9606 k) (fun o' => -w.artinGaloisDef_1058 1 X o') o)) ≤
        sc.e * sc.T ^ 4 * Fintype.card κ := by
  classical
  have hAU := artin_galois_eq_lem_2848 X h_eq_hyp_9606 hU
  obtain ⟨hX, h_step_hyp_7792, -⟩ := convex_measure_iff_lem_102.1 hU
  have h_step_hyp_24806 : ∀ k, MatrixLinearNs1134 (h_eq_hyp_9606 k) := ((convex_measure_iff_lem_316 (E := h_eq_hyp_9606)).1 h_step_hyp_7792).1
  have h_step_hyp_18626 : Loc (fun o k => w.zmodDef_188 1 (h_eq_hyp_9606 k) (fun o' => -w.artinGaloisDef_1058 1 X o') o) := (convex_measure_iff_lem_102.1 hAU).2.1.1
  have h_card_le_hyp_46 := (convex_measure_iff_lem_102.1 hAU).2.1
  obtain ⟨hm1, hmn, g, h_card_lt_hyp, h_le_hyp_13302, -⟩ := id hsum
  have hn : (CoreArithmeticNs3364.depth sc m).n = m := CoreArithmeticNs3364.artin_galois_eq_lem_5298 hm1 hmn
  obtain ⟨-, hT', matrix_linear_eq_zero_lem_1192, -⟩ := CoreArithmeticNs3364.artin_galois_eq_lem_5818 sc m
  have hT := sc.artin_galois_le_lem_1846
  have he0 := sc.polynomial_rings_lt_lem_40
  have h_le_hyp_8702 := sc.core_arithmetic_lt_lem_244
  have h_ideal_eq_hyp_18 : 0 ≤ sc.e * sc.T ^ 2 := by positivity
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_8
  have hdc := w.finrank_card_le_lem_22
  have h_ne_hyp_148 : 1 ≤ w.artinGaloisDef_1328 := core_arithmetic_eq_lem_3242.trans hdc
  have h_card_hyp_30 : w.artinGaloisDef_1328 ≤ (CoreArithmeticNs3364.depth sc m).T :=
    (le_self_pow₀ h_ne_hyp_148 (by norm_num : (10 : ℕ) ≠ 0)).trans h_card_lt_hyp.2.2.2
  have core_arithmetic_prop_lem_2620 : w.ArtinGaloisNs846 (CoreArithmeticNs3364.depth sc m).ω := h_card_lt_hyp.2.2.1.artin_galois_le_lem_506
  have h_le_hyp_8556 : (Fintype.card κ : ℝ) ≤ sc.T := hcard.trans (by
    calc sc.T ^ (1 / 4 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_log_height_hyp_28 : H (fun o k => w.zmodDef_188 1 (h_eq_hyp_9606 k) (fun o' => -w.artinGaloisDef_1058 1 X o') o) ≤ sc.T ^ 2 := by
    refine (AnalyticZeroFree.log_card_sum_le_lem_20 h_step_hyp_18626).trans ?_
    have diff_on_diff_exists_lem_8 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q))
    have h_card_le_hyp_198 : Real.log (Fintype.card (κ → convexMeasureDef_696 w.D q)) =
        Fintype.card κ * (Fintype.card w.D * Real.log q) := by
      simp [Fintype.card_fun, ZMod.card, Real.log_pow] <;> ring
    rw [h_card_le_hyp_198]
    calc (Fintype.card κ : ℝ) * (Fintype.card w.D * Real.log q) ≤ sc.T * sc.T :=
          mul_le_mul h_le_hyp_8556 hq.2 (by positivity) (by linarith)
      _ = sc.T ^ 2 := by ring
  have hSt : ∀ k τ, ConvexMeasureNs1910 m (S k τ) ∧ ∀ j μ, S k τ j μ ≤ 1 := fun k τ => by
    obtain ⟨-, -, _, -, -, h_mem_hyp_1824⟩ := hS k
    exact ⟨(h_mem_hyp_1824 τ).1, (h_mem_hyp_1824 τ).2.2⟩
  have h_sum_hyp_174 : ∀ i : κ × (L ≃ₐ[ℚ] L), ConvexMeasureNs1910 (CoreArithmeticNs3364.depth sc m).n (S i.1 i.2) := fun i => by
    rw [hn]; exact (hSt i.1 i.2).1
  have hle : ∀ i : κ × (L ≃ₐ[ℚ] L), ∀ j μ, S i.1 i.2 j μ ≤ 1 := fun i => (hSt i.1 i.2).2
  have h_step_hyp_50438 : ∀ i : κ × (L ≃ₐ[ℚ] L), ∀ j μ, S i.1 i.2 j μ = 0 ∨ S i.1 i.2 j μ = 1 := fun i => matrix_linear_le_lem_662 i.1 i.2
  have val_fld_2864 : ArtinGaloisNs2378 w sc c B m (0 : ConvexMeasureNs884 L) :=
    ⟨hm1, hmn, g, h_card_lt_hyp, h_le_hyp_13302, fun τ => ⟨AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs104.ArtinGaloisNs2398.ArtinGaloisNs2282.convex_measure_mem_lem_426 m,
      ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => by simp⟩⟩
  obtain ⟨⟨-, h_mem_hyp_2884⟩, -, -, h_step_hyp_55652, h_le_hyp_10894, -⟩ := h_card_lt_hyp.1
  have h_le_hyp_2972 : 1 ≤ g.β := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans h_step_hyp_55652
  have h_ne_zero_hyp_1696 : 0 < g.β := by linarith
  have h_step_hyp_38728 : 1 ≤ sc.τ * g.β := by
    have := mul_le_mul_of_nonneg_right h_mem_hyp_2884 h_ne_zero_hyp_1696.le
    rwa [inv_mul_cancel₀ h_ne_zero_hyp_1696.ne'] at this
  have h_le_hyp_5008 : 1 ≤ g.β * sc.T := by nlinarith
  have h_le_hyp_10306 : g.β * sc.T ≤ sc.lo := by
    have := pow_le_pow_right₀ h_le_hyp_5008 hc
    rw [pow_one] at this
    exact this.trans h_le_hyp_10894
  have h_step_hyp_23512 : 10 * (Fintype.card w.D : ℝ) ≤ sc.T := by
    have h_step_hyp_48100 := h_card_lt_hyp.2.2.2
    rcases le_or_gt w.artinGaloisDef_1328 10 with h | h
    · nlinarith
    · have h2 : w.artinGaloisDef_1328 ^ 2 ≤ w.artinGaloisDef_1328 ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
  have h_le_hyp_4868 : sc.T ≤ sc.τ * sc.lo := by
    nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_10306 h_le_hyp_8702.le, mul_le_mul_of_nonneg_right h_step_hyp_38728 (by linarith : (0 : ℝ) ≤ sc.T)]
  have h_le_hyp_3136 : 1 ≤ sc.lo := by linarith
  have h_sum_hyp_8 : ∀ P ∈ sc.ω.S, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (CoreArithmeticNs3364.depth sc m).n : ℕ) : ℝ) / q' ≤
      sc.τ / 10 ∧ (P : ℕ) ^ (CoreArithmeticNs3364.depth sc m).n ≤ q' := by
    intro P hP
    have h_step_hyp_49020 : (P : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P hP).2
    have hY : 0 ≤ sc.Y := le_trans (Nat.cast_nonneg _) h_step_hyp_49020
    have h_log_le_hyp_598 : 0 ≤ sc.Y ^ m := pow_nonneg hY m
    have h_step_hyp_1450 : (P : ℝ) ^ m ≤ sc.Y ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) h_step_hyp_49020 m
    have h_ne_zero_hyp_1986 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
    have h1 : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ m ≤ sc.τ * q' := by
      nlinarith [mul_le_mul_of_nonneg_left hq'.1 h_le_hyp_8702.le, mul_le_mul_of_nonneg_left h_le_hyp_4868 h_log_le_hyp_598,
        mul_le_mul_of_nonneg_left h_step_hyp_23512 h_log_le_hyp_598]
    have h2 : sc.Y ^ m ≤ q' := by nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_3136 h_log_le_hyp_598, hq'.1]
    rw [hn]
    push_cast
    constructor
    · rw [div_le_iff₀ h_ne_zero_hyp_1986]
      nlinarith [mul_le_mul_of_nonneg_left h_step_hyp_1450 (by linarith : (0 : ℝ) ≤ Fintype.card w.D)]
    · exact_mod_cast h_step_hyp_1450.trans h2
  have h_card_le_hyp_322 : (Fintype.card w.D : ℝ) * q' / q ≤ sc.τ / 8 := by
    rw [div_le_iff₀ polynomial_rings_eq_lem_1442]; linarith
  have hx := R.prop_fld_2346 m S (fun _ => q) h_eq_hyp_9606 (fun _ => (1 : ℝ≥0)) h_le_hyp_8556 hS (fun _ => hq) h_step_hyp_24806 (fun _ => le_rfl)
  have hx' := R.prop_fld_2346 (ν := Unit) m (fun _ => ∑ k, S k) (fun _ => q') (fun _ => X) (fun _ => (1 : ℝ≥0))
    (by simp; linarith) (fun _ => hsum) (fun _ => hq') (fun _ => hX) (fun _ => le_rfl)
  have hx0 := R.prop_fld_2346 (ν := Unit) m (fun _ => (0 : ConvexMeasureNs884 L)) (fun _ => q') (fun _ => X) (fun _ => (1 : ℝ≥0))
    (by simp; linarith) (fun _ => val_fld_2864) (fun _ => hq') (fun _ => hX) (fun _ => le_rfl)
  have h_subset_hyp_30 : ∀ y : w.W.M.F, (core_arithmetic_prop_lem_1546 (Finset.univ : Finset Unit) fun _ => y) = y := fun y => by simp [core_arithmetic_prop_lem_1546]
  simp only [one_smul] at hx hx' hx0
  rw [h_subset_hyp_30] at hx' hx0
  rw [R.zero] at hx0
  have h_step_hyp_46074 : ∀ (P : Nat.Primes) (E' : Unit × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ (CoreArithmeticNs3364.depth sc m).n))
      (ε : ℝ) (V : Unit → towerBound → 𝓞 L), w.IsPrimeZmodPropPred2 P (CoreArithmeticNs3364.depth sc m).n ε E' V → MatrixLinearNs1134 (fun o i => E' i o) :=
    fun P E' ε V h => by convert h.1 using 2
  have hz : ∀ (P : Nat.Primes) (E' : Unit × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ (CoreArithmeticNs3364.depth sc m).n)),
      MatrixLinearNs1134 (fun o i => E' i o) → ∀ i, w.combinatoricsGraphDef_32.cone_2 P (CoreArithmeticNs3364.depth sc m).n 0 (E' i) = 0 := fun P E' h_exp_le_hyp_114 i =>
    AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs104.ArtinGaloisNs2398.ArtinGaloisNs2282.artin_galois_eq_zero_of_prime_zmod_lem_4 w.combinatoricsGraphDef_32 P _ (((convex_measure_iff_lem_316 (E := E')).1 h_exp_le_hyp_114).1 i)
  have h_card_le_hyp_338 : Fintype.card κ ≤ 1 → ∀ P ∈ sc.ω.S, ∀ [NeZero ((P : ℕ) ^ (CoreArithmeticNs3364.depth sc m).n)], ∃
      (E' : Unit × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ (CoreArithmeticNs3364.depth sc m).n)),
      w.IsPrimeZmodPropPred2 P (CoreArithmeticNs3364.depth sc m).n sc.τ E' (fun _ => w.artinGaloisDef_1058 1 X) ∧
      Indep (fun o i => E' i o) (fun o k => w.zmodDef_188 1 (h_eq_hyp_9606 k) (fun o' => -w.artinGaloisDef_1058 1 X o') o) ∧
      MatrixLinearNs1134 (fun o (i : κ × (L ≃ₐ[ℚ] L)) => E' ((), i.2) o +
        w.matrix_linear_exists_lem_470 P (CoreArithmeticNs3364.depth sc m).n (i.2 • core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (w.zmodDef_188 1 (h_eq_hyp_9606 i.1) (fun o' => -w.artinGaloisDef_1058 1 X o') o))) ∧
      w.IsPrimeZmodPropPred2 P (CoreArithmeticNs3364.depth sc m).n sc.τ
        (fun i o => E' ((), i.2) o + w.matrix_linear_exists_lem_470 P (CoreArithmeticNs3364.depth sc m).n
          (i.2 • core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (w.zmodDef_188 1 (h_eq_hyp_9606 i.1) (fun o' => -w.artinGaloisDef_1058 1 X o') o)))
        (fun k => w.artinGaloisDef_1058 1 (h_eq_hyp_9606 k)) := by
    intro h1 P hP _
    have hSp : P ∈ w.IsMultiplicativeSpectrumPoint := core_arithmetic_prop_lem_2620 hP
    obtain ⟨he1, h_eq_hyp_1520⟩ := h_sum_hyp_8 P hP
    obtain ⟨E', h_step_hyp_4754, h_step_hyp_32990, matrix_eq_zero_lem_168, h_ideal_hyp_78⟩ :=
      ArtinGaloisNs1420.prime_zmod_eventually_lem w hSp (n := (CoreArithmeticNs3364.depth sc m).n) (Or.inr h1) h_eq_hyp_1520 X h_eq_hyp_9606 hU
    exact ⟨E', ⟨h_step_hyp_4754.1, fun α τ' => (h_step_hyp_4754.2 α τ').trans (by linarith)⟩, h_step_hyp_32990, matrix_eq_zero_lem_168,
      ⟨h_ideal_hyp_78.1, fun α τ' => (h_ideal_hyp_78.2 α τ').trans (by linarith)⟩⟩
  have hN : norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ fun k => R.matrix_linear_exists_lem_470 (S k) q (h_eq_hyp_9606 k)) ≤ Fintype.card κ * (sc.T / 2) := by
    refine (AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs3054.sum_le_lem_1500 w _ _).trans ?_
    have h1 : ∀ k, norm_integral_eq_of_measurable_lem (R.matrix_linear_exists_lem_470 (S k) q (h_eq_hyp_9606 k)) ≤ sc.T / 2 := fun k => by
      have h2 := R.card_le_lem_448 hc norm_le_lem_26 (hS k) hq (h_step_hyp_24806 k)
      have h3 : 0 ≤ norm_integral_eq_of_measurable_lem (R.matrix_linear_exists_lem_470 (S k) q (h_eq_hyp_9606 k)) := dist_nonneg
      nlinarith
    calc ∑ k ∈ Finset.univ, norm_integral_eq_of_measurable_lem (R.matrix_linear_exists_lem_470 (S k) q (h_eq_hyp_9606 k)) ≤ ∑ _k ∈ (Finset.univ : Finset κ), sc.T / 2 :=
          Finset.sum_le_sum fun k _ => h1 k
      _ = Fintype.card κ * (sc.T / 2) := by simp
  have val_fld_4070 : norm_integral_eq_of_measurable_lem (0 : w.W.M.F) ≤ Fintype.card κ * (sc.T / 2) := by
    rw [norm_integral_eq_of_measurable_lem, dist_self]; positivity
  have h_le_hyp_3254 : 0 ≤ sc.e * sc.T ^ 3 := by positivity
  have h_le_hyp_7216 : sc.e * sc.T ^ 2 ≤ sc.e * sc.T ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ sc.T by linarith) h_ideal_eq_hyp_18]
  refine ⟨hAU, ?_, ?_⟩
  · rcases Nat.lt_or_ge (Fintype.card κ) 2 with h2 | h2
    · rcases Nat.eq_zero_or_pos (Fintype.card κ) with h0 | h0
      · haveI : IsEmpty κ := Fintype.card_eq_zero_iff.1 h0
        simp [core_arithmetic_prop_lem_1546, R.zero]
      · have h1 : Fintype.card κ ≤ 1 := by omega
        have key : dist ((core_arithmetic_prop_lem_1546 Finset.univ fun k => R.matrix_linear_exists_lem_470 (S k) q (h_eq_hyp_9606 k)) ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.W (fun o k => w.zmodDef_188 1 (h_eq_hyp_9606 k) (fun o' => -w.artinGaloisDef_1058 1 X o') o))
            (R.matrix_linear_exists_lem_470 (∑ k, S k) q' X ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.W (fun o k => w.zmodDef_188 1 (h_eq_hyp_9606 k) (fun o' => -w.artinGaloisDef_1058 1 X o') o)) ≤ 0 + sc.e * sc.T ^ 2 := by
            refine artin_galois_prop_lem_1084 h_card_hyp_30 core_arithmetic_prop_lem_2620 hx hx' h_step_hyp_18626 h_step_hyp_18626 h_log_height_hyp_28 h_log_height_hyp_28 le_rfl le_rfl ?_
            intro P hP
            have hSp : P ∈ w.IsMultiplicativeSpectrumPoint := core_arithmetic_prop_lem_2620 hP
            haveI : NeZero ((P : ℕ) ^ (CoreArithmeticNs3364.depth sc m).n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
            obtain ⟨E', h_step_hyp_4754, h_step_hyp_32990, matrix_eq_zero_lem_168, h_ideal_hyp_78⟩ := h_card_le_hyp_338 h1 P hP
            refine ⟨_, E', h_ideal_hyp_78, h_step_hyp_4754, ?_⟩
            have hc' := ArtinGaloisAuxNs.convex_measure_eq_lem_124 w   hSp (fun i => S i.1 i.2) h_sum_hyp_174 hle h_step_hyp_50438 (fun k l _ artin_galois_exists_lem_838 => absurd (Fintype.card_le_one_iff.1 h1 k l) artin_galois_exists_lem_838) h_card_le_hyp_46 E' (h_step_hyp_46074 P E' _ _ h_step_hyp_4754)
              h_step_hyp_32990 (fun i a => w.matrix_linear_exists_lem_470 P (CoreArithmeticNs3364.depth sc m).n (i.2 • core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (a i.1))) matrix_eq_zero_lem_168
            simp only [one_smul, Finset.sum_apply]
            exact (dist_eq_zero.2 hc').le
        simp only [one_smul] at key
        have hk : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast h0
        calc _ ≤ 0 + sc.e * sc.T ^ 2 := key
          _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hk h_ideal_eq_hyp_18]
    · have key : dist ((core_arithmetic_prop_lem_1546 Finset.univ fun k => R.matrix_linear_exists_lem_470 (S k) q (h_eq_hyp_9606 k)) ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.W (fun o k => w.zmodDef_188 1 (h_eq_hyp_9606 k) (fun o' => -w.artinGaloisDef_1058 1 X o') o))
            (R.matrix_linear_exists_lem_470 (∑ k, S k) q' X ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.W (fun o k => w.zmodDef_188 1 (h_eq_hyp_9606 k) (fun o' => -w.artinGaloisDef_1058 1 X o') o)) ≤ sc.e * sc.T ^ 2 + sc.e * sc.T ^ 2 := by
          refine artin_galois_prop_lem_1084 h_card_hyp_30 core_arithmetic_prop_lem_2620 hx hx' h_step_hyp_18626 h_step_hyp_18626 h_log_height_hyp_28 h_log_height_hyp_28 le_rfl le_rfl ?_
          intro P hP
          obtain ⟨E, E', hE, h_exp_le_hyp_114, hd, -⟩ :=
            ArtinGaloisNs2928.artin_galois_prop_of_prime_card_lem_4 S hc hS hsum hdisj matrix_linear_le_lem_662 hcard h2 hq hq' h_step_hyp_62604 X h_eq_hyp_9606 hU P hP
          refine ⟨E, E', hE, h_exp_le_hyp_114, ?_⟩
          simp only [one_smul]
          exact hd
      simp only [one_smul] at key
      have hk : (2 : ℝ) ≤ Fintype.card κ := by exact_mod_cast h2
      calc _ ≤ sc.e * sc.T ^ 2 + sc.e * sc.T ^ 2 := key
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hk h_ideal_eq_hyp_18]
  · rcases Nat.lt_or_ge (Fintype.card κ) 2 with h2 | h2
    · rcases Nat.eq_zero_or_pos (Fintype.card κ) with h0 | h0
      · haveI : IsEmpty κ := Fintype.card_eq_zero_iff.1 h0
        simp [core_arithmetic_prop_lem_1546]
      · have h1 : Fintype.card κ ≤ 1 := by omega
        have key : 0 - sc.e * sc.T ^ 3 * (Fintype.card κ * (sc.T / 2) + 1) ≤ tensorLiouvilleDef_126 ((core_arithmetic_prop_lem_1546 Finset.univ fun k => R.matrix_linear_exists_lem_470 (S k) q (h_eq_hyp_9606 k)) ⊞₂ (0 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.W (fun o k => w.zmodDef_188 1 (h_eq_hyp_9606 k) (fun o' => -w.artinGaloisDef_1058 1 X o') o)) ((0 : w.W.M.F) ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.W (fun o k => w.zmodDef_188 1 (h_eq_hyp_9606 k) (fun o' => -w.artinGaloisDef_1058 1 X o') o)) ∧
            tensorLiouvilleDef_126 ((core_arithmetic_prop_lem_1546 Finset.univ fun k => R.matrix_linear_exists_lem_470 (S k) q (h_eq_hyp_9606 k)) ⊞₂ (0 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.W (fun o k => w.zmodDef_188 1 (h_eq_hyp_9606 k) (fun o' => -w.artinGaloisDef_1058 1 X o') o)) ((0 : w.W.M.F) ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.W (fun o k => w.zmodDef_188 1 (h_eq_hyp_9606 k) (fun o' => -w.artinGaloisDef_1058 1 X o') o)) ≤ 0 + sc.e * sc.T ^ 3 * (Fintype.card κ * (sc.T / 2) + 1) := by
            refine artin_galois_prop_lem_582 h_card_hyp_30 core_arithmetic_prop_lem_2620 hx hx0 h_step_hyp_18626 h_step_hyp_18626 h_log_height_hyp_28 h_log_height_hyp_28 zero_le_one le_rfl hN val_fld_4070 ?_
            intro P hP
            have hSp : P ∈ w.IsMultiplicativeSpectrumPoint := core_arithmetic_prop_lem_2620 hP
            haveI : NeZero ((P : ℕ) ^ (CoreArithmeticNs3364.depth sc m).n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
            obtain ⟨E', h_step_hyp_4754, h_step_hyp_32990, matrix_eq_zero_lem_168, h_ideal_hyp_78⟩ := h_card_le_hyp_338 h1 P hP
            refine ⟨_, E', h_ideal_hyp_78, h_step_hyp_4754, ?_⟩
            have hc' := ArtinGaloisAuxNs.artin_galois_prop_of_prime_zmod_lem_20     w hSp (fun i => S i.1 i.2) h_sum_hyp_174 hle h_step_hyp_50438 (fun k l _ artin_galois_exists_lem_838 => absurd (Fintype.card_le_one_iff.1 h1 k l) artin_galois_exists_lem_838) h_card_le_hyp_46 E'
              (h_step_hyp_46074 P E' _ _ h_step_hyp_4754) h_step_hyp_32990 (fun i a => w.matrix_linear_exists_lem_470 P (CoreArithmeticNs3364.depth sc m).n (i.2 • core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (a i.1))) matrix_eq_zero_lem_168
            simp only [Pi.zero_apply, hz P E' (h_step_hyp_46074 P E' _ _ h_step_hyp_4754), AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs104.ArtinGaloisNs2398.ArtinGaloisNs2282.convex_measure_eq_zero_lem_460,
              CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, CoreArithmeticNs3666.convex_measure_eq_lem_2852, CoreArithmeticNs3666.convex_measure_eq_lem_2438, one_smul]
            erw [CoreArithmeticNs3666.convex_measure_eq_lem_2852, CoreArithmeticNs3666.convex_measure_eq_lem_2438]
            exact ⟨hc'.ge, hc'.le⟩
        simp only [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, CoreArithmeticNs3666.convex_measure_eq_lem_2852, CoreArithmeticNs3666.convex_measure_eq_lem_2438, one_smul] at key
        have hk : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast h0
        have hfin : Fintype.card κ * (sc.T / 2) + 1 ≤ sc.T * Fintype.card κ := by nlinarith
        calc _ ≤ 0 + sc.e * sc.T ^ 3 * (Fintype.card κ * (sc.T / 2) + 1) := key.2
          _ ≤ sc.e * sc.T ^ 3 * (sc.T * Fintype.card κ) := by nlinarith [mul_le_mul_of_nonneg_left hfin h_le_hyp_3254]
          _ = _ := by ring
    · have key : -(sc.e * sc.T ^ 2) - sc.e * sc.T ^ 3 * (Fintype.card κ * (sc.T / 2) + 1) ≤ tensorLiouvilleDef_126 ((core_arithmetic_prop_lem_1546 Finset.univ fun k => R.matrix_linear_exists_lem_470 (S k) q (h_eq_hyp_9606 k)) ⊞₂ (0 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.W (fun o k => w.zmodDef_188 1 (h_eq_hyp_9606 k) (fun o' => -w.artinGaloisDef_1058 1 X o') o)) ((0 : w.W.M.F) ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.W (fun o k => w.zmodDef_188 1 (h_eq_hyp_9606 k) (fun o' => -w.artinGaloisDef_1058 1 X o') o)) ∧
            tensorLiouvilleDef_126 ((core_arithmetic_prop_lem_1546 Finset.univ fun k => R.matrix_linear_exists_lem_470 (S k) q (h_eq_hyp_9606 k)) ⊞₂ (0 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.W (fun o k => w.zmodDef_188 1 (h_eq_hyp_9606 k) (fun o' => -w.artinGaloisDef_1058 1 X o') o)) ((0 : w.W.M.F) ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.W (fun o k => w.zmodDef_188 1 (h_eq_hyp_9606 k) (fun o' => -w.artinGaloisDef_1058 1 X o') o)) ≤ sc.e * sc.T ^ 2 + sc.e * sc.T ^ 3 * (Fintype.card κ * (sc.T / 2) + 1) := by
          refine artin_galois_prop_lem_582 h_card_hyp_30 core_arithmetic_prop_lem_2620 hx hx0 h_step_hyp_18626 h_step_hyp_18626 h_log_height_hyp_28 h_log_height_hyp_28 zero_le_one le_rfl hN val_fld_4070 ?_
          intro P hP
          obtain ⟨E, E', hE, h_exp_le_hyp_114, -, hip⟩ :=
            ArtinGaloisNs2928.artin_galois_prop_of_prime_card_lem_4 S hc hS hsum hdisj matrix_linear_le_lem_662 hcard h2 hq hq' h_step_hyp_62604 X h_eq_hyp_9606 hU P hP
          refine ⟨E, E', hE, h_exp_le_hyp_114, ?_⟩
          simp only [Pi.zero_apply, hz P E' (h_step_hyp_46074 P E' _ _ h_exp_le_hyp_114), AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs104.ArtinGaloisNs2398.ArtinGaloisNs2282.convex_measure_eq_zero_lem_460,
            CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, CoreArithmeticNs3666.convex_measure_eq_lem_2852, CoreArithmeticNs3666.convex_measure_eq_lem_2438, one_smul]
          erw [CoreArithmeticNs3666.convex_measure_eq_lem_2852, CoreArithmeticNs3666.convex_measure_eq_lem_2438]
          exact abs_le.1 hip
      simp only [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, CoreArithmeticNs3666.convex_measure_eq_lem_2852, CoreArithmeticNs3666.convex_measure_eq_lem_2438, one_smul] at key
      have hk : (2 : ℝ) ≤ Fintype.card κ := by exact_mod_cast h2
      have hfin : Fintype.card κ * (sc.T / 2) + 2 ≤ sc.T * Fintype.card κ := by nlinarith
      calc _ ≤ sc.e * sc.T ^ 2 + sc.e * sc.T ^ 3 * (Fintype.card κ * (sc.T / 2) + 1) := key.2
        _ ≤ sc.e * sc.T ^ 3 * (sc.T * Fintype.card κ) := by nlinarith [mul_le_mul_of_nonneg_left hfin h_le_hyp_3254]
        _ = _ := by ring

end ArtinDedekindLSeries.ArtinGaloisNs36
