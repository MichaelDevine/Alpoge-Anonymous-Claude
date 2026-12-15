module
public import Proofs.ConvexMeasure.FullAbsSumZmod
public import Proofs.ConvexMeasure.CoreArithmeticNs32PrimeZmod54
public import Proofs.MatrixLinear.CoreArithmeticNs32MatrixLinearEq
public import Proofs.ConvexMeasure.IsSaturatedConvexMeasure896
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs2154ConvexMeasure376

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs828
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.Full

def convexMeasureDef_716 (g : CoreArithmeticNs2422) (f : ℕ → ℕ) (r m k : ℕ) : Fin 3 → Unit × Fin (r + 1) → ℕ → ℝ → ℝ≥0 :=
  Fin.cons (fun α => IsZmodLtPred12 g f r m α) fun _ => fun α => IsConvexMeasureLtPred32 g f r k α

theorem convex_measure_eq_lem_646 (g : CoreArithmeticNs2422) (f : ℕ → ℕ) (r m k : ℕ) :
    convexMeasureDef_716 g f r m k 0 = fun α => IsZmodLtPred12 g f r m α := rfl

theorem convex_measure_eq_lem_3982 (g : CoreArithmeticNs2422) (f : ℕ → ℕ) (r m k : ℕ) :
    convexMeasureDef_716 g f r m k 1 = fun α => IsConvexMeasureLtPred32 g f r k α := rfl

theorem convex_measure_eq_lem_5378 (g : CoreArithmeticNs2422) (f : ℕ → ℕ) (r m k : ℕ) :
    convexMeasureDef_716 g f r m k 2 = fun α => IsConvexMeasureLtPred32 g f r k α := rfl

theorem zmod_eq_lem_26 {P a b : ℕ} (ha : a < P) (hb : b < P) (h : ((a : ZMod P)) = b) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

theorem convex_measure_eq_lem_3832 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (t : ℝ≥0) : ConvexMeasureNs1910 n (t • a) := by
  obtain ⟨h1, ⟨B, h2⟩, h3, h4⟩ := ha
  refine ⟨fun j => by rw [Pi.smul_apply]; exact (h1 j).const_smul _, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_,
    fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (h2 j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (h3 j μ) (by positivity)
  · rw [Pi.smul_apply, h4 j hj, _root_.smul_zero]

open Classical in
theorem convex_measure_eq_of_prime_zmod_lem_14 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {g : CoreArithmeticNs2422} {f : ℕ → ℕ} {n r m k : ℕ} (artin_galois_eq_lem_782 : m + k = r) (hn : 1 ≤ n)
    {ϖ : ℝ≥0} (hϖ : ϖ ≠ 0) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (h_poly_hyp_56 : r < (P : ℕ))
    (h_step_hyp_50300 : IsSaturated.CoreArithmeticNs2290 (P : ℕ) n ϖ (absSumZmodDef g f)) (h_sum_hyp_174 : ∀ j μ, IsSumLtPred18 g f j μ = IsSaturated.propIndicator (absSumZmodDef g f) j μ)
    (hst : ∀ i α, ConvexMeasureNs1910 n (convexMeasureDef_716 g f r m k i α))
    (E : towerBound → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) (hE : MatrixLinearNs1134 E) :
    primeZmodDef_58 n ϖ m k g f P (zmodPrimeZmodDef_6 k m E) = (3 : ℝ≥0) • ((((3 : ℕ) : ℝ≥0) * ϖ)⁻¹ •
            zmodDef_6 (P : ℕ) (Finset.univ.image fun i => Node2.IsSubmoduleIffPred (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i)))
              (CoreArithmeticNs32.zmodPrimeZmodDef_4 (w := w) P n ![0, 1, 2] injAbsDef_2 ϖ (fun i => mvpolyPolyDef_574 (injAbsDef_2 i)) 0 (convexMeasureDef_716 g f r m k) E)
              (CoreArithmeticNs32.primeZmodDef_54 (P : ℕ) (1, 0))) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  set Z : towerBound → Fin (r + 1) → ZMod ((P : ℕ) ^ n) := fun o l => E o ((), l) with h_step_hyp_32496
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z :=
    PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hE (Equiv.arrowCongr (Equiv.punitProd (Fin (r + 1))) (Equiv.refl _))
  have hc : (3 : ℝ≥0) * (((3 : ℕ) : ℝ≥0) * ϖ)⁻¹ = ϖ⁻¹ := by
    rw [mul_inv, ← mul_assoc, Nat.cast_ofNat, mul_inv_cancel₀ (by norm_num), one_mul]
  rw [smul_smul, hc]
  unfold primeZmodDef_58
  rw [dif_pos h7]
  have hsub := IsSaturated.convex_measure_eq_of_zmod_lem_196 (w.sys P h7) w.matrix_linear_mem_lem_64 h_poly_hyp_56 hn h_step_hyp_50300 artin_galois_eq_lem_782 IsConvexMeasureExistsPred82 (ϖ := ϖ)
  rw [show (fun o (i : Fin (m + 1)) => zmodPrimeZmodDef_6 k m E o ((), i)) = fun ω => IsSaturated.core_arithmetic_prop_lem_12 r k m (Z ω) from rfl, hsub]
  have hP2 : (P : ℕ) ≠ 2 := by omega
  have h_step_hyp_6472 : (Finset.univ.image fun i => Node2.IsSubmoduleIffPred (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i))) =
      {((0 : ZMod P) : OnePoint (ZMod P)), ((1 : ZMod P) : OnePoint (ZMod P)), ((2 : ZMod P) : OnePoint (ZMod P))} := by
    ext u
    simp [Fin.exists_fin_succ, Node2.IsSubmoduleIffPred, eq_comm]
  have matrix_linear_exists_lem_288 : CoreArithmeticNs32.primeZmodDef_54 (P : ℕ) (1, 0) = OnePoint.infty := by
    simp [CoreArithmeticNs32.primeZmodDef_54]
  have hn3 : IsSaturated.primeDef_168 (P : ℕ) = {((-1 : ZMod P) : OnePoint (ZMod P)), ((-2 : ZMod P) : OnePoint (ZMod P)),
      OnePoint.infty} := by
    unfold IsSaturated.primeDef_168
    simp [Node2.IsSubmoduleIffPred]
  have h0 : Node2.IsSubmoduleIffPred (P : ℕ) (some 0) = ((0 : ZMod P) : OnePoint (ZMod P)) := by
    simp [Node2.IsSubmoduleIffPred]
  have hch : ∀ j u : Fin 3, Node2.IsSubmoduleIffPred (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) j)) =
      Node2.IsSubmoduleIffPred (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) u)) → j = u := by
    intro j u h
    simp only [Node2.IsSubmoduleIffPred, OnePoint.some_eq_iff] at h
    have h' : (((![0, 1, 2] : Fin 3 → ℕ) j : ℕ) : ZMod P) = (((![0, 1, 2] : Fin 3 → ℕ) u : ℕ) : ZMod P) := by
      fin_cases j <;> fin_cases u <;> simpa using h
    have hlt : ∀ v : Fin 3, (![0, 1, 2] : Fin 3 → ℕ) v < (P : ℕ) := by
      intro v; fin_cases v <;> simp <;> omega
    have := zmod_eq_lem_26 (hlt j) (hlt u) h'
    fin_cases j <;> fin_cases u <;> simp_all
  have val_fld_5684 : ∀ u : Fin 3, CoreArithmeticNs32.zmodPrimeZmodDef_4 (w := w) P n ![0, 1, 2] injAbsDef_2 ϖ (fun i => mvpolyPolyDef_574 (injAbsDef_2 i)) 0
      (convexMeasureDef_716 g f r m k) E (Node2.IsSubmoduleIffPred (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) u))) =
      (ϖ * mvpolyPolyDef_574 (injAbsDef_2 u)) • IsAbsZmodPropPred8 (w.sys P h7) n (CoreArithmeticNs32.IsZmodEqPred6 0 (convexMeasureDef_716 g f r m k u) ()) Z (injAbsDef_2 u) := by
    intro u
    have hex : ∃ i, Node2.IsSubmoduleIffPred (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i)) =
        Node2.IsSubmoduleIffPred (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) u)) := ⟨u, rfl⟩
    unfold CoreArithmeticNs32.zmodPrimeZmodDef_4
    rw [dif_pos hex]
    have hcu := hch _ _ hex.choose_spec
    rw [hcu]
    simp only [Pi.zero_apply]
    unfold CoreArithmeticNs32.primeZmodDef_48
    rw [dif_pos h7, Finset.univ_unique, convex_measure_mem_lem_64]
  have h_step_hyp_1180 : ∀ u : Fin 3, u ≠ 0 → ((ϖ * mvpolyPolyDef_574 (injAbsDef_2 u)) • CoreArithmeticNs32.IsZmodEqPred6 (r := r) 0 (convexMeasureDef_716 g f r m k u) () :
      AbsAbsStruct r) = IsSaturated.core_arithmetic_eq_lem_18000 r k (ϖ • IsSaturated.zmodDef_272 (m := m) (fun i => 3 * (m - i)) (absSumZmodDef g f)) := by
    intro u hu
    funext i j μ
    have hi := i.isLt
    have hu' : convexMeasureDef_716 g f r m k u = fun α => IsConvexMeasureLtPred32 g f r k α := by
      fin_cases u
      · exact absurd rfl hu
      · rfl
      · rfl
    have hcu : mvpolyPolyDef_574 (injAbsDef_2 u) = 3 := by
      fin_cases u
      · exact absurd rfl hu
      · rfl
      · rfl
    rw [hu', hcu]
    · by_cases hik : (i : ℕ) < k
      · have h1 : ¬ (k ≤ (i : ℕ) ∧ (i : ℕ) - k ≤ m) := fun h => by omega
        simp only [CoreArithmeticNs32.IsZmodEqPred6, Pi.smul_apply, smul_eq_mul, IsConvexMeasureLtPred32, if_pos hik, IsSaturated.core_arithmetic_eq_lem_18000, dif_neg h1,
          Pi.zero_apply, mul_zero]
      · have h1 : k ≤ (i : ℕ) ∧ (i : ℕ) - k ≤ m := ⟨by omega, by omega⟩
        simp only [CoreArithmeticNs32.IsZmodEqPred6, Pi.smul_apply, smul_eq_mul, IsConvexMeasureLtPred32, if_neg hik, IsSaturated.core_arithmetic_eq_lem_18000, dif_pos h1,
          IsSaturated.zmodDef_272, nsmul_eq_mul, h_sum_hyp_174, add_zero]
        rw [show m - ((i : ℕ) - k) = r - (i : ℕ) by omega]
        simp
        push_cast
        ring
  have h_le_hyp_3322 : ((ϖ * mvpolyPolyDef_574 (injAbsDef_2 0)) • CoreArithmeticNs32.IsZmodEqPred6 (r := r) 0 (convexMeasureDef_716 g f r m k 0) () : AbsAbsStruct r) =
      ϖ • IsSaturated.zmodDef_272 (m := r) (fun i => if (i : ℕ) ≤ m then 4 * (r - i) else 0) (absSumZmodDef g f) := by
    funext i j μ
    simp only [convex_measure_eq_lem_646]
    by_cases core_arithmetic_eq_of_has_deriv_lem : (i : ℕ) ≤ m
    · simp only [CoreArithmeticNs32.IsZmodEqPred6, Pi.smul_apply, smul_eq_mul, IsZmodLtPred12, if_neg (not_lt.mpr core_arithmetic_eq_of_has_deriv_lem), if_pos core_arithmetic_eq_of_has_deriv_lem,
        IsSaturated.zmodDef_272, nsmul_eq_mul, h_sum_hyp_174, add_zero, mvpolyPolyDef_574, injAbsDef_2]
      simp
      push_cast
      ring
    · have hmi : m < (i : ℕ) := by omega
      simp only [CoreArithmeticNs32.IsZmodEqPred6, Pi.smul_apply, smul_eq_mul, IsZmodLtPred12, if_pos hmi, if_neg core_arithmetic_eq_of_has_deriv_lem,
        IsSaturated.zmodDef_272, Pi.zero_apply, mul_zero, zero_smul]
  have hT : ∀ u : Fin 3, IsConvexMeasureEqPred56 n (CoreArithmeticNs32.IsZmodEqPred6 (r := r) 0 (convexMeasureDef_716 g f r m k u) ()) :=
    fun u i => convex_measure_eq_lem_3832 (hst u ((), i)) _
  have h_le_hyp_7274 : ((-1 : ZMod P) : OnePoint (ZMod P)) ≠ ((-2 : ZMod P) : OnePoint (ZMod P)) := by
    intro h
    have h' : (-1 : ZMod P) = -2 := OnePoint.coe_injective h
    have h'' : (1 : ZMod P) = 0 := by linear_combination h'
    exact one_ne_zero h''
  rw [h_step_hyp_6472, matrix_linear_exists_lem_288, CoreArithmeticNs32.zmod_eq_lem_1128 (P : ℕ) hP2 _ _ ?_ ?_ ?_, hn3, h0]
  · rw [show ((2 : ZMod P) : OnePoint (ZMod P)) = Node2.IsSubmoduleIffPred (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 2)) by
      simp [Node2.IsSubmoduleIffPred], val_fld_5684 2, ← convex_measure_eq_lem_6202 (w.sys P h7) (hT 2) _ IsConvexMeasureExistsPred82, h_step_hyp_1180 2 (by decide)]
    unfold IsSaturated.primeDef_210
    simp [Node2.IsSubmoduleIffPred, h_le_hyp_7274]
    rfl
  · rw [show ((1 : ZMod P) : OnePoint (ZMod P)) = Node2.IsSubmoduleIffPred (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 1)) by
      simp [Node2.IsSubmoduleIffPred], val_fld_5684 1, ← convex_measure_eq_lem_6202 (w.sys P h7) (hT 1) _ IsConvexMeasureExistsPred82, h_step_hyp_1180 1 (by decide)]
    unfold IsSaturated.primeDef_210
    simp [Node2.IsSubmoduleIffPred]
    rfl
  · rw [show ((0 : ZMod P) : OnePoint (ZMod P)) = Node2.IsSubmoduleIffPred (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 0)) by
      simp [Node2.IsSubmoduleIffPred], val_fld_5684 0, ← convex_measure_eq_lem_6202 (w.sys P h7) (hT 0) _ IsConvexMeasureExistsPred82, h_le_hyp_3322]
    unfold IsSaturated.primeDef_210
    simp [Node2.IsSubmoduleIffPred]
    rfl


theorem convex_measure_le_lem_3090 {Θ T : ℝ} (hΘ : 0 ≤ Θ) (h : Θ ^ 3000 ≤ T) : Θ ^ 3 ≤ T ^ (1 / 1000 : ℝ) := by
  have h1 : (Θ ^ 3) ^ (1000 : ℕ) ≤ T := by rw [← pow_mul]; simpa using h
  calc Θ ^ 3 = ((Θ ^ 3) ^ (1000 : ℕ)) ^ ((1000 : ℕ) : ℝ)⁻¹ :=
        (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
    _ ≤ T ^ ((1000 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) h1 (by positivity)
    _ = T ^ (1 / 1000 : ℝ) := by norm_num

theorem convex_measure_le_lem_3122 (sc : CoreArithmeticNs3364) (h2 : 2 ≤ sc.T ^ (1 / 1000 : ℝ)) :
    ConvexMeasureNs1482.tendstoDef sc 5 ≤ ConvexMeasureNs1482.tendstoDef sc 6 / 2 := by
  have val_fld_2864 : 0 < sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have val_fld_5822 : 1 ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have hsplit : ConvexMeasureNs1482.tendstoDef sc 5 = ConvexMeasureNs1482.tendstoDef sc 6 * (sc.T ^ ((1 / 3 : ℝ) ^ 5 - (1 / 3 : ℝ) ^ 6))⁻¹ := by
    unfold ConvexMeasureNs1482.tendstoDef
    rw [← Real.rpow_neg val_fld_2864.le, ← Real.rpow_add val_fld_2864]
    congr 1
    ring
  have h_eq_hyp_6070 : 2 ≤ sc.T ^ ((1 / 3 : ℝ) ^ 5 - (1 / 3 : ℝ) ^ 6) :=
    h2.trans (Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num))
  have core_arithmetic_eq_lem_23628 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 6 := by unfold ConvexMeasureNs1482.tendstoDef; positivity
  rw [hsplit, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ core_arithmetic_eq_lem_23628
  exact inv_anti₀ (by norm_num) h_eq_hyp_6070

theorem convex_measure_le_lem_2812 {Θ T : ℝ} (hΘ : 100 ≤ Θ) (h : Θ ^ 3000 ≤ T) : 10000 * Θ ≤ T ^ (1 / 1000 : ℝ) := by
  have h3 := convex_measure_le_lem_3090 (by linarith) h
  have h2 : (100 : ℝ) ^ 2 ≤ Θ ^ 2 := by nlinarith
  have h4 : Θ ^ 3 = Θ ^ 2 * Θ := by ring
  nlinarith

theorem disjoint_le_lem (g : CoreArithmeticNs2422) {i j : ℕ} (h : i ≠ j) : Disjoint (g.absDef_114 i) (g.absDef_114 j) := by
  wlog hij : i < j generalizing i j
  · exact (this (Ne.symm h) (lt_of_le_of_ne (not_lt.mp hij) (Ne.symm h))).symm
  rw [Set.disjoint_left]
  intro μ h1 h2
  simp only [CoreArithmeticNs2422.absDef_114, Set.mem_Ioc] at h1 h2
  have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hij
  have : g.β * Real.exp ((i + 1) * g.η) ≤ g.β * Real.exp (j * g.η) := by
    apply mul_le_mul_of_nonneg_left _ g.val_fld_5168.le
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right hij' g.val_fld_6058.le
  linarith [h1.2, h2.1]

theorem convex_measure_eq_lem_4600 (g : CoreArithmeticNs2422) (f : ℕ → ℕ) {i₀ : ℕ} (hi₀ : i₀ < g.K) {μ : ℝ}
    (hμ : μ ∈ g.absDef_114 i₀) : absSumZmodDef g f μ = f i₀ := by
  classical
  unfold absSumZmodDef
  rw [Finset.sum_eq_single i₀ (fun i _ coeff_ne_zero_of_val_lem => by
      have hni : μ ∉ g.absDef_114 i := fun h => Set.disjoint_left.mp (disjoint_le_lem g coeff_ne_zero_of_val_lem) h hμ
      simp [hni])
    (fun h => absurd (Finset.mem_range.mpr hi₀) h)]
  simp [hμ]

theorem convex_measure_eq_zero_lem_806 (g : CoreArithmeticNs2422) (f : ℕ → ℕ) {μ : ℝ} (h : ∀ i < g.K, μ ∉ g.absDef_114 i) :
    absSumZmodDef g f μ = 0 := by
  classical
  unfold absSumZmodDef
  exact Finset.sum_eq_zero fun i hi => by simp [h i (Finset.mem_range.mp hi)]

theorem convex_measure_eq_lem_6538 (g : CoreArithmeticNs2422) (f : ℕ → ℕ) (j : ℕ) (μ : ℝ) :
    IsSumLtPred18 g f j μ = IsSaturated.propIndicator (absSumZmodDef g f) j μ := by
  classical
  by_cases h : ∃ i₀ < g.K, μ ∈ g.absDef_114 i₀
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    rw [IsSaturated.propIndicator, convex_measure_eq_lem_4600 g f hi₀ hμ]
    unfold IsSumLtPred18
    rw [Finset.sum_eq_single i₀ (fun i _ coeff_ne_zero_of_val_lem => by
        have hni : μ ∉ g.absDef_114 i := fun h => Set.disjoint_left.mp (disjoint_le_lem g coeff_ne_zero_of_val_lem) h hμ
        simp [hni])
      (fun h => absurd (Finset.mem_range.mpr hi₀) h)]
    simp [hμ]
  · simp only [not_exists, not_and] at h
    rw [IsSaturated.propIndicator, convex_measure_eq_zero_lem_806 g f h]
    unfold IsSumLtPred18
    simp only [Nat.not_lt_zero, ↓reduceIte]
    exact Finset.sum_eq_zero fun i hi => by simp [h i (Finset.mem_range.mp hi)]

theorem convex_measure_le_lem_2724 (g : CoreArithmeticNs2422) (f : ℕ → ℕ) {N : ℕ} (hf : ∀ i, f i ≤ N) (μ : ℝ) :
    absSumZmodDef g f μ ≤ N := by
  by_cases h : ∃ i₀ < g.K, μ ∈ g.absDef_114 i₀
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    rw [convex_measure_eq_lem_4600 g f hi₀ hμ]
    exact hf i₀
  · simp only [not_exists, not_and] at h
    rw [convex_measure_eq_zero_lem_806 g f h]
    exact Nat.zero_le _

theorem convex_measure_lt_lem_14 (g : CoreArithmeticNs2422) (f : ℕ → ℕ) {N : ℕ} (hf : ∀ i, f i ≤ N) : ConvexMeasureNs1910 N (IsSumLtPred18 g f) := by
  classical
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold IsSumLtPred18
    refine Finset.measurable_sum _ fun i _ => ?_
    by_cases hc : j < f i
    · simp only [hc, ↓reduceIte]
      exact measurable_one.indicator measurableSet_Ioc
    · simp only [hc, ↓reduceIte]
      exact measurable_const
  · rw [convex_measure_eq_lem_6538]
    unfold IsSaturated.propIndicator
    split_ifs <;> simp
  · rw [convex_measure_eq_lem_6538, convex_measure_eq_lem_6538]
    unfold IsSaturated.propIndicator
    split_ifs with h1 h2 <;> first | (exfalso; omega) | simp
  · funext μ
    rw [convex_measure_eq_lem_6538]
    unfold IsSaturated.propIndicator
    have := convex_measure_le_lem_2724 g f hf μ
    simp [show ¬ j < absSumZmodDef g f μ by omega]

theorem convex_measure_eq_zero_lem_558 (g : CoreArithmeticNs2422) (f : ℕ → ℕ) (r m k : ℕ) (i : Fin 3) (α : Unit × Fin (r + 1)) :
    convexMeasureDef_716 g f r m k i α = 0 ∨ convexMeasureDef_716 g f r m k i α = IsSumLtPred18 g f := by
  fin_cases i
  · show IsZmodLtPred12 g f r m α = 0 ∨ IsZmodLtPred12 g f r m α = IsSumLtPred18 g f
    unfold IsZmodLtPred12
    split_ifs <;> simp
  · show IsConvexMeasureLtPred32 g f r k α = 0 ∨ IsConvexMeasureLtPred32 g f r k α = IsSumLtPred18 g f
    unfold IsConvexMeasureLtPred32
    split_ifs <;> simp
  · show IsConvexMeasureLtPred32 g f r k α = 0 ∨ IsConvexMeasureLtPred32 g f r k α = IsSumLtPred18 g f
    unfold IsConvexMeasureLtPred32
    split_ifs <;> simp

end ArtinDedekindLSeries.ConvexMeasureNs828
