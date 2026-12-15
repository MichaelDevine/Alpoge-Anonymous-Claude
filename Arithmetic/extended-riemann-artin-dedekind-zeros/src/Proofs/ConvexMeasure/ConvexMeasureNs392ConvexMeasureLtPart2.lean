module
public import Proofs.ConvexMeasure.FullAbsSumZmod
public import Proofs.ConvexMeasure.CoreArithmeticNs32PrimeZmod54
public import Proofs.MatrixLinear.CoreArithmeticNs32MatrixLinearEq
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.Full.ConvexMeasureNs392
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.Full

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

private lemma convex_measure_lt_lem_194 {g : CoreArithmeticNs2422} {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.absDef_114 i) (hj : μ ∈ g.absDef_114 j) : i = j := by
  have key : ∀ {a b : ℕ}, μ ∈ g.absDef_114 a → μ ∈ g.absDef_114 b → a ≤ b := by
    intro a b ha hb
    simp only [CoreArithmeticNs2422.absDef_114, Set.mem_Ioc] at ha hb
    have h1 : g.β * Real.exp (a * g.η) < g.β * Real.exp ((b + 1) * g.η) := lt_of_lt_of_le ha.1 hb.2
    have h2 : Real.exp (a * g.η) < Real.exp ((b + 1) * g.η) := lt_of_mul_lt_mul_left h1 g.val_fld_5168.le
    have h3 : (a : ℝ) * g.η < (b + 1) * g.η := Real.exp_lt_exp.mp h2
    have h4 : (a : ℝ) < b + 1 := lt_of_mul_lt_mul_right h3 g.val_fld_6058.le
    have h5 : a < b + 1 := by exact_mod_cast h4
    omega
  exact le_antisymm (key hi hj) (key hj hi)

private lemma convex_measure_lt_lem_30 {g : CoreArithmeticNs2422} {f : ℕ → ℕ} {i₀ : ℕ} (hi₀ : i₀ < g.K) {μ : ℝ} (hμ : μ ∈ g.absDef_114 i₀)
    (j : ℕ) : IsSumLtPred18 g f j μ = if j < f i₀ then 1 else 0 := by
  unfold IsSumLtPred18
  rw [Finset.sum_eq_single i₀]
  · split_ifs <;> simp [hμ]
  · intro i _ coeff_ne_zero_of_val_lem
    have hn : μ ∉ g.absDef_114 i := fun h => coeff_ne_zero_of_val_lem (convex_measure_lt_lem_194 h hμ)
    split_ifs <;> simp [hn]
  · intro h
    exact absurd (Finset.mem_range.mpr hi₀) h

private lemma convex_measure_eq_zero_lem_920 {g : CoreArithmeticNs2422} {f : ℕ → ℕ} {μ : ℝ} (h : ∀ i < g.K, μ ∉ g.absDef_114 i) (j : ℕ) :
    IsSumLtPred18 g f j μ = 0 := by
  unfold IsSumLtPred18
  refine Finset.sum_eq_zero fun i hi => ?_
  have hn := h i (Finset.mem_range.mp hi)
  split_ifs <;> simp [hn]

private lemma convex_measure_eq_lem_6290 {g : CoreArithmeticNs2422} {f : ℕ → ℕ} {i₀ : ℕ} (hi₀ : i₀ < g.K) {μ : ℝ} (hμ : μ ∈ g.absDef_114 i₀) :
    absSumZmodDef g f μ = f i₀ := by
  unfold absSumZmodDef
  rw [Finset.sum_eq_single i₀]
  · simp [hμ]
  · intro i _ coeff_ne_zero_of_val_lem
    have hn : μ ∉ g.absDef_114 i := fun h => coeff_ne_zero_of_val_lem (convex_measure_lt_lem_194 h hμ)
    simp [hn]
  · intro h
    exact absurd (Finset.mem_range.mpr hi₀) h

private lemma convex_measure_eq_zero_lem_916 {g : CoreArithmeticNs2422} {f : ℕ → ℕ} {μ : ℝ} (h : ∀ i < g.K, μ ∉ g.absDef_114 i) :
    absSumZmodDef g f μ = 0 := by
  unfold absSumZmodDef
  refine Finset.sum_eq_zero fun i hi => ?_
  simp [h i (Finset.mem_range.mp hi)]

private lemma convex_measure_eq_lem_532 (g : CoreArithmeticNs2422) (f : ℕ → ℕ) (j : ℕ) (μ : ℝ) :
    IsSaturated.propIndicator (absSumZmodDef g f) j μ = IsSumLtPred18 g f j μ := by
  by_cases h : ∃ i < g.K, μ ∈ g.absDef_114 i
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    rw [convex_measure_lt_lem_30 hi₀ hμ, IsSaturated.propIndicator, convex_measure_eq_lem_6290 hi₀ hμ]
  · push_neg at h
    rw [convex_measure_eq_zero_lem_920 h, IsSaturated.propIndicator, convex_measure_eq_zero_lem_916 h]
    simp

private lemma prime_ne_zero_lem_22 (g : CoreArithmeticNs2422) (f : ℕ → ℕ) (j : ℕ) (μ : ℝ) : IsSumLtPred18 g f j μ ≤ 1 := by
  by_cases h : ∃ i < g.K, μ ∈ g.absDef_114 i
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    rw [convex_measure_lt_lem_30 hi₀ hμ]
    split_ifs <;> simp
  · push_neg at h
    rw [convex_measure_eq_zero_lem_920 h]
    exact zero_le_one

private lemma measurable_abs_lt_lem_2 (g : CoreArithmeticNs2422) {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i, f i ≤ n) : ConvexMeasureNs1910 n (IsSumLtPred18 g f) := by
  refine ⟨fun j => ?_, ⟨1, prime_ne_zero_lem_22 g f⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold IsSumLtPred18
    refine Finset.measurable_sum _ fun i _ => ?_
    split_ifs
    · exact measurable_const.indicator (show MeasurableSet (g.absDef_114 i) from measurableSet_Ioc)
    · exact measurable_const
  · unfold IsSumLtPred18
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h1 h2 <;> first | exact le_rfl | positivity | (exfalso; omega)
  · funext μ
    unfold IsSumLtPred18
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ¬ j < f i := by have := hf i; omega
    simp [this]

private lemma combinatorics_graph_eq_lem_3096 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (c : ℝ≥0) : ConvexMeasureNs1910 n (c • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hmono, hz⟩ := ha
  refine ⟨fun j => ?_, ⟨c * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · exact measurable_const.mul (hm j)
  · simpa [Pi.smul_apply, smul_eq_mul] using mul_le_mul_of_nonneg_left (hB j μ) (zero_le : (0 : ℝ≥0) ≤ c)
  · simpa [Pi.smul_apply, smul_eq_mul] using mul_le_mul_of_nonneg_left (hmono j μ) (zero_le : (0 : ℝ≥0) ≤ c)
  · funext μ
    simp [Pi.smul_apply, hz j hj]

private lemma prime_zmod_le_lem_4 {P a b : ℕ} (ha : a < P) (hb : b < P) (h : ((a : ZMod P)) = b) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

open Classical in
theorem convex_measure_prop_of_prime_zmod_lem_12 (g : CoreArithmeticNs2422) (f : ℕ → ℕ) {n : ℕ} (matrix_eq_lem_224 : ∀ i, f i ≤ n) (m k : ℕ) {ϖ : ℝ≥0} (hϖ : 0 < ϖ)
    (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) {E : towerBound → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 E) :
    primeZmodDef_58 (w := w) n ϖ m k g f P E = (3 : ℝ≥0) • ((((3 : ℕ) : ℝ≥0) * ϖ)⁻¹ •
      zmodDef_6 (P : ℕ) (Finset.univ.image fun i => Node2.IsSubmoduleIffPred (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i)))
        (CoreArithmeticNs32.zmodPrimeZmodDef_4 (w := w) (r := m) P n (![0, 1, 2] : Fin 3 → ℤ) injAbsDef_2 ϖ (fun i => mvpolyPolyDef_574 (injAbsDef_2 i))
          (fun i => zmodAbsDef k (injAbsDef_2 i)) (fun _ _ => IsSumLtPred18 g f) E)
        (CoreArithmeticNs32.primeZmodDef_54 (P : ℕ) (1, 0))) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h7 : 7 ≤ (P : ℕ) := hP
  set Z : towerBound → Fin (m + 1) → ZMod ((P : ℕ) ^ n) := fun o l => E o ((), l) with h_step_hyp_32496
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z :=
    PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hE (Equiv.arrowCongr (Equiv.punitProd (Fin (m + 1))) (Equiv.refl _))
  have hc : (3 : ℝ≥0) * (((3 : ℕ) : ℝ≥0) * ϖ)⁻¹ = ϖ⁻¹ := by
    rw [mul_inv, ← mul_assoc, Nat.cast_ofNat, mul_inv_cancel₀ (by norm_num), one_mul]
  rw [smul_smul, hc]
  unfold primeZmodDef_58
  rw [dif_pos h7]
  unfold IsSaturated.core_arithmetic_eq_lem_134
  have hP2 : (P : ℕ) ≠ 2 := by omega
  have h_step_hyp_6472 : (Finset.univ.image fun i => Node2.IsSubmoduleIffPred (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i))) =
      {((0 : ZMod P) : OnePoint (ZMod P)), ((1 : ZMod P) : OnePoint (ZMod P)),
        ((2 : ZMod P) : OnePoint (ZMod P))} := by
    ext u
    simp [Fin.exists_fin_succ, Node2.IsSubmoduleIffPred, eq_comm]
  have matrix_linear_exists_lem_288 : CoreArithmeticNs32.primeZmodDef_54 (P : ℕ) (1, 0) = OnePoint.infty := by
    simp [CoreArithmeticNs32.primeZmodDef_54]
  have hn3 : IsSaturated.primeDef_168 (P : ℕ) = {((-1 : ZMod P) : OnePoint (ZMod P)), ((-2 : ZMod P) : OnePoint (ZMod P)),
      OnePoint.infty} := by
    unfold IsSaturated.primeDef_168
    simp [Node2.IsSubmoduleIffPred]
  have h_step_hyp_21172 : Node2.IsSubmoduleIffPred (P : ℕ) (some 0) = ((0 : ZMod P) : OnePoint (ZMod P)) := by
    simp [Node2.IsSubmoduleIffPred]
  have hch : ∀ j u : Fin 3, Node2.IsSubmoduleIffPred (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) j)) =
      Node2.IsSubmoduleIffPred (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) u)) → j = u := by
    intro j u h
    simp only [Node2.IsSubmoduleIffPred, OnePoint.some_eq_iff] at h
    have h' : (((![0, 1, 2] : Fin 3 → ℕ) j : ℕ) : ZMod P) = (((![0, 1, 2] : Fin 3 → ℕ) u : ℕ) : ZMod P) := by
      fin_cases j <;> fin_cases u <;> simpa using h
    have hlt : ∀ v : Fin 3, (![0, 1, 2] : Fin 3 → ℕ) v < (P : ℕ) := by
      intro v; fin_cases v <;> simp <;> omega
    have := prime_zmod_le_lem_4 (hlt j) (hlt u) h'
    fin_cases j <;> fin_cases u <;> simp_all
  have val_fld_5684 : ∀ u : Fin 3, CoreArithmeticNs32.zmodPrimeZmodDef_4 (w := w) (r := m) P n ![0, 1, 2] injAbsDef_2 ϖ (fun i => mvpolyPolyDef_574 (injAbsDef_2 i))
      (fun i => zmodAbsDef k (injAbsDef_2 i)) (fun _ _ => IsSumLtPred18 g f) E
      (Node2.IsSubmoduleIffPred (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) u))) =
      (ϖ * mvpolyPolyDef_574 (injAbsDef_2 u)) • IsAbsZmodPropPred8 (w.sys P h7) n
        (CoreArithmeticNs32.IsZmodEqPred6 (r := m) (zmodAbsDef k (injAbsDef_2 u)) (fun _ : Unit × Fin (m + 1) => IsSumLtPred18 g f) ()) Z
        (injAbsDef_2 u) := by
    intro u
    have hex : ∃ i, Node2.IsSubmoduleIffPred (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i)) =
        Node2.IsSubmoduleIffPred (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) u)) := ⟨u, rfl⟩
    unfold CoreArithmeticNs32.zmodPrimeZmodDef_4
    rw [dif_pos hex]
    have hcu := hch _ _ hex.choose_spec
    rw [hcu]
    unfold CoreArithmeticNs32.primeZmodDef_48
    rw [dif_pos h7, Finset.univ_unique, convex_measure_mem_lem_64]
  have h_step_hyp_46672 : ∀ u : Fin 3, u ≠ 0 → ((ϖ * mvpolyPolyDef_574 (injAbsDef_2 u)) •
      CoreArithmeticNs32.IsZmodEqPred6 (r := m) (zmodAbsDef k (injAbsDef_2 u)) (fun _ : Unit × Fin (m + 1) => IsSumLtPred18 g f) () : AbsAbsStruct m) =
      ϖ • IsSaturated.zmodDef_272 (m := m) (fun i => 3 * (m - i)) (absSumZmodDef g f) := by
    intro u hu
    have hcu : mvpolyPolyDef_574 (injAbsDef_2 u) = 3 ∧ zmodAbsDef k (injAbsDef_2 u) = 0 := by
      fin_cases u
      · exact absurd rfl hu
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    rw [hcu.1, hcu.2]
    funext i j μ
    simp only [CoreArithmeticNs32.IsZmodEqPred6, Pi.smul_apply, smul_eq_mul, IsSaturated.zmodDef_272, nsmul_eq_mul, Pi.mul_apply,
      Pi.natCast_apply, convex_measure_eq_lem_532, add_zero]
    push_cast
    try simp only [convex_measure_eq_lem_532]
    ring
  have h_le_hyp_3322 : ((ϖ * mvpolyPolyDef_574 (injAbsDef_2 0)) •
      CoreArithmeticNs32.IsZmodEqPred6 (r := m) (zmodAbsDef k (injAbsDef_2 0)) (fun _ : Unit × Fin (m + 1) => IsSumLtPred18 g f) () : AbsAbsStruct m) =
      ϖ • IsSaturated.zmodDef_272 (m := m) (fun i => 4 * (m - i + k)) (absSumZmodDef g f) := by
    have hcu : mvpolyPolyDef_574 (injAbsDef_2 0) = 4 ∧ zmodAbsDef k (injAbsDef_2 0) = k := ⟨rfl, rfl⟩
    rw [hcu.1, hcu.2]
    funext i j μ
    simp only [CoreArithmeticNs32.IsZmodEqPred6, Pi.smul_apply, smul_eq_mul, IsSaturated.zmodDef_272, nsmul_eq_mul, Pi.mul_apply,
      Pi.natCast_apply, convex_measure_eq_lem_532]
    push_cast
    try simp only [convex_measure_eq_lem_532]
    ring
  have hT : ∀ u : Fin 3, IsConvexMeasureEqPred56 n
      (CoreArithmeticNs32.IsZmodEqPred6 (r := m) (zmodAbsDef k (injAbsDef_2 u)) (fun _ : Unit × Fin (m + 1) => IsSumLtPred18 g f) ()) :=
    fun u i => combinatorics_graph_eq_lem_3096 (measurable_abs_lt_lem_2 g matrix_eq_lem_224) _
  have h_le_hyp_7274 : ((-1 : ZMod P) : OnePoint (ZMod P)) ≠ ((-2 : ZMod P) : OnePoint (ZMod P)) := by
    intro h
    have h' : (-1 : ZMod P) = -2 := OnePoint.coe_injective h
    have h'' : (1 : ZMod P) = 0 := by linear_combination h'
    exact one_ne_zero h''
  rw [h_step_hyp_6472, matrix_linear_exists_lem_288, CoreArithmeticNs32.zmod_eq_lem_1128 (P : ℕ) hP2 _ _ ?_ ?_ ?_, hn3, h_step_hyp_21172]
  · rw [show ((2 : ZMod P) : OnePoint (ZMod P)) = Node2.IsSubmoduleIffPred (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 2)) by
      simp [Node2.IsSubmoduleIffPred], val_fld_5684 2, ← convex_measure_eq_lem_6202 (w.sys P h7) (hT 2) _ IsConvexMeasureExistsPred82, h_step_hyp_46672 2 (by decide)]
    unfold IsSaturated.primeDef_210
    simp [Node2.IsSubmoduleIffPred, h_le_hyp_7274]
    rfl
  · rw [show ((1 : ZMod P) : OnePoint (ZMod P)) = Node2.IsSubmoduleIffPred (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 1)) by
      simp [Node2.IsSubmoduleIffPred], val_fld_5684 1, ← convex_measure_eq_lem_6202 (w.sys P h7) (hT 1) _ IsConvexMeasureExistsPred82, h_step_hyp_46672 1 (by decide)]
    unfold IsSaturated.primeDef_210
    simp [Node2.IsSubmoduleIffPred]
    rfl
  · rw [show ((0 : ZMod P) : OnePoint (ZMod P)) = Node2.IsSubmoduleIffPred (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 0)) by
      simp [Node2.IsSubmoduleIffPred], val_fld_5684 0, ← convex_measure_eq_lem_6202 (w.sys P h7) (hT 0) _ IsConvexMeasureExistsPred82, h_le_hyp_3322]
    unfold IsSaturated.primeDef_210
    simp [Node2.IsSubmoduleIffPred]
    rfl

end ArtinDedekindLSeries.Full.ConvexMeasureNs392
