module

public import Proofs.ConvexMeasure.FullAbsSumZmod
public import Proofs.ConvexMeasure.CoreArithmeticNs32PrimeZmod54
public import Proofs.MatrixLinear.CoreArithmeticNs32MatrixLinearEq
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs2154ConvexMeasure376

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.Full
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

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

private lemma convex_measure_exists_lem_538 (g : CoreArithmeticNs2422) (f : ℕ → ℕ) : IsSaturated.propIndicator (absSumZmodDef g f) = IsSumLtPred18 g f := by
  funext j μ
  by_cases h : ∃ i < g.K, μ ∈ g.absDef_114 i
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    rw [convex_measure_lt_lem_30 hi₀ hμ, IsSaturated.propIndicator, convex_measure_eq_lem_6290 hi₀ hμ]
  · push Not at h
    rw [convex_measure_eq_zero_lem_920 h, IsSaturated.propIndicator, convex_measure_eq_zero_lem_916 h]
    simp

private lemma prime_ne_zero_lem_22 (g : CoreArithmeticNs2422) (f : ℕ → ℕ) (j : ℕ) (μ : ℝ) : IsSumLtPred18 g f j μ ≤ 1 := by
  by_cases h : ∃ i < g.K, μ ∈ g.absDef_114 i
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    rw [convex_measure_lt_lem_30 hi₀ hμ]
    split_ifs <;> simp
  · push Not at h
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

private lemma convex_measure_prop_of_prime_zmod_lem_28 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    {sc : CoreArithmeticNs3364} {τ' : ℝ} {y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))}
    {yp h_step_hyp_6812 : ∀ P : Nat.Primes, (towerBound → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    {e e' : ℝ} (c : ℝ≥0) (h : IsLinearRecurrenceExistsPred2 sc τ' y yp e) (hc : 1 ≤ c) (he : 0 ≤ e) (hee : (c : ℝ) * e ≤ e')
    (hyp : ∀ P ∈ sc.ω.S, ∀ E : towerBound → σ → ZMod ((P : ℕ) ^ sc.n), MatrixLinearNs1134 E → c • yp P E = h_step_hyp_6812 P E) :
    IsLinearRecurrenceExistsPred2 sc τ' (ConvexMeasureNs1988.smul c y) h_step_hyp_6812 e' := by
  intro X hX
  have hM := h X hX
  unfold ConvexMeasureNs10.ConvexMeasureNs2124 at hM ⊢
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hee' : e ≤ e' := le_trans (by nlinarith) hee
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) (hM.trans hee')
  · intro P hP
    simp only [Finset.mem_filter] at hP ⊢
    refine ⟨hP.1, fun hQ => hP.2 ?_⟩
    intro E hE hτ
    have hd := hQ E hE hτ
    rw [← hyp P hP.1 E hE]
    show dist (w.A.primeDef_126 P (c • y.Y X)) ((w.core P).convexMeasureDef_4 (c • yp P E)) ≤ e'
    rw [MatrixLinearNs110.convex_measure_eq_lem_6320, Core.convex_measure_eq_zero_lem_566, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    exact le_trans (mul_le_mul_of_nonneg_left hd c.2) hee
  · intro P _ _
    exact sc.ω.nonneg P

private lemma convex_measure_le_lem_1140 {sc : CoreArithmeticNs3364} (hT : (10 : ℝ) ^ 5000 ≤ sc.T) : 30 * ConvexMeasureNs1482.tendstoDef sc 5 ≤ 17 * ConvexMeasureNs1482.tendstoDef sc 6 := by
  unfold ConvexMeasureNs1482.tendstoDef
  have val_fld_2864 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  set x : ℝ := sc.T ^ (((729 : ℕ) : ℝ)⁻¹) with h_step_hyp_6264
  have hx0 : 0 < x := Real.rpow_pos_of_pos val_fld_2864 _
  have h_step_hyp_16180 : x ^ 729 = sc.T := Real.rpow_inv_natCast_pow val_fld_2864.le (by norm_num)
  have core_arithmetic_eq_lem_23628 : sc.T ^ (-((1 / 3 : ℝ) ^ 6)) = x⁻¹ := by
    rw [Real.rpow_neg val_fld_2864.le, h_step_hyp_6264]
    norm_num
  have h5 : sc.T ^ (-((1 / 3 : ℝ) ^ 5)) = (x ^ 3)⁻¹ := by
    rw [Real.rpow_neg val_fld_2864.le, h_step_hyp_6264, ← Real.rpow_mul_natCast val_fld_2864.le]
    norm_num
  rw [h5, core_arithmetic_eq_lem_23628]
  have hx2 : 2 ≤ x := by
    by_contra hlt
    push Not at hlt
    have h1 : x ^ 729 < 2 ^ 729 := pow_lt_pow_left₀ hlt hx0.le (by norm_num)
    rw [h_step_hyp_16180] at h1
    have h2 : (2 : ℝ) ^ 729 < 10 ^ 5000 :=
      calc (2 : ℝ) ^ 729 ≤ 10 ^ 729 := pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ < 10 ^ 5000 := pow_lt_pow_right₀ (by norm_num) (by norm_num)
    exact absurd (lt_of_lt_of_le (h1.trans h2) hT) (lt_irrefl _)
  have h_le_hyp_7894 : 4 ≤ x ^ 2 := by nlinarith
  have key : 30 * x ≤ 17 * x ^ 3 := by
    have hx3 : x ^ 3 = x * x ^ 2 := by ring
    rw [hx3]
    nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_7894 hx0.le]
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hx0]
  linarith

private lemma zmod_ne_of_abs_lem {P : ℕ} (hP : 7 ≤ P) {a b : ℤ} (hab : a ≠ b) (h : |a - b| ≤ 2) :
    (a : ZMod P) ≠ (b : ZMod P) := by
  intro he
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at he
  have coeff_ne_zero_of_val_lem : 0 < |b - a| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hab))
  have hle := Int.le_of_dvd coeff_ne_zero_of_val_lem ((dvd_abs _ _).mpr he)
  rw [abs_sub_comm] at hle
  have : (7 : ℤ) ≤ P := by exact_mod_cast hP
  omega

private lemma convex_measure_eq_lem_1300 {P : ℕ} (hP : 7 ≤ P) (a b : Fin 3)
    (h : Node2.IsSubmoduleIffPred P (some ((![0, 1, 2] : Fin 3 → ℤ) a)) = Node2.IsSubmoduleIffPred P (some ((![0, 1, 2] : Fin 3 → ℤ) b))) :
    a = b := by
  have h' := OnePoint.coe_injective h
  by_contra hab
  refine zmod_ne_of_abs_lem hP (inj_eq_lem_582.ne hab) ?_ h'
  fin_cases a <;> fin_cases b <;> simp

open Classical in
private lemma convex_measure_eq_of_prime_zmod_lem_12 {w : AnalyticZeroFree.CombinatoricsGraphNs232} (n : ℕ) (ϖ : ℝ≥0) (m k : ℕ) (g : CoreArithmeticNs2422) (f : ℕ → ℕ)
    (matrix_eq_lem_224 : ∀ i, f i ≤ n) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) (E : towerBound → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n))
    (hE : MatrixLinearNs1134 E) :
    (3 : ℝ≥0) • ((((3 : ℕ) : ℝ≥0) * ϖ)⁻¹ •
      zmodDef_6 (P : ℕ) (Finset.univ.image fun i => Node2.IsSubmoduleIffPred (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i)))
        (CoreArithmeticNs32.zmodPrimeZmodDef_4 (w := w) P n ![0, 1, 2] injAbsDef_2 ϖ (fun i => mvpolyPolyDef_574 (injAbsDef_2 i)) (fun i => zmodAbsDef k (injAbsDef_2 i))
          (fun _ _ => IsSumLtPred18 g f) E) (CoreArithmeticNs32.primeZmodDef_54 (P : ℕ) (1, 0))) = primeZmodDef_58 (w := w) n ϖ m k g f P E := by
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (fun o (i : Fin (m + 1)) => E o ((), i)) := by
    let e : (Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)) ≃ (Fin (m + 1) → ZMod ((P : ℕ) ^ n)) :=
      { toFun := fun x i => x ((), i), invFun := fun y a => y a.2,
        left_inv := fun x => by funext a; rfl, right_inv := fun y => rfl }
    exact hE.comp (convex_measure_eq_lem_4216 e)
  have val_fld_5684 : ∀ i : Fin 3, CoreArithmeticNs32.zmodPrimeZmodDef_4 (w := w) P n ![0, 1, 2] injAbsDef_2 ϖ (fun i => mvpolyPolyDef_574 (injAbsDef_2 i))
      (fun i => zmodAbsDef k (injAbsDef_2 i)) (fun _ _ => IsSumLtPred18 g f) E
        (Node2.IsSubmoduleIffPred (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i))) =
      IsAbsZmodPropPred8 (w.sys P hP) n ((ϖ * mvpolyPolyDef_574 (injAbsDef_2 i)) • CoreArithmeticNs32.IsZmodEqPred6 (zmodAbsDef k (injAbsDef_2 i)) (fun _ => IsSumLtPred18 g f) ())
        (fun o l => E o ((), l)) (injAbsDef_2 i) := by
    intro i
    have hex : ∃ j, Node2.IsSubmoduleIffPred (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) j)) =
        Node2.IsSubmoduleIffPred (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i)) := ⟨i, rfl⟩
    unfold CoreArithmeticNs32.zmodPrimeZmodDef_4
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    rw [convex_measure_eq_lem_1300 hP _ _ hex.choose_spec]
    unfold CoreArithmeticNs32.primeZmodDef_48
    rw [dite_eq_left_of_eq_true (eq_true hP), Finset.univ_unique, convex_measure_mem_lem_64]
    have hT : IsConvexMeasureEqPred56 n (CoreArithmeticNs32.IsZmodEqPred6 (zmodAbsDef k (injAbsDef_2 i)) (fun _ : Unit × Fin (m + 1) => IsSumLtPred18 g f) ()) :=
      fun l => combinatorics_graph_eq_lem_3096 (measurable_abs_lt_lem_2 g matrix_eq_lem_224) _
    rw [ConvexMeasureNs188.convex_measure_eq_lem_6202 (w.sys P hP) hT _ IsConvexMeasureExistsPred82]
  have h3 : (3 : ℝ≥0) * (((3 : ℕ) : ℝ≥0) * ϖ)⁻¹ = ϖ⁻¹ := by
    rw [mul_inv, ← mul_assoc]
    norm_num
  rw [smul_smul, h3]
  unfold primeZmodDef_58
  rw [dite_eq_left_of_eq_true (eq_true hP)]
  unfold IsSaturated.core_arithmetic_eq_lem_134
  refine congrArg (fun x => ϖ⁻¹ • x) ?_
  have h_closed_hyp_32 : (Finset.univ.image fun i : Fin 3 => Node2.IsSubmoduleIffPred (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i))) =
      {((0 : ZMod P) : OnePoint (ZMod P)), ((1 : ZMod P) : OnePoint (ZMod P)),
        ((2 : ZMod P) : OnePoint (ZMod P))} := by
    ext x
    simp [Node2.IsSubmoduleIffPred, Fin.exists_fin_succ, eq_comm]
  have matrix_linear_exists_lem_288 : CoreArithmeticNs32.primeZmodDef_54 (P : ℕ) (1, 0) = OnePoint.infty := by simp [CoreArithmeticNs32.primeZmodDef_54]
  have hn3 : IsSaturated.primeDef_168 (P : ℕ) = {((-1 : ZMod P) : OnePoint (ZMod P)), ((-2 : ZMod P) : OnePoint (ZMod P)),
      OnePoint.infty} := by
    simp [IsSaturated.primeDef_168, Node2.IsSubmoduleIffPred]
  have h0 : Node2.IsSubmoduleIffPred (P : ℕ) (some 0) = ((0 : ZMod P) : OnePoint (ZMod P)) := by simp [Node2.IsSubmoduleIffPred]
  rw [h_closed_hyp_32, matrix_linear_exists_lem_288, hn3, h0]
  refine CoreArithmeticNs32.zmod_eq_lem_1128 (P : ℕ) (by omega) _ _ ?_ ?_ ?_
  · have e2 : ((2 : ZMod P) : OnePoint (ZMod P)) = Node2.IsSubmoduleIffPred (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 2)) := by simp [Node2.IsSubmoduleIffPred]
    have n1 : ((-1 : ZMod P) : OnePoint (ZMod P)) ≠ Node2.IsSubmoduleIffPred (P : ℕ) none := OnePoint.coe_ne_infty _
    have polynomial_rings_not_lem_24 : ((-1 : ZMod P) : OnePoint (ZMod P)) ≠ Node2.IsSubmoduleIffPred (P : ℕ) (some (-2)) := by
      intro h
      have h' := OnePoint.coe_injective h
      exact zmod_ne_of_abs_lem hP (a := -1) (b := -2) (by norm_num) (by norm_num) (by simpa using h')
    rw [e2, val_fld_5684 2]
    simp only [IsSaturated.primeDef_210, n1, polynomial_rings_not_lem_24, ↓reduceIte]
    have h_exists_hyp_210 : (ϖ * mvpolyPolyDef_574 (injAbsDef_2 2)) • CoreArithmeticNs32.IsZmodEqPred6 (zmodAbsDef k (injAbsDef_2 2)) (fun _ : Unit × Fin (m + 1) => IsSumLtPred18 g f) () =
        ϖ • IsSaturated.zmodDef_272 (fun i : Fin (m + 1) => 3 * (m - (i : ℕ))) (absSumZmodDef g f) := by
      funext l j μ
      simp [CoreArithmeticNs32.IsZmodEqPred6, IsSaturated.zmodDef_272, convex_measure_exists_lem_538, injAbsDef_2, mvpolyPolyDef_574, zmodAbsDef, smul_eq_mul, nsmul_eq_mul]
      ring
    exact h_exists_hyp_210 ▸ rfl
  · have e1 : ((1 : ZMod P) : OnePoint (ZMod P)) = Node2.IsSubmoduleIffPred (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 1)) := by simp [Node2.IsSubmoduleIffPred]
    have n1 : Node2.IsSubmoduleIffPred (P : ℕ) (some (-2)) ≠ Node2.IsSubmoduleIffPred (P : ℕ) none := OnePoint.coe_ne_infty _
    have polynomial_rings_not_lem_24 : ((-2 : ZMod P) : OnePoint (ZMod P)) = Node2.IsSubmoduleIffPred (P : ℕ) (some (-2)) := by simp [Node2.IsSubmoduleIffPred]
    rw [e1, val_fld_5684 1]
    simp only [IsSaturated.primeDef_210, n1, polynomial_rings_not_lem_24, ↓reduceIte]
    have h_exists_hyp_210 : (ϖ * mvpolyPolyDef_574 (injAbsDef_2 1)) • CoreArithmeticNs32.IsZmodEqPred6 (zmodAbsDef k (injAbsDef_2 1)) (fun _ : Unit × Fin (m + 1) => IsSumLtPred18 g f) () =
        ϖ • IsSaturated.zmodDef_272 (fun i : Fin (m + 1) => 3 * (m - (i : ℕ))) (absSumZmodDef g f) := by
      funext l j μ
      simp [CoreArithmeticNs32.IsZmodEqPred6, IsSaturated.zmodDef_272, convex_measure_exists_lem_538, injAbsDef_2, mvpolyPolyDef_574, zmodAbsDef, smul_eq_mul, nsmul_eq_mul]
      ring
    exact h_exists_hyp_210 ▸ rfl
  · have e0 : ((0 : ZMod P) : OnePoint (ZMod P)) = Node2.IsSubmoduleIffPred (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 0)) := by simp [Node2.IsSubmoduleIffPred]
    rw [e0, val_fld_5684 0]
    simp only [IsSaturated.primeDef_210, Node2.IsSubmoduleIffPred, ↓reduceIte]
    have h_exists_hyp_210 : (ϖ * mvpolyPolyDef_574 (injAbsDef_2 0)) • CoreArithmeticNs32.IsZmodEqPred6 (zmodAbsDef k (injAbsDef_2 0)) (fun _ : Unit × Fin (m + 1) => IsSumLtPred18 g f) () =
        ϖ • IsSaturated.zmodDef_272 (fun i : Fin (m + 1) => 4 * (m - (i : ℕ) + k)) (absSumZmodDef g f) := by
      funext l j μ
      simp [CoreArithmeticNs32.IsZmodEqPred6, IsSaturated.zmodDef_272, convex_measure_exists_lem_538, injAbsDef_2, mvpolyPolyDef_574, zmodAbsDef, smul_eq_mul, nsmul_eq_mul]
      ring
    exact h_exists_hyp_210 ▸ rfl

theorem convex_measure_ne_zero_of_log_exp_lem_6 : ∃ c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g →
    (g.β * sc.T) ^ c ≤ sc.G → ConvexMeasureNs1482.IsTendstoEqPred20 sc → sc.G ^ c ≤ sc.ω.Λ →
    ∀ (Θ : ℝ) (r m k : ℕ), 1 ≤ m → m + k = r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.absDef_114 i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ R : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (q q' : ℕ) [NeZero q] [NeZero q'], (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q →
      Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) → 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q' →
    ∀ J : w.ConvexMeasureNs1206 sc q (IsSumLtPred18 g f),
      IsLinearRecurrenceExistsPred2 sc (sc.τ / sc.T) (zmodDef_10 m k J q' ϖ R) (primeZmodDef_58 sc.n ϖ m k g f) (20 * ConvexMeasureNs1482.tendstoDef sc 6) := by
  refine ⟨3000, ?_⟩
  intro w sc g h_step_hyp_6722 h_mem_hyp_2032 mvpoly_poly_supp_mem_lem_114 h_le_hyp_8320 Θ r m k hm artin_galois_eq_lem_782 hrn h_le_hyp_2382 hΘ prop_fld_1586 h_le_hyp_15186 h_mem_hyp_3552 hη ϖ i₀ hi₀ hϖ f matrix_eq_lem_224 hf R h_le_hyp_3638 h_le_hyp_11810
    q q' _ _ h_step_hyp_62604 diff_on_diff_exists_lem_8 hq' J
  obtain ⟨-, hK, h_log_le_hyp_678, h_step_hyp_55652, -⟩ := h_step_hyp_6722
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) mvpoly_poly_supp_mem_lem_114.1
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_hyp_2356 : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (Θ ^ 2) ^ 1000 ≤ sc.T :=
      calc (Θ ^ 2) ^ 1000 = Θ ^ 2000 := by ring
        _ ≤ Θ ^ 3000 := pow_le_pow_right₀ h_le_hyp_10286 (by norm_num)
        _ ≤ sc.T := prop_fld_1586
    have h2 : ((Θ ^ 2) ^ 1000) ^ (1 / 1000 : ℝ) = Θ ^ 2 := by
      rw [show (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
    rw [← h2]
    exact Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have h_eq_hyp_5078 : (m : ℝ) + k = r := by exact_mod_cast artin_galois_eq_lem_782
  have hrs : (r : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by nlinarith
  have hm0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h3s : ((3 : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by push_cast; linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have hβ : sc.T ^ 2 ≤ g.β := le_trans (pow_le_pow_right₀ val_fld_5822 (by norm_num)) h_step_hyp_55652
  have h_exp_le_hyp_80 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.val_fld_6058.le)
  have h_le_hyp_5088 : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right g.val_fld_5168.le h_exp_le_hyp_80
  have h_le_hyp_6734 : sc.T ≤ (ϖ : ℝ) := by
    rw [hϖ]
    have h_step_hyp_26376 : sc.T ≤ 2 / 5 * sc.T ^ 2 := by nlinarith
    linarith
  have h_lt_hyp_78 : (0 : ℝ) < ϖ := by linarith
  have h_le_hyp_5310 : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (le_trans (Nat.le_add_right _ _) hi₀)
  have h_exp_le_hyp_136 : Real.exp (i₀ * g.η) ≤ sc.T :=
    le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h_le_hyp_5310 g.val_fld_6058.le)) h_log_le_hyp_678
  have h_le_hyp_2972 : 1 ≤ g.β := le_trans (one_le_pow₀ val_fld_5822) hβ
  have h_le_hyp_5008 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 val_fld_5822
  have h_le_hyp_7598 : (ϖ : ℝ) ≤ sc.G := by
    rw [hϖ]
    calc 2 / 5 * (g.β * Real.exp (i₀ * g.η)) ≤ g.β * sc.T := by
          have := mul_le_mul_of_nonneg_left h_exp_le_hyp_136 g.val_fld_5168.le
          have : 0 ≤ g.β * Real.exp (i₀ * g.η) := by positivity
          linarith
      _ ≤ (g.β * sc.T) ^ 3000 := le_self_pow₀ h_le_hyp_5008 (by norm_num)
      _ ≤ sc.G := h_mem_hyp_2032
  have h_le_hyp_13584 : sc.G ^ 2 ≤ (R : ℝ) / (ϖ : ℝ) := by
    rw [le_div_iff₀ h_lt_hyp_78]
    linarith
  have val_fld_2938 : (1 : ℝ) ≤ sc.G := le_trans val_fld_5822 sc.polynomial_rings_le_lem_1844
  have hΛ : sc.G ^ 100 ≤ sc.ω.Λ := le_trans (pow_le_pow_right₀ val_fld_2938 (by norm_num)) h_le_hyp_8320
  have h_le_hyp_10594 : m ≤ r := by omega
  have hQ : (3 : ℝ) ^ m * (m + 1) * (q' : ℝ) * sc.T ^ 10 ≤ q := by
    have h1 : (3 : ℝ) ^ m ≤ 3 ^ r := pow_le_pow_right₀ (by norm_num) h_le_hyp_10594
    have h2 : (m : ℝ) + 1 ≤ r + 1 := by linarith [(Nat.cast_le.mpr h_le_hyp_10594 : (m : ℝ) ≤ r)]
    have h3 : (3 : ℝ) ^ m * (m + 1) ≤ 3 ^ r * (r + 1) := mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ (q' : ℝ) * sc.T ^ 10)
    calc (3 : ℝ) ^ m * (m + 1) * (q' : ℝ) * sc.T ^ 10 = (3 ^ m * (m + 1)) * ((q' : ℝ) * sc.T ^ 10) := by ring
      _ ≤ (3 ^ r * (r + 1)) * ((q' : ℝ) * sc.T ^ 10) := h4
      _ = (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
      _ ≤ q := h_step_hyp_62604
  have h_log_hyp_70 : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ q' by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q'))
    linarith
  have hnm : (Fintype.card (Unit × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul]
    push_cast
    linarith
  have hc : ∀ i : Fin 3, (mvpolyPolyDef_574 (injAbsDef_2 i) : ℝ) + m + zmodAbsDef k (injAbsDef_2 i) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro i
    fin_cases i <;> simp [injAbsDef_2, mvpolyPolyDef_574, zmodAbsDef] <;> linarith
  have hnd : ∀ (i : Fin 3) (u : ℤ), injAbsDef_2 i = some u → |u| ≤ 2 := by
    intro i u h
    fin_cases i <;> simp [injAbsDef_2] at h <;> subst h <;> norm_num
  have matrix_linear_exists_lem_288 : PolynomialRingsNs52.IsInjNeZeroPred (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by norm_num, fun v => by simp⟩
  have log_height_finrank_log_le_lem_8 : (∀ i, (|(![0, 1, 2] : Fin 3 → ℤ) i| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧
      (|((1, 0) : ℤ × ℤ).1| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧ (|((1, 0) : ℤ × ℤ).2| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    refine ⟨fun i => ?_, ?_, ?_⟩
    · fin_cases i <;> simp <;> linarith
    all_goals simp; linarith
  have ho : ∀ i : Fin 3, PolynomialRingsNs52.WittSubspaceNs982 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i)) (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : Unit × Fin (m + 1) => q') (injAbsDef_2 i)
      (zmodAbsDef k (injAbsDef_2 i)) (CoreArithmeticNs32.IsZmodPropPred18 (Q := fun _ : Unit × Fin (m + 1) => q) (zmodAbsDef k (injAbsDef_2 i)) fun _ => J)))
      ((R : ℝ) / (ϖ : ℝ)) (ConvexMeasureNs1482.tendstoDef sc 5) := fun i =>
    ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2154.convex_measure_prop_lem_376 (CoreArithmeticNs32.convex_measure_prop_of_log_card_lem_26 mvpoly_poly_supp_mem_lem_114 (injAbsDef_2 i) (hnd i) (zmodAbsDef k (injAbsDef_2 i)) (mvpolyPolyDef_574 (injAbsDef_2 i))
      (hc i) (fun _ => J) (fun _ => hq') (fun _ => diff_on_diff_exists_lem_8) hnm) h_le_hyp_13584
  have h5 := CoreArithmeticNs32.convex_measure_prop_of_inj_abs_lem_6 (w := w) (Φ := Unit) (r := m) mvpoly_poly_supp_mem_lem_114 inj_eq_lem_582 (by norm_num) h3s matrix_linear_exists_lem_288 log_height_finrank_log_le_lem_8 ϖ h_le_hyp_6734 h_le_hyp_7598
    R h_le_hyp_11810 hΛ injAbsDef_2 hnd (fun i => mvpolyPolyDef_574 (injAbsDef_2 i)) (fun i => zmodAbsDef k (injAbsDef_2 i)) hc
    (g := fun _ _ => IsSumLtPred18 g f) (fun _ _ => measurable_abs_lt_lem_2 g matrix_eq_lem_224) (fun _ _ => prime_ne_zero_lem_22 g f) hnm
    (Q := fun _ _ => q) (fun _ _ => h_log_hyp_70) (Q' := fun _ => q') (fun _ _ => J) (fun _ _ _ => hQ) (fun _ => hq') ho
  have core_arithmetic_eq_lem_23628 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 6 ∧ 0 ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by unfold ConvexMeasureNs1482.tendstoDef; constructor <;> positivity
  refine convex_measure_prop_of_prime_zmod_lem_28 3 h5 (by norm_num) (by linarith [core_arithmetic_eq_lem_23628.1, core_arithmetic_eq_lem_23628.2]) ?_ ?_
  · have := convex_measure_le_lem_1140 mvpoly_poly_supp_mem_lem_114.1
    push_cast
    linarith [core_arithmetic_eq_lem_23628.1]
  · intro P h_step_hyp_36616 E hE
    exact convex_measure_eq_of_prime_zmod_lem_12 sc.n ϖ m k g f matrix_eq_lem_224 P (sc.ω.prop_fld_2172 P h_step_hyp_36616) E hE

end ArtinDedekindLSeries.Full
