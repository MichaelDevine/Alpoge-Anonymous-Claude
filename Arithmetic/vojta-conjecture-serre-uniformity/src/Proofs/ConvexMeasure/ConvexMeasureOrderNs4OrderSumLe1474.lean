module

public import Proofs.ConvexMeasure.FilteredRingGradingConvexMeasureLe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMemIntegral
import Proofs.ConvexMeasure.CoreArithmeticNs1618LatticeConvexMeasureLe

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.Heights.ConvexMeasureOrderNs4
open CoreArithmeticNs3666

section Order
variable {L : Type*} [Lattice L] [OrderBot L] [IsModularLattice L] {r : ℕ} {Y Z : ℤ → L}

private theorem sum_le_lem_1474 (hY : WittSubspaceNs50.CoreArithmeticStruct494 r Y) (IsConvexMeasureExistsPred82 : WittSubspaceNs50.CoreArithmeticStruct494 r Z) (h0 : Y (-r) = Z (-r))
    (hc : ∀ i j, Y i ≤ Z j ∨ Z j ≤ Y i) (χ : L → ℝ) (h₀ : χ ⊥ = 0) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) ≤
      ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), χ (WittSubspaceNs50.conv r Y Z i) := by
  have total : ∀ a b, a ∈ Set.range Y ∪ Set.range Z → b ∈ Set.range Y ∪ Set.range Z → a ≤ b ∨ b ≤ a := by
    rintro _ _ (⟨i, rfl⟩ | ⟨i, rfl⟩) (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact (le_total j i).imp (fun h => hY.anti h) fun h => hY.anti h
    · exact hc i j
    · exact (hc j i).symm
    · exact (le_total j i).imp (fun h => IsConvexMeasureExistsPred82.anti h) fun h => IsConvexMeasureExistsPred82.anti h
  have main := WittSubspaceNs50.sum_le_lem_928 hY IsConvexMeasureExistsPred82 (q := 2 * r) Nat.lt_two_pow_self.le h0
    (fun a => a ∈ Set.range Y ∪ Set.range Z) (fun j => ⟨.inl ⟨j, rfl⟩, .inr ⟨j, rfl⟩⟩)
    (fun a b ha hb => ?_) (fun a b ha hb => ?_) χ h₀ 0 fun a b ha hb => ?_
  · simpa only [mul_zero, sub_zero] using main
  · rcases total a b ha hb with h | h
    · rwa [sup_of_le_right h]
    · rwa [sup_of_le_left h]
  · rcases total a b ha hb with h | h
    · rwa [inf_of_le_left h]
    · rwa [inf_of_le_right h]
  · rcases total a b ha hb with h | h
    · rw [sup_of_le_right h, inf_of_le_left h, sub_zero, add_comm]
    · rw [sup_of_le_left h, inf_of_le_right h, sub_zero]

private theorem sum_mem_lem_1660 (hY : WittSubspaceNs50.CoreArithmeticStruct494 r Y) (IsConvexMeasureExistsPred82 : WittSubspaceNs50.CoreArithmeticStruct494 r Z) (h0 : Y (-r) = Z (-r))
    (hc : ∀ i j, Y i ≤ Z j ∨ Z j ≤ Y i) (χ : L → ℝ) (h₀ : χ ⊥ = 0) :
    ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), χ (WittSubspaceNs50.conv r Y Z i) =
      ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) := by
  refine le_antisymm ?_ (sum_le_lem_1474 hY IsConvexMeasureExistsPred82 h0 hc χ h₀)
  have neg := sum_le_lem_1474 hY IsConvexMeasureExistsPred82 h0 hc (fun a => -χ a) (by rw [h₀, neg_zero])
  simpa only [← neg_add, Finset.sum_neg_distrib, neg_le_neg_iff] using neg
end Order

section ConvexMeasureNs544
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {y y' : M.F} {ρ ρ' : ℕ}

private theorem sum_mem_lem_1710 (h : ConvexMeasureNs2026.ConvexMeasureNs836 y ρ) (φ : M.Sub Unit → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.Ioc (-((ρ + k : ℕ) : ℤ)) (ρ + k : ℕ), φ (y.step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) + k * (φ ⊤ + φ ⊥) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have split : Finset.Ioc (-((ρ + (k + 1) : ℕ) : ℤ)) (ρ + (k + 1) : ℕ) = insert (-((ρ + k : ℕ) : ℤ))
        (insert (((ρ + k : ℕ) : ℤ) + 1) (Finset.Ioc (-((ρ + k : ℕ) : ℤ)) (ρ + k : ℕ))) := by
      ext i
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hk := h.mono (Nat.le_add_right ρ k)
    rw [split, Finset.sum_insert (by simp only [Finset.mem_Ioc, Finset.mem_insert]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega), ih, Int.cast_neg, Int.cast_add, Int.cast_one,
      Int.cast_natCast, hk.2.1, hk.2.2]
    push_cast
    ring

theorem sum_mem_lem_1338 (h : ConvexMeasureNs2026.ConvexMeasureNs836 y ρ) (h' : ConvexMeasureNs2026.ConvexMeasureNs836 y' ρ') (hc : IsConvexMeasureLePred70 y y') (φ : M.Sub Unit → ℝ) :
    ∑ i ∈ Finset.Ioc (-((ρ + ρ' : ℕ) : ℤ)) (ρ + ρ' : ℕ), φ ((y ⊞₂ y').step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) + ∑ i ∈ Finset.Ioc (-(ρ' : ℤ)) ρ', φ (y'.step i) := by
  have my := convex_measure_iff_lem_166.2 (h.mono (Nat.le_add_right ρ ρ'))
  have h_measurable_hyp := convex_measure_iff_lem_166.2 (h'.mono (Nat.le_add_left ρ' ρ))
  have floor : ⌊((ρ + ρ' : ℕ) : ℝ) / 1⌋₊ = ρ + ρ' := by rw [div_one, Nat.floor_natCast]
  obtain ⟨hY, top⟩ := my.convex_measure_eq_lem_4710 one_pos floor.le
  obtain ⟨IsConvexMeasureExistsPred82, top'⟩ := h_measurable_hyp.convex_measure_eq_lem_4710 one_pos floor.le
  have merge := sum_mem_lem_1660 hY IsConvexMeasureExistsPred82 (top.trans top'.symm) (fun i j => hc _ _) (fun U => φ U - φ ⊥) (sub_self _)
  have conv := fun i => my.convex_measure_prop_lem_1492 one_pos h_measurable_hyp i
  simp only [floor] at conv
  simp only [WittSubspaceNs50.conv, ← conv] at merge
  have wide := sum_mem_lem_1710 h φ ρ'
  have h_eq_hyp_7202 := sum_mem_lem_1710 h' φ ρ
  have h_eq_hyp_3176 := sum_mem_lem_1710 (h.box h') φ (ρ + ρ')
  rw [add_comm ρ' ρ] at h_eq_hyp_7202
  rw [← two_mul, Nat.cast_mul, Nat.cast_ofNat] at h_eq_hyp_3176
  simp only [mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Int.card_Ioc,
    nsmul_eq_mul, wide, h_eq_hyp_7202, h_eq_hyp_3176] at merge
  have count : (2 * ((ρ + ρ' : ℕ) : ℤ) - -(2 * ((ρ + ρ' : ℕ) : ℤ))).toNat =
      2 * (((ρ + ρ' : ℕ) : ℤ) - -((ρ + ρ' : ℕ) : ℤ)).toNat := by omega
  rw [count, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add (R := ℝ)] at merge
  linarith

theorem convex_measure_iff_lem_88 (U : M.Sub Unit) : ConvexMeasureNs2026.ConvexMeasureNs836 (FilteredRingGrading.propIndicator U : M.F) 1 := by
  refine ⟨fun a => ?_, FilteredRingGrading.convex_measure_le_lem_3596 U (by simp), FilteredRingGrading.convex_measure_eq_lem_5914 U (by simp)⟩
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by exact_mod_cast Int.ceil_le (z := 0)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by exact_mod_cast Int.ceil_le (z := 1)
  simp only [FilteredRingGrading.convex_measure_le_lem_1502, low, high]
end ConvexMeasureNs544

section CoreArithmeticNs908
variable {L : Type*} [CoreArithmeticExtendNs4 L] {y y' w w' : FilteredRingGrading L}

def ConvexMeasureClassesNs2 (w y : FilteredRingGrading L) : Prop := ∀ a, w.step a = ⊤ ∨ w.step a = ⊥ ∨ ∃ b, w.step a = y.step b

theorem ConvexMeasureClassesNs2.abs_eq_lem_1500 (h : ConvexMeasureClassesNs2 w y) (h' : ConvexMeasureClassesNs2 w' y') (hc : IsConvexMeasureLePred70 y y') : IsConvexMeasureLePred70 w w' := fun a b => by
  rcases h a with e | e | ⟨c, e⟩
  · exact .inr (e ▸ le_top)
  · exact .inl (e ▸ bot_le)
  rcases h' b with e' | e' | ⟨c', e'⟩
  · exact .inl (e' ▸ le_top)
  · exact .inr (e' ▸ bot_le)
  · exact e ▸ e' ▸ hc c c'

theorem ConvexMeasureClassesNs2.convex_measure_eq_lem_126 (h : ConvexMeasureClassesNs2 w y) (c : ℝ) : ConvexMeasureClassesNs2 (w.convex_measure_eq_lem_126 c) y := fun a => h (a - c)

theorem convex_measure_eq_lem_3012 (y : FilteredRingGrading L) (a : ℝ≥0) : ConvexMeasureClassesNs2 (y.convex_measure_le_lem_8 a) y := fun b => by
  rw [FilteredRingGrading.convex_measure_le_lem_2954]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨b, rfl⟩), .inr (.inl rfl)]

theorem convex_measure_le_lem_2244 (y : FilteredRingGrading L) (t : ℝ≥0) : ConvexMeasureClassesNs2 (t • y) y := fun b => by
  rw [FilteredRingGrading.convex_measure_eq_lem_14, FilteredRingGrading.convex_measure_eq_zero_lem_1130, FilteredRingGrading.convex_measure_le_lem_3048]
  split_ifs
  exacts [.inl rfl, .inr (.inl rfl), .inr (.inr ⟨_, rfl⟩)]

theorem sum_lt_lem_162 {U U' : L} (h : U' ≤ U) : IsConvexMeasureLePred70 (FilteredRingGrading.propIndicator U) (FilteredRingGrading.propIndicator U') := fun a b => by
  rw [FilteredRingGrading.convex_measure_le_lem_1502, FilteredRingGrading.convex_measure_le_lem_1502]
  split_ifs <;> simp [h]
end CoreArithmeticNs908

section Heights
variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {y y' : A.M.F} {ρ ρ' : ℕ}

private theorem sum_mem_lem_338 (polynomial_rings_eq_lem_7266 : A.ConvexMeasureReductionNs2 y) (h : ConvexMeasureNs2026.ConvexMeasureNs836 y ρ) :
    d.D y = -∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, d.deg (y.step i) := by
  simpa only [d.convex_measure_eq_zero_lem_158, d.convex_measure_eq_lem_5944] using d.sum_mem_lem_882 (MatrixLinearNs110.ConvexMeasureNs.triv A) polynomial_rings_eq_lem_7266 h

theorem convex_measure_le_lem_1824 (polynomial_rings_eq_lem_7266 : A.ConvexMeasureReductionNs2 y) (h_eq_hyp_1952 : A.ConvexMeasureReductionNs2 y') (h : ConvexMeasureNs2026.ConvexMeasureNs836 y ρ) (h' : ConvexMeasureNs2026.ConvexMeasureNs836 y' ρ') (hc : IsConvexMeasureLePred70 y y') :
    d.D (y ⊞₂ y') = d.D y + d.D y' := by
  rw [sum_mem_lem_338 d (polynomial_rings_eq_lem_7266.box h_eq_hyp_1952) (h.box h'), sum_mem_lem_338 d polynomial_rings_eq_lem_7266 h, sum_mem_lem_338 d h_eq_hyp_1952 h', sum_mem_lem_1338 h h' hc, neg_add]

theorem convex_measure_eq_lem_6352 (h : ConvexMeasureNs2026.ConvexMeasureNs836 y ρ) (h' : ConvexMeasureNs2026.ConvexMeasureNs836 y' ρ') (hc : IsConvexMeasureLePred70 y y') (z : A.M.F) (r : ℕ) (t : ℚ) :
    d.logAbsSumDef_2 (y ⊞₂ y') z (ρ + ρ') r t = d.logAbsSumDef_2 y z ρ r t + d.logAbsSumDef_2 y' z ρ' r t :=
  sum_mem_lem_1338 h h' hc fun U =>
    d.matrixDef_590 (MatrixLinearNs110.matrixDef_310 z r) (matrixDef_836 t r) U - ConvexMeasureNs826.matrixLinearDef_900 U * (z.integrable_integral_eq_of_tendsto_lem * Real.log |(t : ℝ)|)

theorem convex_measure_eq_of_prime_lem_26 (ℓ : Nat.Primes) (U U' : A.M.Sub Unit) : A.suppSumDef ℓ (FilteredRingGrading.propIndicator U) (FilteredRingGrading.propIndicator U') = A.matrixPrimeDef_8 ℓ U U' := by
  have m := convex_measure_iff_lem_166.2 (convex_measure_iff_lem_88 U)
  have m' := convex_measure_iff_lem_166.2 (convex_measure_iff_lem_88 U')
  have levels : Finset.Ioc (-(2 * (1 : ℕ) : ℤ)) (2 * (1 : ℕ)) = {-1, 0, 1, 2} := by decide
  have h_step_hyp_5674 : Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ) = {-1, 0, 1} := by decide
  rw [MatrixLinearNs110.sum_mem_lem_1862 ℓ one_pos m m']
  simp only [m.convex_measure_prop_lem_1492 one_pos m', div_one, Nat.floor_natCast, levels, h_step_hyp_5674]
  norm_num [FilteredRingGrading.convex_measure_le_lem_1502, MatrixLinearNs110.matrix_eq_lem_1346, MatrixLinearNs110.matrixPrimeDef_8]
  rw [(A.pl ℓ).T.convex_measure_eq_zero_lem_766 le_sup_left, (A.pl ℓ).T.convex_measure_eq_zero_lem_766 (le_sup_of_le_right le_sup_left),
    (A.pl ℓ).T.convex_measure_eq_zero_lem_766 le_rfl, sup_comm U', sup_comm (A.IsPolynomialRingsExistsPred102 ℓ U')]
  simp only [ENNReal.toReal_zero, zero_add, add_zero]

theorem log_prime_sum_eq_lem_6 {U U' : A.M.Sub Unit} (h : A.ConvexMeasureNs104 U) (h' : A.ConvexMeasureNs104 U') (t : ℝ≥0) (c c' : ℝ) :
    d.logPrimeSumDef_4 ((t • FilteredRingGrading.propIndicator U).convex_measure_eq_lem_126 c) ((t • FilteredRingGrading.propIndicator U').convex_measure_eq_lem_126 c') = t * (d.deg (U ⊔ U') + d.deg (U ⊓ U') -
      d.deg U - d.deg U' - ∑' ℓ : Nat.Primes, Real.log ℓ * A.matrixPrimeDef_8 ℓ U U') := by
  have box : (t • FilteredRingGrading.propIndicator U).convex_measure_eq_lem_126 c ⊞₂ (t • FilteredRingGrading.propIndicator U').convex_measure_eq_lem_126 c' =
      (t • (FilteredRingGrading.propIndicator (U ⊔ U') ⊞₂ FilteredRingGrading.propIndicator (U ⊓ U'))).convex_measure_eq_lem_126 (c' + c) := by
    rw [FilteredRingGrading.convex_measure_eq_lem_6664, convex_measure_eq_lem_5090, FilteredRingGrading.convex_measure_eq_lem_6664, convex_measure_eq_lem_5090, FilteredRingGrading.convex_measure_eq_lem_364, ← convex_measure_eq_lem_5054, FilteredRingGrading.abs_eq_lem_1098]
  have chain := convex_measure_le_lem_1824 d (MatrixLinearNs110.ConvexMeasureReductionNs2.propIndicator (h.sup h')) (MatrixLinearNs110.ConvexMeasureReductionNs2.propIndicator (h.inf h')) (convex_measure_iff_lem_88 _) (convex_measure_iff_lem_88 _)
    (sum_lt_lem_162 inf_le_sup)
  simp only [ConvexMeasureNs62.logPrimeSumDef_4, box, d.convex_measure_eq_lem_1554, chain, d.convex_measure_eq_lem_822, MatrixLinearNs110.convex_measure_eq_lem_1678, MatrixLinearNs110.abs_lt_lem_68, convex_measure_eq_of_prime_lem_26,
    mul_left_comm _ (t : ℝ), tsum_mul_left]
  ring

theorem convex_measure_exists_lem_492 (polynomial_rings_eq_lem_7266 : A.ConvexMeasureReductionNs2 y) (hy : ConvexMeasureNs2026.ConvexMeasureNs836 y ρ) (a : ℝ≥0) : ∃ w, A.ConvexMeasureReductionNs2 w ∧ d.D w ≤ d.D y ∧
    dist w (y.convex_measure_le_lem_8 a).matrix_linear_eq_lem_3254 ≤ 2 ∧ ConvexMeasureNs2026.ConvexMeasureNs836 w (2 * ⌈(a : ℝ)⌉₊) ∧ ConvexMeasureClassesNs2 w y := by
  have hm := CoreArithmeticNs1618.convex_measure_eq_lem_1214 A
  set n := ⌈(a : ℝ)⌉₊
  set m := (y.convex_measure_le_lem_8 n).integrable_integral_eq_of_tendsto_lem
  have mean : |m| ≤ n := CoreArithmeticNs1618.abs_le_lem_38 hm (FilteredRingGrading.convex_measure_prop_lem_1338 y n) (Nat.cast_nonneg n)
  have low : -(n : ℤ) ≤ ⌈-m⌉ := by
    exact_mod_cast (show -(n : ℝ) ≤ ⌈-m⌉ by linarith [(abs_le.1 mean).2, Int.le_ceil (-m)])
  have high : ⌈-m⌉ ≤ n := Int.ceil_le.2 (by push_cast; linarith [(abs_le.1 mean).1])
  refine ⟨(y.convex_measure_le_lem_8 n).convex_measure_eq_lem_126 (⌈-m⌉ : ℤ), (polynomial_rings_eq_lem_7266.convex_measure_le_lem_8 n).convex_measure_eq_lem_126 _, (CoreArithmeticNs1618.convex_measure_exists_lem_334 d _ _).trans_le (d.convex_measure_eventually_lem_166 polynomial_rings_eq_lem_7266 n),
    ?_, ((CoreArithmeticNs1618.convex_measure_iff_lem_282 hy n).convex_measure_eq_lem_126 _).mono (by omega), (convex_measure_eq_lem_3012 y n).convex_measure_eq_lem_126 _⟩
  have shift : dist ((y.convex_measure_le_lem_8 n).convex_measure_eq_lem_126 (⌈-m⌉ : ℤ)) (y.convex_measure_le_lem_8 n).matrix_linear_eq_lem_3254 ≤ 1 := by
    have e : (y.convex_measure_le_lem_8 n).convex_measure_eq_lem_126 (⌈-m⌉ : ℤ) = (y.convex_measure_le_lem_8 n).matrix_linear_eq_lem_3254.convex_measure_eq_lem_126 (⌈-m⌉ + m) := by
      rw [FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.convex_measure_eq_lem_364]
      congr 1
      ring
    rw [e, FilteredRingGrading.sqrt_abs_le_lem_10 hm, abs_le]
    constructor <;> linarith [Int.le_ceil (-m), Int.ceil_lt_add_one (-m)]
  have level : dist (y.convex_measure_le_lem_8 n).matrix_linear_eq_lem_3254 (y.convex_measure_le_lem_8 a).matrix_linear_eq_lem_3254 ≤ 1 := by
    refine (FilteredRingGrading.abs_le_lem_1176 hm _ _).trans ((CoreArithmeticNs1618.abs_le_lem_166 hm y n a).trans ?_)
    rw [NNReal.coe_natCast, abs_le]
    constructor <;> linarith [Nat.le_ceil (a : ℝ), Nat.ceil_lt_add_one a.coe_nonneg]
  linarith [dist_triangle ((y.convex_measure_le_lem_8 n).convex_measure_eq_lem_126 (⌈-m⌉ : ℤ)) (y.convex_measure_le_lem_8 n).matrix_linear_eq_lem_3254 (y.convex_measure_le_lem_8 a).matrix_linear_eq_lem_3254]
end Heights

end PlacedTensorLiouville.Heights.ConvexMeasureOrderNs4
