module

public import Proofs.ConvexMeasure.FilteredRingGradingConvexMeasureLePart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMemIntegralPart2
import Proofs.ConvexMeasure.CoreArithmeticNs1618LatticeConvexMeasureLePart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.Heights.ConvexMeasureOrderNs4
open CoreArithmeticNs3666

section Order
variable {L : Type*} [Lattice L] [OrderBot L] [IsModularLattice L] {r : ℕ} {Y Z : ℤ → L}

private theorem sum_mem_lem_1660 (hY : WittSubspaceNs50.CoreArithmeticStruct494 r Y) (IsConvexMeasureExistsPred82 : WittSubspaceNs50.CoreArithmeticStruct494 r Z)
    (h0 : Y (-r) = Z (-r)) (hc : ∀ i j, Y i ≤ Z j ∨ Z j ≤ Y i) (χ : L → ℝ) (h₀ : χ ⊥ = 0) :
    ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), χ (WittSubspaceNs50.conv r Y Z i) =
      ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) := by
  let P : L → Prop := fun a => a = ⊥ ∨ ∃ j, a = Y j ∨ a = Z j
  have cmp : ∀ a b, P a → P b → a ≤ b ∨ b ≤ a := by
    rintro a b (rfl | ⟨i, rfl | rfl⟩) (rfl | ⟨j, rfl | rfl⟩)
    all_goals first
      | exact Or.inl bot_le | exact Or.inr bot_le | exact hc i j | exact (hc j i).symm
      | exact ((le_total i j).imp (hY.anti ·) (hY.anti ·)).symm
      | exact ((le_total i j).imp (IsConvexMeasureExistsPred82.anti ·) (IsConvexMeasureExistsPred82.anti ·)).symm
  obtain ⟨q, hq⟩ : ∃ q : ℕ, 2 * r ≤ 2 ^ q := ⟨2 * r, Nat.lt_two_pow_self.le⟩
  have key (χ : L → ℝ) (h₀ : χ ⊥ = 0) := WittSubspaceNs50.sum_le_lem_928 hY IsConvexMeasureExistsPred82 hq h0 P
    (fun j => ⟨.inr ⟨j, .inl rfl⟩, .inr ⟨j, .inr rfl⟩⟩)
    (fun a b ha hb => (cmp a b ha hb).elim (fun h => (sup_eq_right.2 h).symm ▸ hb)
      fun h => (sup_eq_left.2 h).symm ▸ ha)
    (fun a b ha hb => (cmp a b ha hb).elim (fun h => (inf_eq_left.2 h).symm ▸ ha)
      fun h => (inf_eq_right.2 h).symm ▸ hb)
    χ h₀ 0 fun a b ha hb => by
      rcases cmp a b ha hb with h | h
      · rw [sup_eq_right.2 h, inf_eq_left.2 h]; linarith
      · rw [sup_eq_left.2 h, inf_eq_right.2 h]; linarith
  have h₁ := key (-χ ·) (by simp [h₀])
  simp only [mul_zero, sub_zero, ← neg_add, Finset.sum_neg_distrib, neg_le_neg_iff] at h₁
  exact le_antisymm h₁ (by simpa using key χ h₀)

end Order

section ConvexMeasureNs544
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {y y' : M.F} {ρ ρ' : ℕ}

private theorem sum_mem_lem_556 (f : ℤ → ℝ) {a b c : ℤ} (h₁ : a ≤ b) (h₂ : b ≤ c) :
    ∑ i ∈ Finset.Ioc a b, f i + ∑ i ∈ Finset.Ioc b c, f i = ∑ i ∈ Finset.Ioc a c, f i := by
  rw [← Finset.sum_union (Finset.disjoint_left.2 fun i hi hi' => by
    simp only [Finset.mem_Ioc] at hi hi'; omega)]
  congr 1; ext i; simp only [Finset.mem_union, Finset.mem_Ioc]; omega

private theorem sum_le_lem_1188 (h : ConvexMeasureNs2026.ConvexMeasureNs836 y ρ) {i : ℤ} (hi : i ≤ -(ρ : ℤ)) : y.step i = ⊤ := by
  have le := y.anti (show (i : ℝ) ≤ -(ρ : ℝ) by exact_mod_cast hi)
  rw [h.2.1] at le
  exact top_unique le

private theorem convex_measure_eq_lem_3532 (h : ConvexMeasureNs2026.ConvexMeasureNs836 y ρ) {i : ℤ} (hi : (ρ : ℤ) < i) : y.step i = ⊥ := by
  have le := y.anti (show (ρ : ℝ) + 1 ≤ i by exact_mod_cast Int.add_one_le_iff.2 hi)
  rw [h.2.2] at le
  exact le_bot_iff.1 le

private theorem sum_mem_lem_1710 (h : ConvexMeasureNs2026.ConvexMeasureNs836 y ρ) (φ : M.Sub Unit → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.Ioc (-((ρ + k : ℕ) : ℤ)) (ρ + k : ℕ), φ (y.step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) + k * (φ ⊤ + φ ⊥) := by
  have e1 := sum_mem_lem_556 (fun i : ℤ => φ (y.step i))
    (show -((ρ + k : ℕ) : ℤ) ≤ -(ρ : ℤ) by omega) (show -(ρ : ℤ) ≤ ρ by omega)
  have e2 := sum_mem_lem_556 (fun i : ℤ => φ (y.step i))
    (show -((ρ + k : ℕ) : ℤ) ≤ ρ by omega) (show (ρ : ℤ) ≤ (ρ + k : ℕ) by omega)
  have t1 : ∑ i ∈ Finset.Ioc (-((ρ + k : ℕ) : ℤ)) (-(ρ : ℤ)), φ (y.step i) = k * φ ⊤ := by
    rw [Finset.sum_congr rfl fun i hi => by rw [sum_le_lem_1188 h (Finset.mem_Ioc.1 hi).2],
      Finset.sum_const,
      Int.card_Ioc, nsmul_eq_mul, show (-(ρ : ℤ) - -((ρ + k : ℕ) : ℤ)).toNat = k by omega]
  have t2 : ∑ i ∈ Finset.Ioc (ρ : ℤ) (ρ + k : ℕ), φ (y.step i) = k * φ ⊥ := by
    rw [Finset.sum_congr rfl fun i hi => by rw [convex_measure_eq_lem_3532 h (Finset.mem_Ioc.1 hi).1],
      Finset.sum_const,
      Int.card_Ioc, nsmul_eq_mul, show (((ρ + k : ℕ) : ℤ) - ρ).toNat = k by omega]
  linarith

private theorem convex_measure_eq_lem_5266 (h : ConvexMeasureNs2026.ConvexMeasureNs836 y ρ) (h' : ConvexMeasureNs2026.ConvexMeasureNs836 y' ρ') (c : ℝ) :
    (y ⊞₂ y').step c =
      WittSubspaceNs50.conv (ρ + ρ') (fun j : ℤ => y.step j) (fun j : ℤ => y'.step j) ⌈c⌉ := by
  have hy : ConvexMeasureNs1194 y 1 ((ρ + ρ' : ℕ) : ℝ) := convex_measure_iff_lem_166.2 (h.core_arithmetic_le_lem_78 (Nat.le_add_right ρ ρ'))
  have hy' : ConvexMeasureNs1194 y' 1 ((ρ + ρ' : ℕ) : ℝ) := convex_measure_iff_lem_166.2 (h'.core_arithmetic_le_lem_78 (Nat.le_add_left ρ' ρ))
  rw [ConvexMeasureNs1194.convex_measure_eq_lem_718 one_pos hy hy' c]
  simp only [div_one, mul_one, Nat.floor_natCast]

private theorem core_arithmetic_prop_lem_2384 (h : ConvexMeasureNs2026.ConvexMeasureNs836 y ρ) (h' : ConvexMeasureNs2026.ConvexMeasureNs836 y' ρ') :
    ConvexMeasureNs2026.ConvexMeasureNs836 (y ⊞₂ y') (ρ + ρ') := by
  refine ⟨fun a => by rw [convex_measure_eq_lem_5266 h h', convex_measure_eq_lem_5266 h h', Int.ceil_intCast], ?_, ?_⟩
  · have le := FilteredRingGrading.convex_measure_le_lem_2156 y y' (-(ρ : ℝ)) (-(ρ' : ℝ))
    rw [h.2.1, h'.2.1, top_inf_eq,
      show -(ρ : ℝ) + -(ρ' : ℝ) = -((ρ + ρ' : ℕ) : ℝ) by push_cast; ring] at le
    exact top_unique le
  · rw [convex_measure_eq_lem_5266 h h', show ((ρ + ρ' : ℕ) : ℝ) + 1 = ((ρ + ρ' + 1 : ℤ) : ℝ) by push_cast; ring,
      Int.ceil_intCast]
    refine le_bot_iff.1 (Finset.sup_le fun j _ => ?_)
    dsimp only
    rcases le_or_gt j ρ with hj | hj
    · rw [convex_measure_eq_lem_3532 h' (show (ρ' : ℤ) < ρ + ρ' + 1 - j by omega)]; exact inf_le_right
    · rw [convex_measure_eq_lem_3532 h hj]; exact inf_le_left

theorem sum_mem_lem_1338 (h : ConvexMeasureNs2026.ConvexMeasureNs836 y ρ) (h' : ConvexMeasureNs2026.ConvexMeasureNs836 y' ρ') (hc : IsConvexMeasureLePred70 y y')
    (φ : M.Sub Unit → ℝ) :
    ∑ i ∈ Finset.Ioc (-((ρ + ρ' : ℕ) : ℤ)) (ρ + ρ' : ℕ), φ ((y ⊞₂ y').step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) +
        ∑ i ∈ Finset.Ioc (-(ρ' : ℤ)) ρ', φ (y'.step i) := by
  obtain ⟨r, hr⟩ : ∃ r, r = ρ + ρ' := ⟨_, rfl⟩
  rw [← hr]
  have hb : ConvexMeasureNs2026.ConvexMeasureNs836 (y ⊞₂ y') r := hr ▸ core_arithmetic_prop_lem_2384 h h'
  have hconv : ∀ x : ℤ,
      WittSubspaceNs50.conv r (fun j : ℤ => y.step j) (fun j : ℤ => y'.step j) x = (y ⊞₂ y').step x :=
    fun x => by rw [hr, convex_measure_eq_lem_5266 h h', Int.ceil_intCast]
  have hy := (ConvexMeasureNs1194.convex_measure_eq_lem_4710 one_pos (convex_measure_iff_lem_166.2 (h.core_arithmetic_le_lem_78 (Nat.le_add_right ρ ρ'))) (r := r)
    (by rw [div_one, Nat.floor_natCast, hr])).1
  have hy' := (ConvexMeasureNs1194.convex_measure_eq_lem_4710 one_pos (convex_measure_iff_lem_166.2 (h'.core_arithmetic_le_lem_78 (Nat.le_add_left ρ' ρ))) (r := r)
    (by rw [div_one, Nat.floor_natCast, hr])).1
  simp only [mul_one] at hy hy'
  have h0 : y.step ((-(r : ℤ) : ℤ) : ℝ) = y'.step ((-(r : ℤ) : ℤ) : ℝ) := by
    rw [sum_le_lem_1188 (h.core_arithmetic_le_lem_78 (hr ▸ Nat.le_add_right ρ ρ')) le_rfl,
      sum_le_lem_1188 (h'.core_arithmetic_le_lem_78 (hr ▸ Nat.le_add_left ρ' ρ)) le_rfl]
  have main := sum_mem_lem_1660 hy hy' h0 (fun i j => hc i j) (fun S => φ S - φ ⊥) (sub_self _)
  simp only [hconv, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Int.card_Ioc, nsmul_eq_mul] at main
  have a1 := sum_mem_lem_1710 hb φ r
  have a2 := sum_mem_lem_1710 h φ ρ'
  have a3 := sum_mem_lem_1710 h' φ ρ
  rw [← hr] at a2
  rw [show ρ' + ρ = r by omega] at a3
  have hrR : (r : ℝ) = ρ + ρ' := by rw [hr]; push_cast; ring
  rw [show -((r + r : ℕ) : ℤ) = -(2 * r : ℤ) by push_cast; ring,
    show ((r + r : ℕ) : ℤ) = 2 * r by push_cast; ring] at a1
  rw [show (2 * (r : ℤ) - -(2 * r)).toNat = 4 * r by omega,
    show ((r : ℤ) - -r).toNat = 2 * r by omega] at main
  push_cast at main
  linear_combination -a1 + main + a2 + a3 - (φ ⊤ + φ ⊥) * hrR

theorem convex_measure_iff_lem_88 (U : M.Sub Unit) : ConvexMeasureNs2026.ConvexMeasureNs836 (FilteredRingGrading.propIndicator U : M.F) 1 := by
  refine ⟨fun a => ?_, FilteredRingGrading.convex_measure_le_lem_3596 U (by norm_num),
    FilteredRingGrading.convex_measure_eq_lem_5914 U (by norm_num)⟩
  have h0 : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [Int.cast_nonpos, Int.ceil_nonpos]
  have h1 : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by
    rw [show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num, Int.cast_le, Int.ceil_le]
  simp only [FilteredRingGrading.convex_measure_le_lem_1502, h0, h1]

end ConvexMeasureNs544

section CoreArithmeticNs908
variable {L : Type*} [CoreArithmeticExtendNs4 L] {y y' w w' : FilteredRingGrading L}

def ConvexMeasureClassesNs2 (w y : FilteredRingGrading L) : Prop := ∀ a, w.step a = ⊤ ∨ w.step a = ⊥ ∨ ∃ b, w.step a = y.step b

theorem ConvexMeasureClassesNs2.abs_eq_lem_1500 (h : ConvexMeasureClassesNs2 w y) (h' : ConvexMeasureClassesNs2 w' y') (hc : IsConvexMeasureLePred70 y y') : IsConvexMeasureLePred70 w w' := by
  intro a b
  rcases h a with ha | ha | ⟨c, hca⟩
  · exact Or.inr (by rw [ha]; exact le_top)
  · exact Or.inl (by rw [ha]; exact bot_le)
  rcases h' b with hb | hb | ⟨e, h_step_hyp_48370⟩
  · exact Or.inl (by rw [hb]; exact le_top)
  · exact Or.inr (by rw [hb]; exact bot_le)
  · rw [hca, h_step_hyp_48370]; exact hc c e

theorem ConvexMeasureClassesNs2.convex_measure_eq_lem_126 (h : ConvexMeasureClassesNs2 w y) (c : ℝ) : ConvexMeasureClassesNs2 (w.convex_measure_eq_lem_126 c) y := fun a => by
  rw [FilteredRingGrading.convex_measure_eq_zero_lem_412]; exact h (a - c)

theorem convex_measure_eq_lem_3012 (y : FilteredRingGrading L) (a : ℝ≥0) : ConvexMeasureClassesNs2 (y.convex_measure_le_lem_8 a) y := fun b => by
  rw [FilteredRingGrading.convex_measure_le_lem_2954]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inr ⟨b, rfl⟩)
  · exact Or.inr (Or.inl rfl)

theorem convex_measure_le_lem_2244 (y : FilteredRingGrading L) (t : ℝ≥0) : ConvexMeasureClassesNs2 (t • y) y := fun b => by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [CoreArithmeticNs3666.zero_smul', FilteredRingGrading.convex_measure_ne_zero_lem_168]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨b / t, FilteredRingGrading.convex_measure_eq_lem_7182 ht y b⟩)

theorem sum_lt_lem_162 {U U' : L} (h : U' ≤ U) : IsConvexMeasureLePred70 (FilteredRingGrading.propIndicator U) (FilteredRingGrading.propIndicator U') := by
  intro a b
  simp only [FilteredRingGrading.convex_measure_le_lem_1502]
  split_ifs <;> simp [h]

end CoreArithmeticNs908

section Heights
variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {y y' : A.M.F} {ρ ρ' : ℕ}

private theorem sum_mem_lem_338 (h : ConvexMeasureNs2026.ConvexMeasureNs836 y ρ) :
    d.D y = -∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, d.deg (y.step i) := by
  rw [ConvexMeasureNs62.D,
    (convex_measure_iff_lem_166.2 h).sum_integral_mem_lem_10 one_pos d.deg d.matrix_linear_eq_zero_lem_1686 d.matrix_log_prime_eq_zero_lem (r := ρ) (by simp)]
  simp

theorem convex_measure_le_lem_1824 (polynomial_rings_eq_lem_7266 : A.ConvexMeasureReductionNs2 y) (h_eq_hyp_1952 : A.ConvexMeasureReductionNs2 y') (h : ConvexMeasureNs2026.ConvexMeasureNs836 y ρ) (h' : ConvexMeasureNs2026.ConvexMeasureNs836 y' ρ')
    (hc : IsConvexMeasureLePred70 y y') :
    d.D (y ⊞₂ y') = d.D y + d.D y' := by
  rw [sum_mem_lem_338 d (core_arithmetic_prop_lem_2384 h h'), sum_mem_lem_338 d h, sum_mem_lem_338 d h', sum_mem_lem_1338 h h' hc d.deg]
  ring

theorem convex_measure_eq_lem_6352 (h : ConvexMeasureNs2026.ConvexMeasureNs836 y ρ) (h' : ConvexMeasureNs2026.ConvexMeasureNs836 y' ρ') (hc : IsConvexMeasureLePred70 y y') (z : A.M.F) (r : ℕ)
    (t : ℚ) :
    d.logAbsSumDef_2 (y ⊞₂ y') z (ρ + ρ') r t = d.logAbsSumDef_2 y z ρ r t + d.logAbsSumDef_2 y' z ρ' r t := by
  simp only [ConvexMeasureNs62.logAbsSumDef_2]
  exact sum_mem_lem_1338 h h' hc fun S =>
    d.matrixDef_590 (MatrixLinearNs110.matrixDef_310 z r) (matrixDef_836 t r) S - ConvexMeasureNs826.matrixLinearDef_900 S * (z.integrable_integral_eq_of_tendsto_lem * Real.log |(t : ℝ)|)

theorem convex_measure_eq_of_prime_lem_26 (ℓ : Nat.Primes) (U U' : A.M.Sub Unit) :
    A.suppSumDef ℓ (FilteredRingGrading.propIndicator U) (FilteredRingGrading.propIndicator U') = A.matrixPrimeDef_8 ℓ U U' := by
  have hU : ConvexMeasureNs1194 (FilteredRingGrading.propIndicator U : A.M.F) 1 ((1 : ℕ) : ℝ) := convex_measure_iff_lem_166.2 (convex_measure_iff_lem_88 U)
  have hU' : ConvexMeasureNs1194 (FilteredRingGrading.propIndicator U' : A.M.F) 1 ((1 : ℕ) : ℝ) := convex_measure_iff_lem_166.2 (convex_measure_iff_lem_88 U')
  rw [MatrixLinearNs110.sum_mem_lem_1862 ℓ one_pos hU hU']
  simp only [ConvexMeasureNs1194.convex_measure_prop_lem_1492 one_pos hU hU']
  simp only [Nat.cast_one, div_one, Nat.floor_one, mul_one, one_mul]
  rw [show Finset.Ioc (-2 : ℤ) 2 = {-1, 0, 1, 2} by decide,
    show Finset.Icc (-(1 : ℤ)) 1 = {-1, 0, 1} by decide]
  have r1 : (A.pl ℓ).T.rel (A.IsPolynomialRingsExistsPred102 ℓ (⊤ : A.M.Sub Unit)) (A.IsPolynomialRingsExistsPred102 ℓ ⊤ ⊔ A.IsPolynomialRingsExistsPred102 ℓ U) = 0 :=
    (A.pl ℓ).T.convex_measure_eq_zero_lem_766 le_sup_left
  have r2 :
      (A.pl ℓ).T.rel (A.IsPolynomialRingsExistsPred102 ℓ (⊤ : A.M.Sub Unit)) (A.IsPolynomialRingsExistsPred102 ℓ U' ⊔ (A.IsPolynomialRingsExistsPred102 ℓ ⊤ ⊔ A.IsPolynomialRingsExistsPred102 ℓ U)) = 0 :=
    (A.pl ℓ).T.convex_measure_eq_zero_lem_766 (le_sup_left.trans le_sup_right)
  have matrix_linear_le_lem_238 : ∀ S : A.M.Sub Unit, (A.pl ℓ).T.rel (A.IsPolynomialRingsExistsPred102 ℓ S) (A.IsPolynomialRingsExistsPred102 ℓ S) = 0 := fun S =>
    (A.pl ℓ).T.convex_measure_eq_zero_lem_766 le_rfl
  simp [FilteredRingGrading.convex_measure_le_lem_1502]
  rw [r1, r2, ite_eq_left (by norm_num), MatrixLinearNs110.matrix_eq_lem_1346, bot_sup_eq, bot_sup_eq, matrix_linear_le_lem_238, sup_comm U' U,
    sup_comm (A.IsPolynomialRingsExistsPred102 ℓ U') (A.IsPolynomialRingsExistsPred102 ℓ U)]
  simp [MatrixLinearNs110.matrixPrimeDef_8]

theorem log_prime_sum_eq_lem_6 {U U' : A.M.Sub Unit} (h : A.ConvexMeasureNs104 U) (h' : A.ConvexMeasureNs104 U') (t : ℝ≥0) (c c' : ℝ) :
    d.logPrimeSumDef_4 ((t • FilteredRingGrading.propIndicator U).convex_measure_eq_lem_126 c) ((t • FilteredRingGrading.propIndicator U').convex_measure_eq_lem_126 c') =
      t * (d.deg (U ⊔ U') + d.deg (U ⊓ U') -
      d.deg U - d.deg U' - ∑' ℓ : Nat.Primes, Real.log ℓ * A.matrixPrimeDef_8 ℓ U U') := by
  have prod_prop_lem : (t • FilteredRingGrading.propIndicator U).convex_measure_eq_lem_126 c ⊞₂ (t • FilteredRingGrading.propIndicator U').convex_measure_eq_lem_126 c' =
      (t • (FilteredRingGrading.propIndicator (U ⊔ U') ⊞₂ FilteredRingGrading.propIndicator (U ⊓ U'))).convex_measure_eq_lem_126 (c' + c) := by
    rw [FilteredRingGrading.convex_measure_eq_lem_6664, CoreArithmeticNs3666.convex_measure_eq_lem_5090 (t • FilteredRingGrading.propIndicator U) ((t • FilteredRingGrading.propIndicator U').convex_measure_eq_lem_126 c'),
      FilteredRingGrading.convex_measure_eq_lem_6664, FilteredRingGrading.convex_measure_eq_lem_364, CoreArithmeticNs3666.convex_measure_eq_lem_5090 (t • FilteredRingGrading.propIndicator U') (t • FilteredRingGrading.propIndicator U),
      ← CoreArithmeticNs3666.convex_measure_eq_lem_5054, FilteredRingGrading.abs_eq_lem_1098]
  have hsup := MatrixLinearNs110.convex_measure_eq_lem_6516 h h'
  have hinf := MatrixLinearNs110.convex_measure_eq_lem_690 h h'
  have hD : d.D ((t • FilteredRingGrading.propIndicator U).convex_measure_eq_lem_126 c ⊞₂ (t • FilteredRingGrading.propIndicator U').convex_measure_eq_lem_126 c') =
      -(t * (d.deg (U ⊔ U') + d.deg (U ⊓ U'))) := by
    rw [prod_prop_lem, d.convex_measure_eq_lem_1554,
      convex_measure_le_lem_1824 d (MatrixLinearNs110.ConvexMeasureReductionNs2.propIndicator hsup) (MatrixLinearNs110.ConvexMeasureReductionNs2.propIndicator hinf) (convex_measure_iff_lem_88 _) (convex_measure_iff_lem_88 _)
      (sum_lt_lem_162 inf_le_sup), d.convex_measure_eq_lem_822, d.convex_measure_eq_lem_822]
    ring
  have hcol : ∀ ℓ : Nat.Primes,
      A.suppSumDef ℓ ((t • FilteredRingGrading.propIndicator U).convex_measure_eq_lem_126 c) ((t • FilteredRingGrading.propIndicator U').convex_measure_eq_lem_126 c') =
      t * A.matrixPrimeDef_8 ℓ U U' := fun ℓ => by rw [MatrixLinearNs110.convex_measure_eq_lem_1678, MatrixLinearNs110.abs_lt_lem_68, convex_measure_eq_of_prime_lem_26]
  simp only [ConvexMeasureNs62.logPrimeSumDef_4, hD, d.convex_measure_eq_lem_1554, d.convex_measure_eq_lem_822, hcol, mul_left_comm _ (t : ℝ), tsum_mul_left]
  ring

theorem convex_measure_exists_lem_492 (polynomial_rings_eq_lem_7266 : A.ConvexMeasureReductionNs2 y) (hy : ConvexMeasureNs2026.ConvexMeasureNs836 y ρ) (a : ℝ≥0) : ∃ w, A.ConvexMeasureReductionNs2 w ∧ d.D w ≤ d.D y ∧
    dist w (y.convex_measure_le_lem_8 a).matrix_linear_eq_lem_3254 ≤ 2 ∧ ConvexMeasureNs2026.ConvexMeasureNs836 w (2 * ⌈(a : ℝ)⌉₊) ∧ ConvexMeasureClassesNs2 w y := by
  have hm := CoreArithmeticNs1618.convex_measure_eq_lem_1214 A
  set n := ⌈(a : ℝ)⌉₊
  have hx : ConvexMeasureNs2026.ConvexMeasureNs836 (y.convex_measure_le_lem_8 n) n := CoreArithmeticNs1618.convex_measure_iff_lem_282 hy n
  set m := (y.convex_measure_le_lem_8 n).integrable_integral_eq_of_tendsto_lem with h_step_hyp_22828
  have hmn : |m| ≤ n := CoreArithmeticNs1618.abs_le_lem_38 hm hx.computable_exists_lem_38 (Nat.cast_nonneg _)
  have k₁ : -m ≤ (⌈-m⌉ : ℤ) := Int.le_ceil _
  have k₂ : ((⌈-m⌉ : ℤ) : ℝ) < -m + 1 := Int.ceil_lt_add_one _
  refine ⟨(y.convex_measure_le_lem_8 n).convex_measure_eq_lem_126 (⌈-m⌉ : ℤ), (polynomial_rings_eq_lem_7266.convex_measure_le_lem_8 n).convex_measure_eq_lem_126 _, ?_, ?_, ?_,
    (convex_measure_eq_lem_3012 y n).convex_measure_eq_lem_126 _⟩
  · rw [CoreArithmeticNs1618.convex_measure_exists_lem_334]; exact d.convex_measure_eventually_lem_166 polynomial_rings_eq_lem_7266 n
  · have e₁ : dist ((y.convex_measure_le_lem_8 n).convex_measure_eq_lem_126 (⌈-m⌉ : ℤ)) (y.convex_measure_le_lem_8 n).matrix_linear_eq_lem_3254 ≤ 1 := by
      rw [← FilteredRingGrading.convex_measure_eq_lem_6644 hm (y.convex_measure_le_lem_8 n) (⌈-m⌉ : ℤ), CoreArithmeticNs1618.abs_le_lem_2408 hm]
      simp only [FilteredRingGrading.convex_measure_eq_zero_lem_802, hm, mul_one, ← h_step_hyp_22828]
      rw [abs_le]; constructor <;> linarith
    have e₂ : dist (y.convex_measure_le_lem_8 n).matrix_linear_eq_lem_3254 (y.convex_measure_le_lem_8 a).matrix_linear_eq_lem_3254 ≤ 1 := by
      refine (FilteredRingGrading.abs_le_lem_1176 hm _ _).trans ((CoreArithmeticNs1618.abs_le_lem_166 hm y _ _).trans ?_)
      have c₁ : (a : ℝ) ≤ n := Nat.le_ceil _
      have c₂ : (n : ℝ) < a + 1 := Nat.ceil_lt_add_one a.coe_nonneg
      push_cast
      rw [abs_le]; constructor <;> linarith
    linarith [dist_triangle ((y.convex_measure_le_lem_8 n).convex_measure_eq_lem_126 (⌈-m⌉ : ℤ)) (y.convex_measure_le_lem_8 n).matrix_linear_eq_lem_3254 (y.convex_measure_le_lem_8 a).matrix_linear_eq_lem_3254]
  · refine (hx.convex_measure_eq_lem_126 _).core_arithmetic_le_lem_78 ?_
    rw [abs_le] at hmn
    have v₁ : -(n : ℤ) ≤ ⌈-m⌉ := by exact_mod_cast (show -(n : ℝ) ≤ (⌈-m⌉ : ℤ) by linarith)
    have v₂ : ⌈-m⌉ < (n : ℤ) + 1 := by exact_mod_cast (show ((⌈-m⌉ : ℤ) : ℝ) < n + 1 by linarith)
    omega

end Heights

end PlacedTensorLiouville.Heights.ConvexMeasureOrderNs4
