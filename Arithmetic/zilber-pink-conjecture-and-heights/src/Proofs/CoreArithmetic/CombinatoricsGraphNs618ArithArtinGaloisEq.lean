module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618LogSum12
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CardLe90
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleLogLePrime
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMemPart2
import Proofs.ConvexMeasure.CoreArithmeticNs1618LatticeConvexMeasureLePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666

section Arith
variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A)

theorem artin_galois_eq_lem_7050 (ν : MatrixLinearNs110.ConvexMeasureNs A) (y : A.M.F) : d.logSumDef_14 ν y = d.D y - zmodDef_96 ν y := rfl

theorem artin_galois_eq_lem_1624 (y : A.M.F) : d.D y.matrix_linear_eq_lem_3254 = d.D y := by
  have h := d.convex_measure_eq_lem_1554 1 (-y.integrable_integral_eq_of_tendsto_lem) y
  rw [one_smul, NNReal.coe_one, one_mul] at h
  rw [FilteredRingGrading.matrix_linear_eq_lem_3254]
  exact h

theorem artin_galois_eq_lem_9982 (ν : MatrixLinearNs110.ConvexMeasureNs A) (y : A.M.F) : zmodDef_96 ν y.matrix_linear_eq_lem_3254 = zmodDef_96 ν y := by
  unfold zmodDef_96
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have h := (A.pl ℓ).convex_measure_eq_lem_1024 1 (-y.integrable_integral_eq_of_tendsto_lem) y (ν.n ℓ)
  rw [one_smul, NNReal.coe_one, one_mul] at h
  rw [FilteredRingGrading.matrix_linear_eq_lem_3254, h]

theorem artin_galois_le_lem_3676 (ν : MatrixLinearNs110.ConvexMeasureNs A) (y : A.M.F) : d.logSumDef_14 ν y.matrix_linear_eq_lem_3254 = d.logSumDef_14 ν y := by
  rw [artin_galois_eq_lem_7050, artin_galois_eq_lem_7050, artin_galois_eq_lem_1624, artin_galois_eq_lem_9982]

theorem artin_galois_le_lem_3294 (ν : MatrixLinearNs110.ConvexMeasureNs A) : 0 ≤ logSumDef_12 ν :=
  Finset.sum_nonneg fun ℓ _ =>
    mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) dist_nonneg

theorem abs_le_lem_2020 (ν : MatrixLinearNs110.ConvexMeasureNs A) (y y' : A.M.F) :
    |zmodDef_96 ν y - zmodDef_96 ν y'| ≤ dist y y' * logSumDef_12 ν := by
  unfold zmodDef_96 logSumDef_12
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ => ?_)
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log ℓ := Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  have key := ((A.pl ℓ).abs_eq_zero_lem_218 y y').2.2.2.2 (ν.n ℓ) Chain2.o (ν.convex_measure_eq_lem_7024 ℓ) (A.pl ℓ).convex_measure_eq_zero_lem_570
  simp only [(A.pl ℓ).convex_measure_eq_zero_lem_268, sub_zero] at key
  have hc : dist y.matrix_linear_eq_lem_3254 y'.matrix_linear_eq_lem_3254 ≤ dist y y' := FilteredRingGrading.abs_le_lem_1176 (convex_measure_eq_lem_2252 A) y y'
  calc |Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ) - Real.log ℓ * (A.pl ℓ).b y' (ν.n ℓ)|
      = Real.log ℓ * |(A.pl ℓ).b y (ν.n ℓ) - (A.pl ℓ).b y' (ν.n ℓ)| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg diff_on_diff_exists_lem_8]
    _ ≤ Real.log ℓ * (dist y y' * dist (ν.n ℓ) Chain2.o) :=
        mul_le_mul_of_nonneg_left (key.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)) diff_on_diff_exists_lem_8
    _ = dist y y' * (Real.log ℓ * dist (ν.n ℓ) Chain2.o) := by ring

theorem abs_sum_mem_lem_52 (y : A.M.F) : dist y.matrix_linear_eq_lem_3254 y = |y.integrable_integral_eq_of_tendsto_lem| := by
  rw [dist_comm]
  exact Heights.CoreArithmeticNs1618.abs_le_lem_2408 (convex_measure_eq_lem_2252 A) y

theorem sum_eq_zero_lem_222 (y : A.M.F) : y.matrix_linear_eq_lem_3254.integrable_integral_eq_of_tendsto_lem = 0 := FilteredRingGrading.convex_measure_eq_zero_lem_532 (convex_measure_eq_lem_2252 A) y

theorem artin_galois_eq_zero_lem_582 {σ : Type} (s : Finset σ) (p : σ → A.M.F) : (core_arithmetic_prop_lem_1546 s p).integrable_integral_eq_of_tendsto_lem = ∑ i ∈ s, (p i).integrable_integral_eq_of_tendsto_lem := by
  have key : ∀ l : List A.M.F, (l.foldr (· ⊞₂ ·) 0).integrable_integral_eq_of_tendsto_lem = (l.map FilteredRingGrading.integrable_integral_eq_of_tendsto_lem).sum := by
    intro l
    induction l with
    | nil => simpa using FilteredRingGrading.convex_measure_eq_zero_lem_854
    | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, FilteredRingGrading.convex_measure_eq_lem_1062, ih]
  unfold core_arithmetic_prop_lem_1546
  rw [key, List.map_map]
  exact Finset.sum_map_toList s _

theorem mvpoly_poly_eq_lem_1076 (ℓ : Nat.Primes) (n : A.X ℓ) : (A.pl ℓ).b 0 n = 0 := by
  have h := (A.pl ℓ).convex_measure_eq_lem_1024 0 0 (0 : A.M.F) n
  rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_2, FilteredRingGrading.convex_measure_eq_lem_2798, NNReal.coe_zero, zero_mul] at h
  exact h

theorem galois_abs_exists_lem (ν : MatrixLinearNs110.ConvexMeasureNs A) : d.logSumDef_14 ν 0 = 0 := by
  rw [artin_galois_eq_lem_7050, d.witt_subspace_eq_lem_1384]
  simp [zmodDef_96, mvpoly_poly_eq_lem_1076]

end Arith

theorem ConvexMeasureNs1194.mono' {L : Type} [CoreArithmeticExtendNs4 L] {y : FilteredRingGrading L} {δ R R' : ℝ} (h : ConvexMeasureNs1194 y δ R) (hR : R ≤ R') :
    ConvexMeasureNs1194 y δ R' := by
  have h' : ConvexMeasureExactNs y R' := ConvexMeasureExactNs.mono ⟨h.2.1, h.2.2⟩ hR
  exact ⟨h.1, h'.1, h'.2⟩

variable (w : CombinatoricsGraphNs232)

theorem abs_le_lem_552 {x : w.A.M.F} {R B e δ : ℝ} (hx : w.ConvexMeasureNs14 x R B e) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ q : w.A.M.F, w.A.ConvexMeasureReductionNs2 q ∧ ConvexMeasureNs1194 q δ (R + 2) ∧ w.d.D q ≤ B ∧ dist q x ≤ e + 2 * δ ∧ |q.integrable_integral_eq_of_tendsto_lem| ≤ 2 * δ := by
  obtain ⟨y, hy, hyx⟩ := hx
  obtain ⟨q, hq, hm, hD, hd, h_eq_hyp_8354⟩ := hy.convex_measure_prop_lem w.witt_subspace_eq_of_mvpoly_poly_lem_350 hδ (by linarith : R + 2 * δ ≤ R + 2)
  exact ⟨q, hq, ⟨hm.1, hm.2.1, hm.2.2⟩, hD, by linarith [dist_triangle q y x], h_eq_hyp_8354⟩

theorem log_le_lem_264 {R δ S : ℝ} {N : ℕ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 1 ≤ R) (hS : S = N * (R + 2)) :
    ∀ l : List w.A.M.F, l.length ≤ N → (∀ q ∈ l, w.A.ConvexMeasureReductionNs2 q ∧ ConvexMeasureNs1194 q δ (R + 2)) →
      w.A.ConvexMeasureReductionNs2 (l.foldr (· ⊞₂ ·) 0) ∧ (l ≠ [] → ConvexMeasureNs1194 (l.foldr (· ⊞₂ ·) 0) δ (l.length * (R + 2))) ∧
      ∀ ν : MatrixLinearNs110.ConvexMeasureNs w.A, w.d.logSumDef_14 ν (l.foldr (· ⊞₂ ·) 0) ≤
        (l.map (w.d.logSumDef_14 ν)).sum + l.length * (2000 * S * Real.log (2 * S / δ)) := by
  intro l
  induction l with
  | nil =>
    intro _ _
    refine ⟨MatrixLinearNs110.ConvexMeasureReductionNs2.mvpoly_poly_eq_lem_20, fun h => absurd rfl h, fun ν => ?_⟩
    simp [galois_abs_exists_lem]
  | cons x l ih =>
    intro hlen hq
    have hx := hq x (List.mem_cons_self ..)
    have hlen' : l.length + 1 ≤ N := by simpa using hlen
    have hl := ih (by omega) fun q hq' => hq q (List.mem_cons_of_mem _ hq')
    have hN : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have val_fld_3972 : R + 2 ≤ S := by rw [hS]; nlinarith
    have hK : 0 ≤ 2000 * S * Real.log (2 * S / δ) := by
      refine mul_nonneg (by linarith) (Real.log_nonneg ?_)
      rw [le_div_iff₀ hδ]
      linarith
    by_cases hnil : l = []
    · subst hnil
      refine ⟨by simpa using hx.1, fun _ => by simpa using hx.2, fun ν => ?_⟩
      simp only [List.foldr_cons, List.foldr_nil, convex_measure_eq_lem_2852, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, List.length_cons, List.length_nil]
      push_cast
      linarith
    · have hm := hl.2.1 hnil
      have h_le_hyp_13474 : (l.length : ℝ) * (R + 2) ≤ S := by
        rw [hS]
        have : (l.length : ℝ) ≤ N := by exact_mod_cast (by omega : l.length ≤ N)
        nlinarith
      refine ⟨hx.1.box hl.1, fun _ => ?_, fun ν => ?_⟩
      · have h := ConvexMeasureNs1194.box hδ hx.2 hm
        simp only [List.foldr_cons, List.length_cons]
        push_cast
        convert h using 2
        ring
      · have h := w.d.log_le_lem_1104 ν w.witt_subspace_eq_of_mvpoly_poly_lem_350.box hδ (by linarith) hx.1 hl.1 (ConvexMeasureNs1194.mono' hx.2 val_fld_3972) (ConvexMeasureNs1194.mono' hm h_le_hyp_13474)
        have h2 := hl.2.2 ν
        simp only [List.foldr_cons, List.map_cons, List.sum_cons, List.length_cons]
        push_cast
        linarith

end AnalyticZeroFree
