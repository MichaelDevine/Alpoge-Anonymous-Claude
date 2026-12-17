import Proofs.NumberField.NumberFieldEnnrealNnreal7
import Proofs.Measure.MeasurableMeasureIntegrableEq11
import Proofs.Measure.MeasureIntegralFilter2

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887 aux_sym_4249.aux_sym_10033

namespace AuxNs5213

variable (A : AuxStruct6) {k : ℕ} (E : A.B.AuxNs3693 k)

theorem aux_eq_zero_lem_1641 (ℓ : Nat.Primes) (n : A.X ℓ) : A.B.aux_sym_7820 ℓ (⊥ : A.M.Sub Unit) n = 0 := by
  rw [AuxNs4244.aux_sym_7820, A.B.fld_2772, (A.aux_sym_68 ℓ).aux_eq_lem_7196, aux_sym_223.aux_eq_zero_lem_1671 n.pt.2]

theorem aux_eq_zero_lem_800 (ℓ : Nat.Primes) {n : A.X ℓ} (hn : (A.aux_sym_68 ℓ).aux_sym_10069 n = 0) :
    A.B.aux_sym_7820 ℓ (⊤ : A.M.Sub Unit) n = 0 := by
  have top := aux_sym_223.card_eq_lem_13 (ι := Unit) n.pt.2
  rw [aux_sym_223.aux_eq_lem_16223] at top
  rw [AuxNs4244.aux_sym_7820, A.B.fld_2772, (A.aux_sym_68 ℓ).aux_eq_lem_9487, top]
  exact mul_eq_zero_of_right _ hn

theorem finset_sum_eq_lem_53 (ℓ : Nat.Primes) {y : A.M.F} {R : ℕ} (hy : AuxNs2652 y R) {n : A.X ℓ} (hn : (A.aux_sym_68 ℓ).aux_sym_10069 n = 0) :
    (A.aux_sym_68 ℓ).b y n = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.B.aux_sym_7820 ℓ (y.step i) n := by
  rw [(A.aux_sym_68 ℓ).integral_eq_lem_105 y ((aux_iff_lem_984.2 hy).aux_lem_204 one_pos) n hn]
  simp only [← A.B.fld_2772]
  exact hy.integral_lem_8 (fun S => A.B.aux_sym_7820 ℓ S n) (aux_eq_zero_lem_1641 A ℓ n) (aux_eq_zero_lem_800 A ℓ hn)

theorem aux_eq_lem_10654 (u : ℤ) (e : ℕ) : aux_sym_9362 A.F (AuxNs4651.ev u e) = aux_sym_8762 ((u : A.F), 1) e := by
  ext r i
  simp [aux_sym_8762]

theorem sum_lem_28 (f : ℕ → ℝ) : ∑ i ∈ Finset.Ioc (-(E.aux_sym_5734 : ℤ)) E.aux_sym_5734, f (E.aux_sym_204 i) =
    ∑ e ∈ Finset.range (2 * E.aux_sym_5734), f (e + 1) := by
  refine Finset.sum_nbij' (fun i => (E.aux_sym_5734 - i).toNat) (fun e => E.aux_sym_5734 - e) ?_ ?_ ?_ ?_ fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range, AuxStruct29.aux_sym_204, Int.ceil_intCast] at *
  all_goals first | (intros; omega) | (congr 1; omega)

theorem sum_lem_208 : ∑ e ∈ Finset.range (2 * E.aux_sym_5734), E.aux_sym_7793 (e + 1) = E.aux_sym_5734 + ∑ v, (E.z v).aux_sym_181 := by
  have aux_sym_9646 := E.sum_eq_lem_808 0
  have zero : aux_sym_3844.aux_sym_6360 (E.aux_decl_973 0) = 0 := by rw [AuxStruct26.Sub.aux_eq_lem_13290 (E.aux_decl_973 0) ⊥, aux_sym_3844.aux_eq_zero_lem_1398]
  rw [zero_add (2 * E.aux_sym_5734)] at aux_sym_9646
  refine (Finset.sum_range_sub (fun e => aux_sym_3844.aux_sym_6360 (E.aux_decl_973 e)) _).trans ?_
  rw [zero, aux_sym_9646, A.aux_sym_127, Finset.sum_add_distrib]
  simp [AuxStruct29.aux_sym_5734, add_comm]

theorem aux_eq_zero_lem_496 (z : A.M.F) (R : ℕ) : (E.aux_sym_7152 0).matrixDef_241 1 z R = 0 := by
  have e : E.aux_sym_7152 0 = AuxNs4727.const ⊥ := AuxNs4727.ext (funext fun e' => (E.aux_eq_lem_9561 e').trans (AuxNs4727.aux_eq_lem_1469 e').symm)
  rw [e, AuxNs4727.matrixDef_241, AuxNs4727.aux_eq_lem_8431 _ (by simp), AuxNs4727.aux_eq_lem_12304, aux_eq_lem_12432, bot_inf_eq, aux_sym_3844.aux_eq_zero_lem_1398, aux_sym_3844.aux_eq_zero_lem_1398,
    mul_zero, sub_zero]

theorem aux_eq_lem_12541 {z : A.M.F} {R : ℕ} (hz : AuxNs2652 z R) {e : ℕ} (he : 2 * E.aux_sym_5734 < e) :
    (E.aux_sym_7152 e).matrixDef_241 1 z R = z.aux_sym_181 := by
  have top : E.aux_sym_7152 e = AuxNs4727.const ⊤ := AuxNs4727.ext (funext fun e' => (E.aux_eq_lem_7189 he e').trans (AuxNs4727.aux_eq_lem_15885 e').symm)
  rw [top, AuxNs4727.matrixDef_241, AuxNs4727.aux_eq_lem_8431 _ (by simp), AuxNs4727.aux_eq_lem_12304, aux_eq_lem_13467, top_inf_eq, aux_sym_640, sum_eq_lem_866,
    Fin.sum_univ_eq_sum_range fun i => aux_sym_3844.aux_sym_6360 (z.step (R - i)), ← hz.aux_sym_5814, aux_sym_3844.aux_sym_127, add_sub_cancel_right]

theorem finset_sum_mem_lem_89 {z : A.M.F} {R : ℕ} (hz : AuxNs2652 z R) : (E.h A.aux_sym_127).matrixDef_241 1 z R =
    ∑ e ∈ Finset.range (2 * E.aux_sym_5734), (E.aux_sym_7152 (e + 1)).matrixDef_241 1 z R - E.aux_sym_5734 * z.aux_sym_181 := by
  have ae : (fun a : ℝ => (E.aux_sym_7152 (E.aux_sym_204 a)).matrixDef_241 1 z R - if a < 0 then z.aux_sym_181 else 0) =ᵐ[volume]
      fun a => (E.aux_sym_7152 (E.aux_sym_204 a)).matrixDef_241 1 z R - if a ≤ 0 then z.aux_sym_181 else 0 := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a (ha : a ≠ 0)
    simp only [le_iff_lt_or_eq, ha, or_false]
  have count : ∑ i ∈ Finset.Ioc (-(E.aux_sym_5734 : ℤ)) E.aux_sym_5734, (if (i : ℝ) ≤ 0 then z.aux_sym_181 else 0) = E.aux_sym_5734 * z.aux_sym_181 := by
    have : (Finset.Ioc (-(E.aux_sym_5734 : ℤ)) E.aux_sym_5734).filter (fun i : ℤ => (i : ℝ) ≤ 0) = Finset.Ioc (-(E.aux_sym_5734 : ℤ)) 0 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Ioc, Int.cast_nonpos]
      omega
    rw [← Finset.sum_filter, this]
    simp
  refine (integral_congr_ae ae).trans ?_
  rw [integral_finset_eq_lem_2 one_pos (r := E.aux_sym_5734) (fun a => ?_) (fun a ha => ?_) fun a ha => ?_]
  · simp only [mul_one, one_mul]
    rw [Finset.sum_sub_distrib, count, sum_lem_28 A E fun e => (E.aux_sym_7152 e).matrixDef_241 1 z R]
  · simp only [div_one, one_mul, AuxStruct29.aux_sym_204, Int.ceil_intCast, Int.cast_nonpos, Int.ceil_nonpos]
  · have : ⌈a⌉ ≤ -(E.aux_sym_5734 : ℤ) := Int.ceil_le.2 (by simpa using ha)
    rw [aux_eq_lem_12541 A E hz (by rw [AuxStruct29.aux_sym_204]; omega), ite_eq_left (ha.trans (by simp)), sub_self]
  · have : (E.aux_sym_5734 : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by simpa using ha)
    rw [show E.aux_sym_204 a = 0 by rw [AuxStruct29.aux_sym_204]; omega, aux_eq_zero_lem_496,
      ite_eq_right (not_le.2 (lt_of_le_of_lt (by positivity) ha)), sub_self]

end AuxNs5213

open AuxNs5213 in
theorem aux_lem_2243 (h : AuxNs6017) : AuxNs5213 := by
  intro A k E ℓ u z R h₀ hu hoff fin hz
  have aux_sym_5829 := E.aux_lem_3719 hoff.1
  rw [E.aux_eq_lem_13012 hoff] at aux_sym_5829
  have steps := Finset.sum_le_sum fun e (_ : e ∈ Finset.range (2 * E.aux_sym_5734)) =>
    h A E ℓ h₀ hu hoff fin hz (e + 1)
  rw [finset_sum_eq_lem_53 A ℓ aux_sym_5829 ((A.aux_sym_68 ℓ).dist_nnreal_eq_zero_lem _ 0).2.1]
  simp only [E.aux_eq_lem_9223 hoff, ← aux_eq_lem_10654]
  rw [sum_lem_28 A E fun e => A.B.aux_sym_7820 ℓ ((E.aux_decl_973 e).map (aux_sym_9362 A.F (AuxNs4651.ev u e))) _, finset_sum_mem_lem_89 A E hz, finsetSumDef_89]
  refine le_trans (le_of_eq ?_) steps
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_lem_208 A E]
  ring

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064
