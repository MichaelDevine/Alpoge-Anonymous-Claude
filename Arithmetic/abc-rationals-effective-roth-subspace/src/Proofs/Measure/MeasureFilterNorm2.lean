import Proofs.Measure.MeasureIntegrableIntegral25
import Proofs.Measure.MeasureIntegralMatrixEq4
import Proofs.Measure.MeasurableMeasureIntegrableLe6
import Proofs.Prime.PrimeLogFinsupp
import Proofs.Measure.MeasureEventuallyFilter10
import Proofs.Measure.MeasureIntegralMatrixEq
import Proofs.Measure.MeasureMatrixTendstoDefs2

section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4781.AuxNs2032.AuxNs4465
open aux_sym_4249
open aux_sym_10020 AuxNs355
namespace AuxNs273
open aux_sym_4249.AuxNs273
open aux_sym_279
variable {A : aux_sym_279} (d : AuxNs273 A) {y z : A.M.F} {δ R : ℝ}
theorem _root_.aux_sym_4781.AuxNs2032.AuxNs4465.aux_lem_23804 {C : ℝ} (hC : (3 + 4 *
    √integralDef) * Real.pi ≤ C) :
    d.nnrealDef_99 C := by
  intro x δ θ hδ a hx
  have fin : A.AuxNs1526 (((A.F x).aux_decl_82 δ θ hδ).aux_decl_133 a) := by
    refine ⟨aux_sym_6440.of_nnreal_lem_439 _ θ hδ a, fun b => ?_⟩
    rw [aux_sym_6440.aux_sym_7525]
    split_ifs
    exacts [aux_sym_5968, aux_lem_27599 ⟨x, _, hx, rfl⟩, aux_sym_9692]
  have hs : 0 < x.norm + δ := add_pos_of_nonneg_of_pos x.norm_le_lem_4 hδ
  have bound : ∀ b, -d.deg ((((A.F x).aux_decl_82 δ θ hδ).aux_decl_133 a).step b) ≤
      (3 + 4 * √integralDef) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := fun b => by
    rw [aux_sym_6440.aux_sym_7525]
    split_ifs
    · rw [d.aux_eq_zero_lem_858, neg_zero]; positivity
    · refine (neg_le.1 (d.step _ ⟨x, _, hx, rfl⟩)).trans ?_
      rw [A.toAuxStruct53.aux_eq_lem_13720 hx]
      refine aux_le_lem_7547 x.norm_le_lem_4 hδ (abs_le.2 ⟨?_, ?_⟩)
      · have := Int.le_ceil ((b - θ) / δ)
        rw [div_le_iff₀ hδ] at this
        linarith
      · have := Int.ceil_lt_add_one ((b - θ) / δ)
        rw [← sub_lt_iff_lt_add, lt_div_iff₀ hδ] at this
        linarith
    · rw [d.aux_lem_32774, neg_zero]; positivity
  refine ⟨fin, ?_⟩
  have le := integral_mono (d.integrable_lem_83 fin).neg
      ((integrable_lem_6 hs).const_mul _) bound
  rw [integral_const_mul, integral_eq_lem_12 hs] at le
  rw [D, ← integral_neg, (A.toAuxStruct53.aux_eq_zero_lem_665 hx).2]
  exact le.trans (by nlinarith)
theorem _root_.aux_sym_4781.AuxNs2032.AuxNs4465.aux_lem_18495 {C : ℝ} (hC : 96 ≤
    C) : d.logDef_47 C := by
  intro y z δ R hδ hR aux_sym_10730 aux_sym_403 hy hz
  have h := d.integral_log_le_lem_6 hδ hR aux_sym_10730 aux_sym_403 hy hz d.deg d.aux_lem_32774 d.aux_eq_zero_lem_858 (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) 4 (by norm_num)
    fun S S' hS hS' => by simpa using d.aux_lem_171 hS hS'
  have pos : 0 ≤ R * Real.log (2 * R / δ) :=
    mul_nonneg (hδ.le.trans hR) (Real.log_nonneg ((one_le_div hδ).2 (by linarith)))
  have := mul_le_mul_of_nonneg_right hC pos
  simp only [logSumDef_11, D]
  linarith

end AuxNs273
namespace AuxNs273
open aux_sym_4249.AuxNs273
open aux_sym_279
variable {A : aux_sym_279} (d : AuxNs273 A)

private theorem log_le_lem_641 {C C' : ℝ} (h : C ≤ C') (H m : ℕ) :
    C * m ^ 2 * Real.log (2 * H * m) ≤ C' * m ^ 2 * Real.log (2 * H * m) := by
  have log : 0 ≤ Real.log (2 * H * m) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * m)
  gcongr

theorem _root_.aux_sym_4781.AuxNs2032.AuxNs4465.aux_lem_20143 {C : ℝ} (hC : 90 ≤
    C) : d.AuxNs2041 C := by
  intro k E ν e he
  linarith [AuxNs6798.log_sum_le_lem_60 E d ν he, log_le_lem_641 hC E.H e]

private theorem sum_le_lem_130 {C : ℝ} (hC : 90 ≤ C) {k : ℕ} (E : AuxNs3693 A k) (hR : 1 ≤ E.aux_sym_5734) {e : ℕ}
    (he : e ≤ 2 * E.aux_sym_5734 + 1) (s : Finset Nat.Primes) :
    ∑ P ∈ s, A.aux_sym_9836 P (AuxNs6798.aux_decl_425 E e) (AuxNs6798.aux_decl_34 E e) * Real.log P ≤
      ∑ v, d.D (E.z v) + C * E.aux_sym_5734 ^ 2 * Real.log (2 * E.H * E.aux_sym_5734) := by
  have law := AuxNs6798.log_sum_le_of_finset_lem_21 E d hR he s
  rw [Finset.sum_neg_distrib] at law
  linarith [d.nonpos _ (aux_lem_26930 E.toAuxStruct29 E.fin e), log_le_lem_641 hC E.H E.aux_sym_5734]

theorem _root_.aux_sym_4781.AuxNs2032.AuxNs4465.aux_lem_23056 {C : ℝ} (hC : 90 ≤
    C) : d.logFinsetSumDef_20 C := by
  intro k E e he hR
  refine ⟨?_, fun P => A.aux_sym_9836 P (AuxNs6798.aux_decl_425 E e) (AuxNs6798.aux_decl_34 E e),
      fun _ => ENNReal.toReal_nonneg,
    (sum_le_lem_130 d) hC E hR he, fun P E' h => AuxNs6798.aux_le_lem_8828 E d h e⟩
  have law := AuxNs6798.log_sum_le_of_finset_lem_21 E d hR he ∅
  rw [Finset.sum_empty, add_zero] at law
  linarith [log_le_lem_641 hC E.H E.aux_sym_5734]

theorem _root_.aux_sym_4781.AuxNs2032.AuxNs4465.aux_lem_28470 {C : ℝ} (hC : 90 ≤ C) :
    d.distLogFinsetDef_6 C := by
  intro k E
  refine ⟨AuxNs6798.aux_sym_3986 E, AuxNs6798.aux_sym_9086 E, fun s => ?_, fun P E' h =>
    ⟨fun p p' hp hp' => AuxNs6798.aux_eq_lem_14687 E h hp hp',
        fun p hp => AuxNs6798.dist_lem_5 E h hp⟩⟩
  have aux_sym_805 := Finset.sum_le_sum fun P (_ : P ∈ s) =>
    mul_le_mul_of_nonneg_right (AuxNs6798.aux_lem_3925 E d P) (Real.log_natCast_nonneg P)
  simp only [Finset.sum_mul] at aux_sym_805
  rw [Finset.sum_comm] at aux_sym_805
  refine aux_sym_805.trans ((Finset.sum_le_card_nsmul _ _ _ fun j hj =>
      (sum_le_lem_130 d) hC E ?_ ?_ s).trans_eq ?_)
  · have := Finset.mem_range.1 hj
    omega
  · have := Finset.mem_range.1 hj
    omega
  · rw [Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_two]

end AuxNs273
end aux_sym_4781.AuxNs2032.AuxNs4465
