module

public import Proofs.Measure.MeasureIntegrableIntegral25
import Proofs.Measure.MeasureIntegralMatrixEq

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_279
variable {A : aux_sym_279} {k : ℕ}
theorem aux_lem_26930 (E : aux_sym_10033.AuxStruct29 A.M k) (h : ∀ v, A.AuxNs1526 (E.z v)) (e : ℕ) : A.AuxNs457 (E.aux_decl_973 e) :=
  (E.aux_lem_23312 (fun v => (h v).2) e e).2
theorem aux_lem_23634 (E : aux_sym_10033.AuxStruct29 A.M k) (h : ∀ v, A.AuxNs1526 (E.z v)) {p : ℚ × ℚ} (hp : p ≠ 0) :
    A.AuxNs1526 ((E.h A.mass).aux_sym_347 p) := by
  refine ⟨(E.aux_lem_23067.image (·.aux_sym_347 p)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => ?_⟩
  rw [E.aux_eq_lem_9634, E.aux_eq_lem_8791 _ hp]
  exact of_matrix_lem_316 _ (E.aux_lem_23312 (fun v => (h v).2) _ _).1
theorem aux_lem_29929 (E : aux_sym_10033.AuxStruct29 A.M k) (h : ∀ v, A.AuxNs1526 (E.z v)) (p : ℚ × ℚ) : A.AuxNs1526 (E.aux_sym_347 p) := by
  by_cases hp : E.aux_sym_10349 p
  · exact E.aux_eq_lem_13012 hp ▸ aux_lem_23634 E h hp.1
  · rw [aux_sym_10033.AuxStruct29.aux_sym_347, dite_eq_right hp]
    exact AuxNs1526.aux_sym_256
theorem AuxNs3693.aux_exists_lem_289 (E : AuxNs3693 A k) (P : Nat.Primes)
    (h : Pairwise fun v w => ¬ ((P : ℕ) : ℤ) ∣ E.aux_sym_9587 v 0 0 * E.aux_sym_9587 w 0 1 - E.aux_sym_9587 v 0 1 * E.aux_sym_9587 w 0 0) :
    ∃ E', E.AuxNs3959 P E' := by
  refine ⟨⟨fun v => aux_sym_9362 _ (E.aux_sym_9587 v), fun v => ?_, fun v w hvw e => h hvw ?_, fun v => A.auxDef_6224 P (E.z v), E.R,
    fun v => aux_lem_9393 P (E.int v)⟩, fun _ => rfl, fun _ => rfl, rfl⟩
  · rw [← Int.cast_det, E.one, Int.cast_one]
    exact one_ne_zero
  · rw [← CharP.intCast_eq_zero_iff (aux_sym_7243 P)]
    push_cast
    exact sub_eq_zero.2 e
theorem aux_le_lem_9334 (E : AuxNs3693 A k) (P : Nat.Primes) (E' : aux_sym_10033.AuxStruct29 (A.res P).M k) (h : E.AuxNs3959 P E') (e : ℕ) :
    A.red P (E.aux_decl_973 e) ≤ E'.aux_decl_973 e := AuxNs6798.aux_le_lem_9334 E h e
end aux_sym_279

namespace AuxNs273
open aux_sym_279
variable {A : aux_sym_279} (d : AuxNs273 A) (C : ℝ)

def AuxNs2041 : Prop := ∀ {k} (E : AuxNs3693 A k) (ν : AuxNs3 A) (e : ℕ), 2 * E.aux_sym_5734 ≤ e →
  ∑ v, -d.aux_sym_7532 ν (E.z v) - C * e ^ 2 * Real.log (2 * E.H * e) ≤ d.logSumDef_23 ν (E.aux_decl_973 e)
def logFinsetSumDef_20 : Prop := ∀ {k} (E : AuxNs3693 A k) (e : ℕ), e ≤ 2 * E.aux_sym_5734 + 1 → 1 ≤ E.aux_sym_5734 →
  ∑ v, -d.D (E.z v) - C * E.aux_sym_5734 ^ 2 * Real.log (2 * E.H * E.aux_sym_5734) ≤ d.deg (E.aux_decl_973 e) ∧
  ∃ δ : Nat.Primes → ℝ, (∀ P, 0 ≤ δ P) ∧
    (∀ s : Finset Nat.Primes, ∑ P ∈ s, δ P * Real.log P ≤
      ∑ v, d.D (E.z v) + C * E.aux_sym_5734 ^ 2 * Real.log (2 * E.H * E.aux_sym_5734)) ∧
    ∀ P (E' : aux_sym_10033.AuxStruct29 (A.res P).M k), E.AuxNs3959 P E' → aux_sym_3844.aux_sym_6360 (E'.aux_decl_973 e) - aux_sym_3844.aux_sym_6360 (E.aux_decl_973 e) ≤ δ P

private theorem log_le_lem_641 {C C' : ℝ} (h : C ≤ C') (H m : ℕ) :
    C * m ^ 2 * Real.log (2 * H * m) ≤ C' * m ^ 2 * Real.log (2 * H * m) := by
  have log : 0 ≤ Real.log (2 * H * m) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * m)
  gcongr

theorem eventually_filter_lem_4 : ∀ᶠ C in atTop, d.AuxNs2041 C := by
  filter_upwards [eventually_ge_atTop 90] with C hC k E ν e he
  linarith [AuxNs6798.log_sum_le_lem_60 E d ν he, log_le_lem_641 hC E.H e]

private theorem sum_le_lem_130 {C : ℝ} (hC : 90 ≤ C) {k : ℕ} (E : AuxNs3693 A k) (hR : 1 ≤ E.aux_sym_5734) {e : ℕ}
    (he : e ≤ 2 * E.aux_sym_5734 + 1) (s : Finset Nat.Primes) :
    ∑ P ∈ s, A.aux_sym_9836 P (AuxNs6798.aux_decl_425 E e) (AuxNs6798.aux_decl_34 E e) * Real.log P ≤
      ∑ v, d.D (E.z v) + C * E.aux_sym_5734 ^ 2 * Real.log (2 * E.H * E.aux_sym_5734) := by
  have law := AuxNs6798.log_sum_le_of_finset_lem_21 E d hR he s
  rw [Finset.sum_neg_distrib] at law
  linarith [d.nonpos _ (aux_lem_26930 E.toAuxStruct29 E.fin e), log_le_lem_641 hC E.H E.aux_sym_5734]

theorem eventually_filter_lem_24 : ∀ᶠ C in atTop, d.logFinsetSumDef_20 C := by
  filter_upwards [eventually_ge_atTop 90] with C hC k E e he hR
  refine ⟨?_, fun P => A.aux_sym_9836 P (AuxNs6798.aux_decl_425 E e) (AuxNs6798.aux_decl_34 E e), fun _ => ENNReal.toReal_nonneg,
    d.sum_le_lem_130 hC E hR he, fun P E' h => AuxNs6798.aux_le_lem_8828 E d h e⟩
  have law := AuxNs6798.log_sum_le_of_finset_lem_21 E d hR he ∅
  rw [Finset.sum_empty, add_zero] at law
  linarith [log_le_lem_641 hC E.H E.aux_sym_5734]

theorem eventually_filter_lem_20 : ∀ᶠ C in atTop, d.distLogFinsetDef_6 C := by
  filter_upwards [eventually_ge_atTop 90] with C hC k E
  refine ⟨AuxNs6798.aux_sym_3986 E, AuxNs6798.aux_sym_9086 E, fun s => ?_, fun P E' h =>
    ⟨fun p p' hp hp' => AuxNs6798.aux_eq_lem_14687 E h hp hp', fun p hp => AuxNs6798.dist_lem_5 E h hp⟩⟩
  have aux_sym_805 := Finset.sum_le_sum fun P (_ : P ∈ s) =>
    mul_le_mul_of_nonneg_right (AuxNs6798.aux_lem_3925 E d P) (Real.log_natCast_nonneg P)
  simp only [Finset.sum_mul] at aux_sym_805
  rw [Finset.sum_comm] at aux_sym_805
  refine aux_sym_805.trans ((Finset.sum_le_card_nsmul _ _ _ fun j hj => d.sum_le_lem_130 hC E ?_ ?_ s).trans_eq ?_)
  · have := Finset.mem_range.1 hj
    omega
  · have := Finset.mem_range.1 hj
    omega
  · rw [Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_two]

end AuxNs273
end aux_sym_4249
