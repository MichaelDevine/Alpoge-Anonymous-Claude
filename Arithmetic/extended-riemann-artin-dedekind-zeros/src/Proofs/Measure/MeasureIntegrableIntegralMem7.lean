module
public import Proofs.Measure.MeasureGaloisNumberField141
public import Proofs.Measure.MeasureFilterDist26
public import Proofs.Measure.MeasurableMeasureIntegrableEq43

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace aux_sym_10207.AuxNs214.aux_sym_7961

namespace MeasureIntegrableNs30

theorem finset_sum_mem_lem_8 (f : ℕ → ℝ) (ν : ℕ) :
    ∑ i ∈ Finset.range ν, ∑ a ∈ Finset.Ioc (2 ^ i : ℕ) (2 ^ (i + 1)), f a =
      ∑ a ∈ Finset.Ioc 1 (2 ^ ν), f a := by
  induction ν with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    exact Finset.sum_Ioc_consecutive f Nat.one_le_two_pow
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n))

theorem finset_sum_le_lem_129 (t : ℝ) (N : ℕ) :
    ∑ a ∈ Finset.Ioc 1 N, (if (a : ℝ) - 1 < t then (a : ℝ) - 1 else 0) ≤ t ^ 2 := by
  rcases lt_or_ge t 0 with ht | ht
  · rw [Finset.sum_eq_zero]
    · positivity
    · intro a ha
      have h1 : (1 : ℝ) < a := by exact_mod_cast (Finset.mem_Ioc.1 ha).1
      rw [if_neg (by linarith)]
  · rw [← Finset.sum_filter]
    set S := (Finset.Ioc 1 N).filter (fun a : ℕ => (a : ℝ) - 1 < t) with hS
    have hsub : S ⊆ Finset.Ioc 1 (⌊t⌋₊ + 1) := by
      intro a ha
      rw [hS, Finset.mem_filter, Finset.mem_Ioc] at ha
      rw [Finset.mem_Ioc]
      have aux_sym_4153 : 1 < a := ha.1.1
      refine ⟨aux_sym_4153, ?_⟩
      have h2 : ((a - 1 : ℕ) : ℝ) < t := by
        rw [Nat.cast_sub aux_sym_4153.le]
        simpa using ha.2
      have h3 : a - 1 ≤ ⌊t⌋₊ := Nat.le_floor h2.le
      omega
    have hcard : (S.card : ℝ) ≤ t := by
      have h4 : S.card ≤ ⌊t⌋₊ := by
        have h5 := Finset.card_le_card hsub
        simpa using h5
      calc (S.card : ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast h4
        _ ≤ t := Nat.floor_le ht
    calc ∑ a ∈ S, ((a : ℝ) - 1) ≤ ∑ _a ∈ S, t := by
          apply Finset.sum_le_sum
          intro a ha
          rw [hS, Finset.mem_filter] at ha
          exact ha.2.le
      _ = S.card * t := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ t * t := mul_le_mul_of_nonneg_right hcard ht
      _ = t ^ 2 := by ring

theorem aux_sym_5917 (x : ℝ) (i a : ℕ) (ha : 2 ^ i < a) :
    (2 : ℝ) ^ i * ((Set.Ici (a : ℝ)).indicator 1 x + (Set.Iio (1 - (a : ℝ))).indicator 1 x) ≤
      if (a : ℝ) - 1 < |x| then (a : ℝ) - 1 else 0 := by
  have h_step_48525 : 2 ^ i + 1 ≤ a := ha
  have h1 : (2 : ℝ) ^ i + 1 ≤ a := by exact_mod_cast h_step_48525
  have h0 : (0 : ℝ) < 2 ^ i := by positivity
  have hax := le_abs_self x
  have hnx := neg_le_abs x
  simp only [Set.indicator_apply, Set.mem_Ici, Set.mem_Iio, Pi.one_apply]
  split_ifs <;> (try simp only [add_zero, zero_add, mul_one, mul_zero]) <;> linarith

theorem aux_sym_3047 (ν : ℕ) (x : ℝ) :
    ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * ∑ a ∈ Finset.Ioc (2 ^ i : ℕ) (2 ^ (i + 1)),
        ((Set.Ici (a : ℝ)).indicator 1 x + (Set.Iio (1 - (a : ℝ))).indicator 1 x) ≤ 4 * x ^ 2 := by
  calc _ ≤ ∑ i ∈ Finset.range ν, ∑ a ∈ Finset.Ioc (2 ^ i : ℕ) (2 ^ (i + 1)),
          (if (a : ℝ) - 1 < |x| then (a : ℝ) - 1 else 0) := by
        apply Finset.sum_le_sum
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro a ha
        exact aux_sym_5917 x i a (Finset.mem_Ioc.1 ha).1
    _ = ∑ a ∈ Finset.Ioc (1 : ℕ) (2 ^ ν), (if (a : ℝ) - 1 < |x| then (a : ℝ) - 1 else 0) :=
        finset_sum_mem_lem_8 (fun a : ℕ => if (a : ℝ) - 1 < |x| then (a : ℝ) - 1 else 0) ν
    _ ≤ |x| ^ 2 := finset_sum_le_lem_129 _ _
    _ ≤ 4 * x ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg x]

end MeasureIntegrableNs30

open aux_sym_4249 aux_sym_9833 aux_sym_9833.Field aux_sym_10020
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

theorem finset_sum_le_lem_140 (y : h.W.M.F) (hy : h.AuxNs1526 y) (ν : ℕ) :
    ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * ∑ a ∈ Finset.Ioc (2 ^ i : ℕ) (2 ^ (i + 1)),
        (aux_sym_3844.aux_sym_6360 (y.step (a : ℝ)) + 1 - aux_sym_3844.aux_sym_6360 (y.step (1 - (a : ℝ)))) ≤ 4 * aux_sym_2804 y ^ 2 := by
  have e1 : ∀ b : ℝ, ∫ x, (Set.Ici b).indicator (1 : ℝ → ℝ) x ∂y.aux_decl_3 = aux_sym_3844.aux_sym_6360 (y.step b) := by
    intro b
    have aux_sym_755 : ∫ x, (Set.Ici b).indicator (1 : ℝ → ℝ) x ∂y.aux_decl_3 = y.aux_decl_3.real (Set.Ici b) :=
      (integral_indicator_one measurableSet_Ici).trans rfl
    rw [aux_sym_755, aux_sym_4249.aux_sym_6440.aux_eq_lem_3850, aux_sym_4249.aux_sym_3844.aux_eq_lem_4150]
  have e2 : ∀ b : ℝ, ∫ x, (Set.Iio b).indicator (1 : ℝ → ℝ) x ∂y.aux_decl_3 = 1 - aux_sym_3844.aux_sym_6360 (y.step b) := by
    intro b
    have aux_sym_755 : ∫ x, (Set.Iio b).indicator (1 : ℝ → ℝ) x ∂y.aux_decl_3 = y.aux_decl_3.real (Set.Iio b) :=
      (integral_indicator_one measurableSet_Iio).trans rfl
    have aux_sym_6595 := aux_sym_4249.aux_sym_6440.aux_eq_lem_10225 y b
    have aux_sym_8197 : aux_sym_4249.aux_sym_127 (h.W.M.Sub Unit) = 1 := aux_sym_4249.aux_sym_3844.aux_sym_10508.trans h.W.mass
    have h_step_33036 := aux_sym_4249.aux_sym_3844.aux_eq_lem_4150 (y.step b)
    rw [aux_sym_755, aux_sym_6595, aux_sym_8197, h_step_33036]
  have hI1 : ∀ a : ℕ, Integrable (fun x => (Set.Ici (a : ℝ)).indicator (1 : ℝ → ℝ) x) y.aux_decl_3 :=
    fun a => (integrable_const (1 : ℝ)).indicator measurableSet_Ici
  have hI2 : ∀ a : ℕ, Integrable (fun x => (Set.Iio (1 - (a : ℝ))).indicator (1 : ℝ → ℝ) x) y.aux_decl_3 :=
    fun a => (integrable_const (1 : ℝ)).indicator measurableSet_Iio
  have hint : ∀ a : ℕ, Integrable (fun x => (Set.Ici (a : ℝ)).indicator (1 : ℝ → ℝ) x +
      (Set.Iio (1 - (a : ℝ))).indicator 1 x) y.aux_decl_3 := fun a => (hI1 a).add (hI2 a)
  have hg : Integrable (fun x => ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i *
      ∑ a ∈ Finset.Ioc (2 ^ i : ℕ) (2 ^ (i + 1)),
        ((Set.Ici (a : ℝ)).indicator 1 x + (Set.Iio (1 - (a : ℝ))).indicator 1 x)) y.aux_decl_3 :=
    integrable_finset_sum _ fun i _ => (integrable_finset_sum _ fun a _ => hint a).const_mul _
  have hsum : (∫ x, (∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * ∑ a ∈ Finset.Ioc (2 ^ i : ℕ) (2 ^ (i + 1)),
        ((Set.Ici (a : ℝ)).indicator 1 x + (Set.Iio (1 - (a : ℝ))).indicator 1 x)) ∂y.aux_decl_3) =
      ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * ∑ a ∈ Finset.Ioc (2 ^ i : ℕ) (2 ^ (i + 1)),
        (aux_sym_3844.aux_sym_6360 (y.step (a : ℝ)) + 1 - aux_sym_3844.aux_sym_6360 (y.step (1 - (a : ℝ)))) := by
    rw [integral_finset_sum _ fun i _ => (integrable_finset_sum _ fun a _ => hint a).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_finset_sum _ fun a _ => hint a]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_add (hI1 a) (hI2 a), e1, e2]
    ring
  have hsq : Integrable (fun x : ℝ => 4 * x ^ 2) y.aux_decl_3 :=
    (aux_sym_4249.aux_sym_6440.aux_lem_10232 y).integrable_sq.const_mul 4
  rw [← hsum, aux_sym_4249.aux_sym_6440.integral_eq_lem_94 y, ← integral_const_mul]
  exact integral_mono hg hsq fun x => MeasureIntegrableNs30.aux_sym_3047 ν x

end aux_sym_10207.AuxNs214.aux_sym_7961
