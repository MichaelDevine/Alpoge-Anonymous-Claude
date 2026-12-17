module

public import Proofs.Measure.MeasureIntegrableIntegral25
public import Proofs.Prime.PrimeLogFinsupp
import Proofs.Measure.MeasureFilterDistEqZero2

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249
open aux_sym_10020 AuxNs355

namespace aux_sym_9762
variable {𝔏 : Type} [aux_sym_7861 𝔏] (v : aux_sym_9762 𝔏)

theorem aux_sym_4556 (n : v.T.toAuxStruct262.X) : v.b 0 n = 0 := by
  simpa using v.aux_sym_1544 0 0 0 n

theorem dist_le_lem_381 (y y' : aux_sym_6440 𝔏) : dist (v.aux_sym_344 y) (v.aux_sym_344 y') ≤ dist y y' :=
  (v.dist_nnreal_eq_zero_lem y y').1.trans (aux_sym_6440.dist_le_lem_184 v.aux_sym_1852 y y')

theorem dist_le_lem_138 (y y' z z' : aux_sym_6440 𝔏) :
    v.b y (v.aux_sym_344 z) - v.b y' (v.aux_sym_344 z') ≤ dist y y' * aux_sym_2804 z + aux_sym_2804 y' * dist z z' := by
  have aux_sym_10069 : ∀ w, v.aux_sym_10069 (v.aux_sym_344 w) = 0 := fun w => (v.dist_nnreal_eq_zero_lem w w).2.1
  have h₁ := (v.dist_nnreal_eq_zero_lem y y').2.2.2.2 (v.aux_sym_344 z) AuxNs423.o (aux_sym_10069 z) v.aux_eq_zero_lem_1065
  have h₂ := (v.dist_nnreal_eq_zero_lem y' 0).2.2.2.2 (v.aux_sym_344 z) (v.aux_sym_344 z') (aux_sym_10069 z) (aux_sym_10069 z')
  rw [v.aux_eq_zero_lem_492, v.aux_eq_zero_lem_492, v.dist_eq_lem_21] at h₁
  rw [v.aux_sym_4556, v.aux_sym_4556] at h₂
  have e₁ : dist y.aux_sym_2728 y'.aux_sym_2728 * aux_sym_2804 z.aux_sym_2728 ≤ dist y y' * aux_sym_2804 z :=
    mul_le_mul (aux_sym_6440.dist_le_lem_184 v.aux_sym_1852 y y') (aux_sym_6440.aux_le_lem_2853 v.aux_sym_1852 z) (aux_sym_6881 _) dist_nonneg
  have e₂ : dist y'.aux_sym_2728 (0 : aux_sym_6440 𝔏).aux_sym_2728 * dist (v.aux_sym_344 z) (v.aux_sym_344 z') ≤ aux_sym_2804 y' * dist z z' :=
    mul_le_mul (aux_sym_6440.dist_le_lem_184 v.aux_sym_1852 y' 0) (v.dist_le_lem_381 z z') dist_nonneg (aux_sym_6881 _)
  linarith [le_of_abs_le h₁, le_of_abs_le h₂]
end aux_sym_9762

namespace aux_sym_279
variable {A : aux_sym_279}

theorem aux_eq_zero_lem_1675 {ℓ : Nat.Primes} {u : ℤ} (h : padicValInt ℓ u = 0) (y z : A.M.F) :
    A.logNnrealDef ℓ u y z = 0 := by
  rw [logNnrealDef, h, Nat.cast_zero, ((A.pl ℓ).dist_nnreal_eq_zero_lem z z).2.2.2.1, aux_sym_9762.aux_eq_zero_lem_492, mul_zero]

theorem aux_lem_7252 (u : ℤ) (y z : A.M.F) : HasSum (fun ℓ => A.logNnrealDef ℓ u y z) (A.aux_sym_5421 u y z) := by
  rcases eq_or_ne u 0 with rfl | hu
  · have zero : ∀ ℓ, A.logNnrealDef ℓ 0 y z = 0 := fun ℓ => aux_eq_zero_lem_1675 (padicValInt.zero) y z
    simpa only [aux_sym_5421, zero, finsum_zero] using hasSum_zero
  have fin : {ℓ : Nat.Primes | ((ℓ : ℕ) : ℤ) ∣ u}.Finite :=
    ((Set.finite_Iic u.natAbs).preimage Subtype.val_injective.injOn).subset fun ℓ hℓ =>
      Nat.le_of_dvd (Int.natAbs_pos.2 hu) (Int.natCast_dvd.1 hℓ)
  rw [sum_eq_of_finset_lem_24 hu y z fin.toFinset fun ℓ h => fin.mem_toFinset.2 h]
  exact hasSum_sum_of_ne_finset_zero fun ℓ hℓ =>
    aux_eq_zero_lem_1675 (padicValInt.eq_zero_of_not_dvd fun h => hℓ (fin.mem_toFinset.2 h)) y z

theorem dist_log_le_lem_9 (u : ℤ) (y y' z z' : A.M.F) :
    A.aux_sym_5421 u y z - A.aux_sym_5421 u y' z' ≤ Real.log |(u : ℝ)| * (dist y y' * aux_sym_2804 z + aux_sym_2804 y' * dist z z') := by
  refine hasSum_le (fun ℓ => ?_) ((aux_lem_7252 u y z).sub (aux_lem_7252 u y' z'))
    ((log_lem u).mul_right _)
  have h := (A.pl ℓ).dist_le_lem_138 y y' ((padicValInt ℓ u : ℝ≥0) • z) ((padicValInt ℓ u : ℝ≥0) • z')
  rw [aux_eq_lem_14871, aux_sym_10020.dist_eq_of_nnreal_lem, NNReal.coe_natCast] at h
  rw [logNnrealDef, logNnrealDef, ← mul_sub, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.trans_eq (by ring)) (Real.log_natCast_nonneg _)

theorem aux_eq_zero_lem_172 (u : ℤ) (z : A.M.F) : A.aux_sym_5421 u 0 z = 0 := by
  simp only [aux_sym_5421, logNnrealDef, aux_sym_9762.aux_sym_4556, mul_zero, finsum_zero]

theorem log_le_lem_367 (u : ℤ) (y z : A.M.F) : |A.aux_sym_5421 u y z| ≤ Real.log |(u : ℝ)| * (aux_sym_2804 y * aux_sym_2804 z) := by
  have h₁ := dist_log_le_lem_9 u y 0 z z
  have h₂ := dist_log_le_lem_9 u 0 y z z
  rw [aux_eq_zero_lem_172, dist_self, mul_zero, add_zero] at h₁ h₂
  rw [dist_comm] at h₂
  exact abs_le.2 ⟨by rw [aux_sym_2804]; linarith, by rw [aux_sym_2804]; linarith⟩

theorem dist_log_le_lem_13 {v' u : ℤ} (aux_sym_6589 : v' ≠ 0) (hu : u ≠ 0) (r : ℕ) (y z w : A.M.F) :
    |A.aux_sym_5421 (v' * u ^ r) y z - A.aux_sym_5421 u y w| ≤
      Real.log |(v' : ℝ)| * (aux_sym_2804 y * aux_sym_2804 z) + Real.log |(u : ℝ)| * (aux_sym_2804 y * dist w ((r : ℝ≥0) • z)) := by
  have one : ∀ ℓ : Nat.Primes, |A.logNnrealDef ℓ (v' * u ^ r) y z - A.logNnrealDef ℓ u y w| ≤
      Real.log ℓ * padicValInt ℓ v' * (aux_sym_2804 y * aux_sym_2804 z) +
        Real.log ℓ * padicValInt ℓ u * (aux_sym_2804 y * dist w ((r : ℝ≥0) • z)) := fun ℓ => by
    have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
    have val : padicValInt ℓ (v' * u ^ r) = padicValInt ℓ v' + padicValInt ℓ u * r := by
      rw [padicValInt.mul aux_sym_6589 (pow_ne_zero r hu), padicValInt, padicValInt, padicValInt, Int.natAbs_pow,
        padicValNat.pow, mul_comm]
    rw [logNnrealDef, logNnrealDef, val]
    generalize padicValInt ℓ v' = α
    generalize padicValInt ℓ u = β
    have aux_sym_3679 : dist (((α + β * r : ℕ) : ℝ≥0) • z) ((β : ℝ≥0) • w) ≤ α * aux_sym_2804 z + β * dist w ((r : ℝ≥0) • z) := by
      refine (dist_triangle _ ((β : ℝ≥0) • (r : ℝ≥0) • z) _).trans (le_of_eq ?_)
      rw [aux_sym_10020.dist_eq_of_nnreal_lem, ← mul_smul, dist_nnreal_fld, dist_comm _ w, aux_sym_2804]
      push_cast
      rw [add_sub_cancel_right, Nat.abs_cast]
    have h₁ := (A.pl ℓ).dist_le_lem_138 y y (((α + β * r : ℕ) : ℝ≥0) • z) ((β : ℝ≥0) • w)
    have h₂ := (A.pl ℓ).dist_le_lem_138 y y ((β : ℝ≥0) • w) (((α + β * r : ℕ) : ℝ≥0) • z)
    rw [dist_self, zero_mul, zero_add] at h₁ h₂
    rw [dist_comm] at h₂
    have h₃ := mul_le_mul_of_nonneg_left aux_sym_3679 (aux_sym_6881 y)
    rw [← mul_sub, abs_mul, abs_of_nonneg (Real.log_natCast_nonneg _), mul_assoc, mul_assoc, ← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (Real.log_natCast_nonneg _)
  have diff := (aux_lem_7252 (v' * u ^ r) y z).sub (aux_lem_7252 u y w)
  have bound := ((log_lem v').mul_right (aux_sym_2804 y * aux_sym_2804 z)).add
    ((log_lem u).mul_right (aux_sym_2804 y * dist w ((r : ℝ≥0) • z)))
  exact abs_le.2 ⟨hasSum_le (fun ℓ => neg_le_of_abs_le (one ℓ)) bound.neg diff,
    hasSum_le (fun ℓ => le_of_abs_le (one ℓ)) diff bound⟩
end aux_sym_279

end aux_sym_4249
