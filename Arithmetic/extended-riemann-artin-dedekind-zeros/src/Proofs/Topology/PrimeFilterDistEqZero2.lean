module

public import Proofs.Measure.MeasureIntegrableIntegralLe53
public import Proofs.Prime.PrimeLogFinsupp2
import Proofs.Measure.MeasureFilterDistEqZero4

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249
open aux_sym_10020 AuxNs355

namespace aux_sym_9762
variable {𝔏 : Type} [aux_sym_7861 𝔏] (v : aux_sym_9762 𝔏)

theorem aux_sym_4556 (n : v.T.toAuxStruct262.X) : v.b 0 n = 0 := by
  have h := v.aux_sym_1544 0 0 0 n
  rwa [aux_sym_6440.aux_eq_lem_6083, aux_sym_10020.nnreal_eq_zero_lem_2, NNReal.coe_zero, zero_mul] at h

theorem dist_le_lem_381 (y y' : aux_sym_6440 𝔏) : dist (v.aux_sym_344 y) (v.aux_sym_344 y') ≤ dist y y' :=
  (v.dist_nnreal_eq_zero_lem y y').1.trans (aux_sym_6440.dist_le_lem_184 v.aux_sym_1852 y y')

private theorem dist_le_lem_278 (y z z' : aux_sym_6440 𝔏) :
    |v.b y (v.aux_sym_344 z) - v.b y (v.aux_sym_344 z')| ≤ aux_sym_2804 y * dist z z' := by
  have h := (v.dist_nnreal_eq_zero_lem y 0).2.2.2.2 (v.aux_sym_344 z) (v.aux_sym_344 z') (v.dist_nnreal_eq_zero_lem z z).2.1
    (v.dist_nnreal_eq_zero_lem z' z').2.1
  rw [v.aux_sym_4556, v.aux_sym_4556, sub_zero, sub_zero] at h
  exact h.trans (mul_le_mul (aux_sym_6440.dist_le_lem_184 v.aux_sym_1852 y 0) (v.dist_le_lem_381 z z') dist_nonneg
    dist_nonneg)

theorem dist_le_lem_138 (y y' z z' : aux_sym_6440 𝔏) :
    v.b y (v.aux_sym_344 z) - v.b y' (v.aux_sym_344 z') ≤ dist y y' * aux_sym_2804 z + aux_sym_2804 y' * dist z z' := by
  have h₁ := (v.dist_nnreal_eq_zero_lem y y').2.2.2.2 (v.aux_sym_344 z) AuxNs423.o (v.dist_nnreal_eq_zero_lem z z).2.1 v.aux_eq_zero_lem_1065
  rw [v.aux_eq_zero_lem_492, v.aux_eq_zero_lem_492, sub_zero, sub_zero, v.dist_eq_lem_21] at h₁
  have h₂ := (le_abs_self _).trans (v.dist_le_lem_278 y' z z')
  have h₃ : dist y.aux_sym_2728 y'.aux_sym_2728 * aux_sym_2804 z.aux_sym_2728 ≤ dist y y' * aux_sym_2804 z :=
    mul_le_mul (aux_sym_6440.dist_le_lem_184 v.aux_sym_1852 y y') (aux_sym_6440.aux_le_lem_2853 v.aux_sym_1852 z) (aux_sym_10020.aux_sym_6881 _)
      dist_nonneg
  linarith [(le_abs_self _).trans h₁]

end aux_sym_9762

namespace aux_sym_279
variable {A : aux_sym_279}

theorem aux_eq_zero_lem_1675 {ℓ : Nat.Primes} {u : ℤ} (h : padicValInt ℓ u = 0) (y z : A.M.F) :
    A.logNnrealDef ℓ u y z = 0 := by
  rw [logNnrealDef, h, Nat.cast_zero, ((A.pl ℓ).dist_nnreal_eq_zero_lem z z).2.2.2.1, (A.pl ℓ).aux_eq_zero_lem_492, mul_zero]

private theorem aux_lem_4079 (u : ℤ) (y z : A.M.F) :
    (Function.support fun ℓ => A.logNnrealDef ℓ u y z).Finite := by
  refine (u.natAbs.primeFactors.finite_toSet.preimage Subtype.val_injective.injOn).subset
    fun ℓ hℓ => ?_
  have aux_sym_6589 : padicValNat ℓ u.natAbs ≠ 0 := fun h => hℓ (aux_eq_zero_lem_1675 h y z)
  exact Nat.mem_primeFactors.2 ⟨ℓ.2, dvd_of_one_le_padicValNat (by omega),
    fun h => aux_sym_6589 (by rw [h, padicValNat_zero_right])⟩

theorem aux_lem_7252 (u : ℤ) (y z : A.M.F) :
    HasSum (fun ℓ => A.logNnrealDef ℓ u y z) (A.aux_sym_5421 u y z) := by
  rw [aux_sym_5421, finsum_eq_sum _ (aux_lem_4079 u y z)]
  exact hasSum_sum_of_ne_finset_zero fun ℓ hℓ => by simpa using hℓ

private theorem aux_le_lem_8053 {f g : Nat.Primes → ℝ} {a b : ℝ} (hf : HasSum f a)
    (hg : HasSum g b) (h : ∀ ℓ, |f ℓ| ≤ g ℓ) : |a| ≤ b :=
  abs_le.2 ⟨hasSum_le (fun ℓ => (neg_le_neg (h ℓ)).trans (neg_abs_le (f ℓ))) hg.neg hf,
    hasSum_le (fun ℓ => (le_abs_self _).trans (h ℓ)) hf hg⟩

theorem dist_log_le_lem_9 (u : ℤ) (y y' z z' : A.M.F) :
    A.aux_sym_5421 u y z - A.aux_sym_5421 u y' z' ≤
      Real.log |(u : ℝ)| * (dist y y' * aux_sym_2804 z + aux_sym_2804 y' * dist z z') := by
  refine hasSum_le (fun ℓ => ?_) ((aux_lem_7252 u y z).sub (aux_lem_7252 u y' z'))
    ((log_lem u).mul_right _)
  have hl : 0 ≤ Real.log ℓ := Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  have h := (A.pl ℓ).dist_le_lem_138 y y' ((padicValInt ℓ u : ℝ≥0) • z)
    ((padicValInt ℓ u : ℝ≥0) • z')
  rw [aux_sym_10020.aux_eq_lem_14871, aux_sym_10020.dist_eq_of_nnreal_lem] at h
  simp only [logNnrealDef, ← mul_sub, mul_assoc]
  refine mul_le_mul_of_nonneg_left (h.trans_eq ?_) hl
  push_cast
  ring

theorem aux_eq_zero_lem_172 (u : ℤ) (z : A.M.F) : A.aux_sym_5421 u 0 z = 0 := by
  simp only [aux_sym_5421, logNnrealDef, aux_sym_9762.aux_sym_4556, mul_zero, finsum_zero]

theorem log_le_lem_367 (u : ℤ) (y z : A.M.F) :
    |A.aux_sym_5421 u y z| ≤ Real.log |(u : ℝ)| * (aux_sym_2804 y * aux_sym_2804 z) := by
  have h₁ := dist_log_le_lem_9 u y 0 z z
  have h₂ := dist_log_le_lem_9 u 0 y z z
  rw [aux_eq_zero_lem_172, sub_zero] at h₁
  rw [aux_eq_zero_lem_172, dist_comm (0 : A.M.F)] at h₂
  simp only [dist_self, mul_zero, add_zero, aux_sym_10020.aux_eq_zero_lem_2150] at h₁ h₂
  change _ ≤ Real.log |(u : ℝ)| * (aux_sym_2804 y * aux_sym_2804 z) at h₁ h₂
  exact abs_le.2 ⟨by linarith, h₁⟩

theorem dist_log_le_lem_13 {v' u : ℤ} (aux_sym_6589 : v' ≠ 0) (hu : u ≠ 0) (r : ℕ) (y z w : A.M.F) :
    |A.aux_sym_5421 (v' * u ^ r) y z - A.aux_sym_5421 u y w| ≤
      Real.log |(v' : ℝ)| * (aux_sym_2804 y * aux_sym_2804 z) +
        Real.log |(u : ℝ)| * (aux_sym_2804 y * dist w ((r : ℝ≥0) • z)) := by
  refine aux_le_lem_8053 ((aux_lem_7252 _ y z).sub (aux_lem_7252 u y w))
    (((log_lem v').mul_right _).add ((log_lem u).mul_right _))
    fun ℓ => ?_
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  have hl : 0 ≤ Real.log ℓ := Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  have hk : padicValInt ℓ (v' * u ^ r) = padicValInt ℓ v' + r * padicValInt ℓ u := by
    rw [padicValInt.mul aux_sym_6589 (pow_ne_zero r hu), padicValInt, padicValInt, Int.natAbs_pow,
      padicValNat.pow]
    rfl
  set a := padicValInt ℓ v'
  set c := padicValInt ℓ u
  have e : ((r * c : ℕ) : ℝ≥0) • z = (c : ℝ≥0) • (r : ℝ≥0) • z := by
    rw [← mul_smul, Nat.cast_mul, mul_comm]
  have hd : dist (((a + r * c : ℕ) : ℝ≥0) • z) ((c : ℝ≥0) • w) ≤
      a * aux_sym_2804 z + c * dist w ((r : ℝ≥0) • z) := by
    refine (dist_triangle _ (((r * c : ℕ) : ℝ≥0) • z) _).trans_eq ?_
    rw [aux_sym_10020.dist_nnreal_fld, e, aux_sym_10020.dist_eq_of_nnreal_lem, dist_comm w]
    push_cast
    rw [add_sub_cancel_right, abs_of_nonneg (by positivity)]
    rfl
  simp only [logNnrealDef, hk, ← mul_sub, abs_mul, abs_of_nonneg hl]
  calc _ ≤ Real.log ℓ * (aux_sym_2804 y * (a * aux_sym_2804 z + c * dist w ((r : ℝ≥0) • z))) :=
        mul_le_mul_of_nonneg_left (((A.pl ℓ).dist_le_lem_278 y _ _).trans
          (mul_le_mul_of_nonneg_left hd (aux_sym_10020.aux_sym_6881 _))) hl
    _ = _ := by ring

end aux_sym_279

end aux_sym_4249
