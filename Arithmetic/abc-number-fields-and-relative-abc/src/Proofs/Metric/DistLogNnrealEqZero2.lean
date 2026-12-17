import Proofs.Measure.MeasureIntegralNumberField10
import Proofs.Measure.MeasureNnrealIndicatorEq2

open scoped NNReal
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263
open aux_sym_4249 aux_sym_10020 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs5953

theorem aux_sym_4556 (A : AuxStruct6) (q : Nat.Primes) (n : A.X q) : (A.aux_sym_68 q).b 0 n = 0 := by
  have h := (A.aux_sym_68 q).aux_sym_1544 0 0 (0 : A.M.F) n
  rwa [aux_sym_6440.aux_eq_lem_6083, aux_sym_10020.zero_smul', NNReal.coe_zero, zero_mul] at h

theorem dist_log_le_lem_21 (A : AuxStruct6) (q : Nat.Primes) (n n' : A.X q) (T : A.M.Sub Unit) :
    |A.AuxNs3026 q n T - A.AuxNs3026 q n' T| ≤ Real.log q * dist n n' := by
  have aux_sym_5417 : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have h := aux_sym_223.AuxNs2376.dist_le_lem_15 (T := (A.aux_sym_68 q).T) (A.B.fld_288 q T).1 n n'
  rw [AuxStruct6.AuxNs3026, AuxStruct6.AuxNs3026, show A.aux_sym_377 T + Real.log q * A.B.aux_sym_7820 q T
      n - (A.aux_sym_377 T + Real.log q * A.B.aux_sym_7820 q T n') =
      Real.log q * (A.B.aux_sym_7820 q T n - A.B.aux_sym_7820 q T n') by ring, abs_mul, abs_of_nonneg aux_sym_5417]
  exact mul_le_mul_of_nonneg_left h aux_sym_5417

theorem dist_log_le_lem_11 (A : AuxStruct6) (q : Nat.Primes) (n n' : A.X q) (hn : (A.aux_sym_68 q).aux_sym_10069 n = 0)
    (hn' : (A.aux_sym_68 q).aux_sym_10069 n' = 0) (y : A.M.F) :
    |A.logDef_120 q n y - A.logDef_120 q n' y| ≤ Real.log q * (aux_sym_2804 y.aux_sym_2728 * dist n n') := by
  have aux_sym_5417 : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have h := ((A.aux_sym_68 q).dist_nnreal_eq_zero_lem y 0).2.2.2.2 n n' hn hn'
  rw [aux_sym_4556, aux_sym_4556, sub_zero, sub_zero, aux_sym_6440.aux_eq_zero_lem_1335] at h
  rw [AuxStruct6.logDef_120, AuxStruct6.logDef_120, show A.D y - Real.log q *
      (A.aux_sym_68 q).b y n - (A.D y - Real.log q * (A.aux_sym_68 q).b y n') =
      -(Real.log q * ((A.aux_sym_68 q).b y n - (A.aux_sym_68 q).b y n')) by
        ring, abs_neg, abs_mul, abs_of_nonneg aux_sym_5417]
  exact mul_le_mul_of_nonneg_left h aux_sym_5417

theorem dist_le_lem_366 (A : AuxStruct6) (q : Nat.Primes) (n : A.X q) (hn : (A.aux_sym_68 q).aux_sym_10069 n = 0)
    (S T : A.M.Sub Unit) :
    |A.B.aux_sym_7820 q S n - A.B.aux_sym_7820 q T n| ≤ √(AuxStruct315.aux_decl_247 S T) * dist n AuxNs423.o := by
  have h := ((A.aux_sym_68 q).dist_nnreal_eq_zero_lem (aux_sym_6440.aux_sym_294 S) (aux_sym_6440.aux_sym_294 T)).2.2.2.2 n AuxNs423.o hn (A.aux_sym_68 q).aux_eq_zero_lem_1065
  rw [(A.aux_sym_68 q).aux_eq_zero_lem_492, (A.aux_sym_68 q).aux_eq_zero_lem_492, sub_zero, sub_zero, AuxNs937.aux_eq_lem_4639 A q n S hn,
    AuxNs937.aux_eq_lem_4639 A q n T hn] at h
  have hc : dist (aux_sym_6440.aux_sym_294 S).aux_sym_2728 (aux_sym_6440.aux_sym_294 T).aux_sym_2728 ≤ √(AuxStruct315.aux_decl_247 S T) := by
    refine (aux_sym_6440.dist_le_lem_184 (A.aux_sym_68 q).aux_sym_1852 _ _).trans_eq ?_
    rw [← aux_sym_6440.dist_eq_lem_60, Real.sqrt_sq dist_nonneg]
  exact h.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)

end AuxNs5953

theorem aux_lem_31082 : AuxNs5953 := fun A q n n' hn hn' =>
  ⟨AuxNs5953.dist_log_le_lem_21 A q n n', AuxNs5953.dist_log_le_lem_11 A q n n' hn hn',
      AuxNs5953.dist_le_lem_366 A q n hn⟩

end aux_sym_5167.aux_sym_10058.AuxNs263
