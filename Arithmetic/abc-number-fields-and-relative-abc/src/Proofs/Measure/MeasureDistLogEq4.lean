import Proofs.Metric.CoprimeDistLog3
import Proofs.Measure.MeasurableMeasureIntegrableEq8

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs124
open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_10020

theorem aux_eq_lem_8925 {A : aux_sym_279} (q : Nat.Primes) (T : A.M.Sub Unit) {n : A.X q}
    (hn : (A.pl q).aux_sym_10069 n = 0) :
    (A.pl q).b (aux_sym_6440.aux_sym_294 T) n = A.aux_sym_7820 q T n := by
  have e : (fun a => A.aux_sym_7820 q ((aux_sym_6440.aux_sym_294 T).step a) n) = (Set.Ioc 0 1).indicator fun _ =>
      A.aux_sym_7820 q T n := by
    funext a
    rcases le_or_gt a 0 with h₀ | h₀
    · rw [aux_sym_6440.aux_eq_lem_13615 T h₀, aux_eq_zero_lem_800 q hn, Set.indicator_of_notMem fun h => h.1.not_ge h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · rw [aux_sym_6440.aux_eq_lem_7326 T h₀ h₁, Set.indicator_of_mem (Set.mem_Ioc.2 ⟨h₀, h₁⟩)]
    · rw [aux_sym_6440.aux_eq_lem_12890 T h₁, aux_eq_zero_lem_1641 q n, Set.indicator_of_notMem fun h => h.2.not_gt h₁]
  have fin : (Set.range (aux_sym_6440.aux_sym_294 T).step).Finite := by
    refine (Set.toFinite ({⊤, T, ⊥} : Set (A.M.Sub Unit))).subset ?_
    rintro _ ⟨a, rfl⟩
    rcases le_or_gt a 0 with h₀ | h₀
    · simp [aux_sym_6440.aux_eq_lem_13615 T h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · simp [aux_sym_6440.aux_eq_lem_7326 T h₀ h₁]
    · simp [aux_sym_6440.aux_eq_lem_12890 T h₁]
  rw [integral_eq_lem_46 q fin hn, e, integral_indicator_const _ measurableSet_Ioc]
  simp

theorem aux_sym_4556 {A : aux_sym_279} (q : Nat.Primes) (n : A.X q) : (A.pl q).b 0 n = 0 := by
  have h := (A.pl q).aux_sym_1544 0 0 (0 : A.M.F) n
  rwa [aux_sym_6440.aux_eq_lem_6083, aux_sym_10020.zero_smul', NNReal.coe_zero, zero_mul] at h

theorem aux_lem_24691 : aux_sym_1183 := by
  intro A d q n n' hn hn'
  have aux_sym_5417 : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  refine ⟨fun T => ?_, fun y => ?_, fun S T => ?_, fun y hy => ?_, fun y w => ?_⟩
  · have h := aux_sym_223.AuxNs2376.dist_le_lem_15 (T := (A.pl q).T) (A.fld_288 q T).1 n n'
    simp only [AuxNs3026, aux_sym_7820]
    rw [show d.deg T + Real.log q * (A.pl q).T.aux_sym_6907 (A.aux_sym_2528 q T) n.pt.1 -
        (d.deg T + Real.log q * (A.pl q).T.aux_sym_6907 (A.aux_sym_2528 q T) n'.pt.1) =
        Real.log q * ((A.pl q).T.aux_sym_6907 (A.aux_sym_2528 q T) n.pt.1 - (A.pl q).T.aux_sym_6907
            (A.aux_sym_2528 q T) n'.pt.1) by ring,
      abs_mul, abs_of_nonneg aux_sym_5417]
    exact mul_le_mul_of_nonneg_left h aux_sym_5417
  · have h := ((A.pl q).dist_nnreal_eq_zero_lem y 0).2.2.2.2 n n' hn hn'
    rw [aux_sym_4556, aux_sym_4556, sub_zero, sub_zero, aux_sym_6440.aux_eq_zero_lem_1335] at h
    simp only [logDef_120]
    rw [show d.D y - Real.log q * (A.pl q).b y n - (d.D y - Real.log q * (A.pl q).b y n') =
        -(Real.log q * ((A.pl q).b y n - (A.pl q).b y n')) by
          ring, abs_neg, abs_mul, abs_of_nonneg aux_sym_5417]
    exact mul_le_mul_of_nonneg_left h aux_sym_5417
  · have h := ((A.pl q).dist_nnreal_eq_zero_lem (aux_sym_6440.aux_sym_294 S) (aux_sym_6440.aux_sym_294 T)).2.2.2.2 n AuxNs423.o hn (A.pl q).aux_eq_zero_lem_1065
    rw [(A.pl q).aux_eq_zero_lem_492, (A.pl q).aux_eq_zero_lem_492, sub_zero, sub_zero, aux_eq_lem_8925 q S hn,
        aux_eq_lem_8925 q T hn] at h
    have hc : dist (aux_sym_6440.aux_sym_294 S).aux_sym_2728 (aux_sym_6440.aux_sym_294 T).aux_sym_2728 ≤ √(AuxStruct315.aux_decl_247 S T) := by
      refine (aux_sym_6440.dist_le_lem_184 (A.pl q).aux_sym_1852 _ _).trans_eq ?_
      rw [← aux_sym_6440.dist_eq_lem_60, Real.sqrt_sq dist_nonneg]
    exact h.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)
  · have h₁ := d.aux_sym_3481 hy
    have h₂ := (le_abs_self _).trans ((A.pl q).dist_le_lem_175 y n)
    have h₃ := mul_le_mul_of_nonneg_left h₂ aux_sym_5417
    simp only [logDef_120]
    nlinarith
  · have h := mul_le_mul_of_nonneg_left ((A.pl q).dist_eq_zero_lem_4 y w).1 aux_sym_5417
    simp only [logDef_120]
    linarith

theorem aux_lem_14946 : aux_sym_6445 := by
  intro A d q n hn
  have aux_sym_5417 : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  refine ⟨fun T c => ?_, fun C y z R hC hR aux_sym_10730 aux_sym_403 hy hz => ?_⟩
  · have hD := d.aux_sym_2338 c 0 (aux_sym_6440.aux_sym_294 T)
    have hb := (A.pl q).aux_sym_1544 c 0 (aux_sym_6440.aux_sym_294 T) n
    rw [aux_sym_6440.aux_eq_lem_6083] at hD hb
    simp only [logDef_120, AuxNs3026, hD, hb, d.aux_eq_lem_1792, aux_eq_lem_8925 q T hn]
    ring
  · have hy' : AuxNs3783 y 1 R := aux_iff_lem_984.2 hy
    have hz' : AuxNs3783 z 1 R := aux_iff_lem_984.2 hz
    have box := hC y z 1 R one_pos (by exact_mod_cast hR) aux_sym_10730 aux_sym_403 hy' hz'
    rw [div_one] at box
    have col := mul_le_mul_of_nonneg_left (d.aux_le_lem_4988 one_pos aux_sym_10730 aux_sym_403 hy' hz' q n hn) aux_sym_5417
    have part := (d.log_lem_53 one_pos aux_sym_10730 aux_sym_403 hy' hz').sum_le_tsum {q} fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) (aux_le_lem_7000 ℓ y z)
    rw [Finset.sum_singleton] at part
    simp only [AuxNs273.logSumDef_11] at box
    simp only [mul_add, mul_sub] at col
    simp only [logDef_120]
    linarith

end aux_sym_5167.E.AuxNs124
