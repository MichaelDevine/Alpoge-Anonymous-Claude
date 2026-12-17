module

public import Proofs.Measure.MeasureIntegralFilterIff
public import Proofs.Measure.MeasureMatrixDetLe2
public import Proofs.Measure.MeasureMatrixTendsto7
import Proofs.Measure.MeasureIntegralMatrixEq4
import Proofs.Measure.MeasurableMeasureIntegrableLe6
import Proofs.Prime.PrimeLogFinsupp

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace AuxNs273
open aux_sym_279
variable {A : aux_sym_279} (d : AuxNs273 A) {y z : A.M.F} {δ R : ℝ} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem integrable_lem_83 (h : A.AuxNs1526 y) : Integrable fun a => d.deg (y.step a) :=
  aux_sym_6440.integrable_lem_55 h.1 d.deg d.aux_lem_32774 d.aux_eq_zero_lem_858
theorem aux_sym_3481 (h : A.AuxNs1526 y) : 0 ≤ d.D y :=
  neg_nonneg.2 (integral_nonpos fun a => d.nonpos _ (h.2 a))
theorem aux_lem_13119 : d.D 0 = 0 := by
  simp only [D, aux_sym_6440.aux_sym_8603, apply_ite d.deg, d.aux_eq_zero_lem_858, d.aux_lem_32774, ite_self, integral_zero, neg_zero]
theorem aux_eq_lem_1792 {S : A.M.Sub Unit} : d.D (aux_sym_6440.aux_sym_294 S) = -d.deg S := by
  have e : (fun a => d.deg ((aux_sym_6440.aux_sym_294 S).step a)) = (Set.Ioc 0 1).indicator fun _ => d.deg S := by
    funext a
    rcases le_or_gt a 0 with h₀ | h₀
    · rw [aux_sym_6440.aux_eq_lem_13615 S h₀, d.aux_eq_zero_lem_858, Set.indicator_of_notMem fun h => h.1.not_ge h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · rw [aux_sym_6440.aux_eq_lem_7326 S h₀ h₁, Set.indicator_of_mem (Set.mem_Ioc.2 ⟨h₀, h₁⟩)]
    · rw [aux_sym_6440.aux_eq_lem_12890 S h₁, d.aux_lem_32774, Set.indicator_of_notMem fun h => h.2.not_gt h₁]
  rw [D, e, integral_indicator_const _ measurableSet_Ioc]
  simp
theorem aux_eq_lem_5493 (g : aux_sym_4202 aux_sym_247) (h : A.AuxNs1526 y) : d.D (A.toAuxStruct53.aux_sym_192 g y) = d.D y := by
  simp only [D, AuxStruct53.aux_sym_4406, d.act g _ (h.2 _)]
theorem aux_sym_2338 (ξ : ℝ≥0) (c : ℝ) (y : A.M.F) : d.D ((ξ • y).aux_sym_366 c) = ξ * d.D y := by
  have shift : d.D ((ξ • y).aux_sym_366 c) = d.D (ξ • y) :=
    congrArg Neg.neg (integral_sub_right_eq_self (fun a => d.deg ((ξ • y).step a)) c)
  rw [shift]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [aux_sym_10020.zero_smul', d.aux_lem_13119, NNReal.coe_zero, zero_mul]
  · simp only [D, aux_sym_6440.aux_sym_10291 hξ]
    rw [Measure.integral_comp_div fun a => d.deg (y.step a), NNReal.abs_eq, smul_eq_mul, mul_neg]
theorem aux_lem_9704 (h : A.AuxNs1526 y) (hδ : 0 < δ) : ∃ θ ∈ Set.Ico 0 δ, d.D (y.aux_decl_82 δ θ hδ) ≤ d.D y := by
  simpa only [D, integral_neg] using aux_sym_6440.integral_le_lem_40 h.1 hδ (fun S => -d.deg S) (by rw [d.aux_lem_32774, neg_zero])
    (by rw [d.aux_eq_zero_lem_858, neg_zero]) fun a => neg_nonneg.2 (d.nonpos _ (h.2 a))
theorem le_of_nnreal_lem_203 (h : A.AuxNs1526 y) (a : ℝ≥0) : d.D (y.aux_decl_133 a) ≤ d.D y := by
  refine neg_le_neg (integral_mono (d.integrable_lem_83 h) (d.integrable_lem_83 (h.aux_decl_133 a)) fun b => ?_)
  simp only [aux_sym_6440.aux_sym_7525]
  split_ifs
  · exact (d.nonpos _ (h.2 b)).trans_eq d.aux_eq_zero_lem_858.symm
  · exact le_rfl
  · exact (d.nonpos _ (h.2 b)).trans_eq d.aux_lem_32774.symm
theorem eventually_filter_lem_36 : ∀ᶠ C in atTop, d.nnrealDef_99 C := by
  filter_upwards [eventually_ge_atTop ((3 + 4 * √integralDef) * Real.pi)] with C hC x δ θ hδ a hx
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
  have le := integral_mono (d.integrable_lem_83 fin).neg ((integrable_lem_6 hs).const_mul _) bound
  rw [integral_const_mul, integral_eq_lem_12 hs] at le
  rw [D, ← integral_neg, (A.toAuxStruct53.aux_eq_zero_lem_665 hx).2]
  exact le.trans (by nlinarith)
theorem aux_decl_805 : ∀ᶠ C in atTop, d.logDef_47 C := by
  filter_upwards [eventually_ge_atTop 96] with C hC y z δ R hδ hR aux_sym_10730 aux_sym_403 hy hz
  have h := d.integral_log_le_lem_6 hδ hR aux_sym_10730 aux_sym_403 hy hz d.deg d.aux_lem_32774 d.aux_eq_zero_lem_858 (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) 4 (by norm_num)
    fun S S' hS hS' => by simpa using d.aux_lem_171 hS hS'
  have pos : 0 ≤ R * Real.log (2 * R / δ) :=
    mul_nonneg (hδ.le.trans hR) (Real.log_nonneg ((one_le_div hδ).2 (by linarith)))
  have := mul_le_mul_of_nonneg_right hC pos
  simp only [logSumDef_11, D]
  linarith

include d in
theorem aux_le_lem_4988 (hδ : 0 < δ) (aux_sym_10730 : A.AuxNs1526 y) (aux_sym_403 : A.AuxNs1526 z) (hy : AuxNs3783 y δ R) (hz : AuxNs3783 z δ R)
    (ℓ : Nat.Primes) (n : A.X ℓ) (hn : (A.pl ℓ).aux_sym_10069 n = 0) :
    (A.pl ℓ).b y n + (A.pl ℓ).b z n - A.aux_sym_139 ℓ y z ≤ (A.pl ℓ).b (y ⊞₂ z) n := by
  classical
  have log : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast ℓ.2.one_lt)
  have h := d.integral_log_le_lem_6 hδ (le_max_right R δ) aux_sym_10730 aux_sym_403 (hy.aux_lem_11740 (le_max_left R δ))
    (hz.aux_lem_11740 (le_max_left R δ)) (fun S => A.aux_sym_7820 ℓ S n) (aux_eq_zero_lem_1641 ℓ n) (aux_eq_zero_lem_800 ℓ hn)
    (fun aux_sym_3989 => if aux_sym_3989 = ℓ then -1 else 0) (Real.log ℓ)⁻¹ (fun aux_sym_3989 => ?_) 0 le_rfl fun S S' hS hS' => ?_
  · simp only [ite_mul, zero_mul, tsum_ite_eq] at h
    rw [integral_eq_lem_46 ℓ aux_sym_10730.1 hn, integral_eq_lem_46 ℓ aux_sym_403.1 hn, integral_eq_lem_46 ℓ (aux_sym_10730.box aux_sym_403).1 hn]
    linarith
  · split_ifs with e
    · rw [e, inv_mul_cancel₀ log.ne', abs_neg, abs_one]
    · exact abs_zero.trans_le (mul_nonneg (inv_pos.2 log).le (Real.log_natCast_nonneg _))
  · simp only [ite_mul, zero_mul, tsum_ite_eq]
    linarith [aux_le_lem_8079 ℓ d hS hS' n]
include d in
theorem dist_le_lem_179 (hδ : 0 < δ) (aux_sym_10730 : A.AuxNs1526 y) (aux_sym_403 : A.AuxNs1526 z) (hy : AuxNs3783 y δ R) (hz : AuxNs3783 z δ R) (P : Nat.Primes) :
    dist (A.auxDef_6224 P (y ⊞₂ z)) (A.auxDef_6224 P y ⊞₂ A.auxDef_6224 P z) ^ 2 ≤ 8 * R * A.aux_sym_139 P y z ∧
      aux_sym_6129 (A.auxDef_6224 P y) (A.auxDef_6224 P z) ≤ aux_sym_6129 y z + 4 * R * A.aux_sym_139 P y z := by
  have hR : 0 ≤ R := not_lt.1 fun hR => by
    have e := congrArg aux_sym_3844.aux_sym_6360 (hy.2.1.symm.trans (hy.2.2 (-R) (by linarith)))
    rw [aux_sym_3844.aux_eq_zero_lem_1398, ← aux_sym_3844.aux_sym_127, A.mass] at e
    exact one_ne_zero e
  obtain ⟨h₁, h₂⟩ := aux_sym_6440.integral_dist_le_lem_3 (aux_lem_4015 P (hy.box hδ hz)).aux_sym_7862
    ((aux_lem_4015 P hy).box hδ (aux_lem_4015 P hz)).aux_sym_7862
  have h₃ := mul_le_mul_of_nonneg_left (d.integral_le_lem_41 hδ aux_sym_10730 aux_sym_403 hy hz P) (by linarith : 0 ≤ 2 * (R + R))
  rw [aux_eq_lem_7953, aux_eq_lem_15214, aux_eq_lem_15214, aux_eq_lem_7953, aux_eq_lem_7953] at h₂
  constructor <;> linarith

variable (ν : AuxNs3 A) {S : A.M.Sub ι}
include d in
theorem le_of_matrix_lem_12 (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (hS : A.AuxNs457 S) (n : A.X ℓ) :
    0 ≤ A.matrixDef_271 ℓ t S n := by
  have pure := (A.fld_288 ℓ (aux_decl_255 t S)).1
  rw [of_matrix_lem_71] at pure
  have h := aux_sym_223.le_of_matrix_lem_123 t (A.fld_288 ℓ S).1 pure (A.fld_288 ℓ (aux_sym_279.aux_sym_4418 t S)).1 (A.aux_sym_6195 ℓ t S)
    (aux_ne_lem_227 ℓ (d.summable t S hS)) n.pt.2
  simp only [matrixDef_271, aux_sym_9836, aux_sym_7820, of_matrix_lem_71]
  linarith
theorem _root_.aux_sym_4249.aux_sym_279.eq_zero_of_matrix_lem_46 [DecidableEq ι] (ℓ : Nat.Primes) {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ}
    (h : s * t = 1) (S : A.M.Sub ι) (n : A.X ℓ) : A.matrixDef_271 ℓ t S n = 0 := by
  rw [matrixDef_271, eq_of_matrix_lem_838, eq_zero_of_matrix_lem_19 ℓ h, eq_of_matrix_lem_100 h, aux_eq_zero_lem_1641, eq_of_matrix_lem_33 ℓ h]
  simp
theorem log_sum_eq_of_matrix_lem (t : Matrix κ ι ℤ) (hS : A.AuxNs457 S) :
    d.aux_sym_10069 S t = d.logSumDef_23 ν S - d.logSumDef_23 ν (aux_decl_255 t S) - d.logSumDef_23 ν (aux_sym_279.aux_sym_4418 t S) +
      (∑ ℓ ∈ ν.supp, Real.log ℓ * A.matrixDef_271 ℓ t S (ν.n ℓ) +
        ∑' ℓ : {ℓ : Nat.Primes // ℓ ∉ ν.supp}, Real.log ℓ.1 * A.aux_sym_9836 ℓ.1 t S) := by
  rw [aux_sym_10069, aux_sym_279.aux_sym_358, ← (log_of_matrix_lem (d.summable t S hS)).sum_add_tsum_subtype_compl ν.supp]
  simp only [logSumDef_23, matrixDef_271, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring
theorem log_sum_le_of_matrix_lem (t : Matrix κ ι ℤ) (hS : A.AuxNs457 S) (s : Finset Nat.Primes) (hs : Disjoint s ν.supp) :
    d.logSumDef_23 ν S - d.logSumDef_23 ν (aux_decl_255 t S) - d.logSumDef_23 ν (aux_sym_279.aux_sym_4418 t S) + ∑ ℓ ∈ s, Real.log ℓ * A.aux_sym_9836 ℓ t S ≤
      d.aux_sym_10069 S t := by
  classical
  have tau : ∑ ℓ ∈ s, Real.log ℓ * A.aux_sym_9836 ℓ t S + ∑ ℓ ∈ ν.supp, Real.log ℓ * A.aux_sym_9836 ℓ t S ≤ A.aux_sym_358 t S := by
    rw [← Finset.sum_union hs]
    exact (log_of_matrix_lem (d.summable t S hS)).sum_le_tsum _ fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have aux_sym_8248 : 0 ≤ ∑ ℓ ∈ ν.supp, Real.log ℓ * A.matrixDef_271 ℓ t S (ν.n ℓ) :=
    Finset.sum_nonneg fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) (d.le_of_matrix_lem_12 ℓ t hS _)
  simp only [matrixDef_271, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at aux_sym_8248
  simp only [aux_sym_10069, logSumDef_23]
  linarith
theorem aux_eq_lem_12969 (S : A.M.Sub ι) : d.logSumDef_23 (AuxNs3.triv A) S = d.deg S := by simp [logSumDef_23, AuxNs3.triv]
theorem aux_eq_lem_2290 (y : A.M.F) : d.aux_sym_7532 (AuxNs3.triv A) y = d.D y := by simp [aux_sym_7532, AuxNs3.triv]
theorem aux_eq_zero_lem_23 : d.logSumDef_23 ν (⊥ : A.M.Sub ι) = 0 := by simp [logSumDef_23, d.aux_lem_32774, aux_eq_zero_lem_1641]
theorem aux_eq_zero_lem_1733 : d.logSumDef_23 ν (⊤ : A.M.Sub ι) = 0 := by simp [logSumDef_23, d.aux_eq_zero_lem_858, aux_eq_zero_lem_800 _ (ν.aux_sym_10069 _)]
theorem eq_of_matrix_lem_818 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (hS : A.AuxNs457 S) :
    d.aux_sym_10069 S t = d.logSumDef_23 ν S - d.logSumDef_23 ν (aux_sym_279.aux_sym_4418 t S) := by
  rw [d.log_sum_eq_of_matrix_lem ν t hS, eq_of_matrix_lem_100 h, d.aux_eq_zero_lem_23]
  simp [eq_zero_of_matrix_lem_46 _ h, eq_of_matrix_lem_838, eq_zero_of_matrix_lem_19 _ h]
theorem aux_eq_lem_9917 {S' : A.M.Sub κ} (hS : A.AuxNs457 S) (hS' : A.AuxNs457 S') :
    d.logSumDef_23 ν (aux_decl_764 S S') = d.logSumDef_23 ν S + d.logSumDef_23 ν S' := by
  simp only [logSumDef_23, d.aux_sym_6126 S S' hS hS', aux_eq_lem_16328, mul_add, Finset.sum_add_distrib]
  ring
theorem sum_eq_lem_880 {U : ι → A.M.Sub Unit} (h : ∀ j, A.AuxNs457 (U j)) :
    d.logSumDef_23 ν (aux_sym_10033.aux_sym_3244 U) = ∑ j, d.logSumDef_23 ν (U j) := by
  simp only [logSumDef_23, d.sum_eq_lem_266 h, sum_eq_lem_389, Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
theorem integral_eq_lem_63 (h : A.AuxNs1526 y) : d.aux_sym_7532 ν y = -∫ a, d.logSumDef_23 ν (y.step a) := by
  have int : ∀ ℓ : Nat.Primes, Integrable fun a => Real.log ℓ * A.aux_sym_7820 ℓ (y.step a) (ν.n ℓ) := fun ℓ =>
    (aux_sym_6440.integrable_lem_55 h.1 (fun S => A.aux_sym_7820 ℓ S (ν.n ℓ)) (aux_eq_zero_lem_1641 ℓ _) (aux_eq_zero_lem_800 ℓ (ν.aux_sym_10069 ℓ))).const_mul _
  simp only [aux_sym_7532, D, logSumDef_23, integral_eq_lem_46 _ h.1 (ν.aux_sym_10069 _)]
  rw [integral_add (d.integrable_lem_83 h) (integrable_finsetSum _ fun ℓ _ => int ℓ),
    integral_finsetSum _ fun ℓ _ => int ℓ]
  simp only [integral_const_mul]
  ring
theorem finset_sum_eq_lem_72 (h : A.AuxNs1526 y) {R : ℕ} (hy : aux_sym_10033.AuxNs2652 y R) :
    d.aux_sym_7532 ν y = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, d.logSumDef_23 ν (y.step i) := by
  rw [d.integral_eq_lem_63 ν h, (aux_iff_lem_984.2 hy).integral_lem_8 one_pos (d.logSumDef_23 ν) (d.aux_eq_zero_lem_23 ν)
    (d.aux_eq_zero_lem_1733 ν) (mul_one _).ge]
  simp
theorem _root_.aux_sym_4249.aux_sym_279.finset_sum_eq_lem_53 (ℓ : Nat.Primes) {R : ℕ} (hy : aux_sym_10033.AuxNs2652 y R) (n : A.X ℓ)
    (hn : (A.pl ℓ).aux_sym_10069 n = 0) : (A.pl ℓ).b y n = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.aux_sym_7820 ℓ (y.step i) n := by
  have hy' := aux_iff_lem_984.2 hy
  rw [integral_eq_lem_46 ℓ (hy'.aux_lem_204 one_pos) hn,
    hy'.integral_lem_8 one_pos (fun S => A.aux_sym_7820 ℓ S n) (aux_eq_zero_lem_1641 ℓ n) (aux_eq_zero_lem_800 ℓ hn) (mul_one _).ge]
  simp
theorem log_le_lem_594 {C : ℝ} (hC : d.logDef_47 C) (hδ : 0 < δ) (hR : δ ≤ R) (aux_sym_10730 : A.AuxNs1526 y) (aux_sym_403 : A.AuxNs1526 z)
    (hy : AuxNs3783 y δ R) (hz : AuxNs3783 z δ R) :
    d.aux_sym_7532 ν (y ⊞₂ z) ≤ d.aux_sym_7532 ν y + d.aux_sym_7532 ν z + C * R * Real.log (2 * R / δ) := by
  have box := hC y z δ R hδ hR aux_sym_10730 aux_sym_403 hy hz
  have part := (d.log_lem_53 hδ aux_sym_10730 aux_sym_403 hy hz).sum_le_tsum ν.supp fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (aux_le_lem_7000 ℓ y z)
  have col := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ ν.supp) => mul_le_mul_of_nonneg_left
    (d.aux_le_lem_4988 hδ aux_sym_10730 aux_sym_403 hy hz ℓ (ν.n ℓ) (ν.aux_sym_10069 ℓ)) (Real.log_natCast_nonneg ℓ)
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at col
  simp only [logSumDef_11] at box
  simp only [aux_sym_7532]
  linarith
theorem _root_.aux_sym_4249.aux_sym_279.sum_eq_of_finset_lem_24 {u : ℤ} (hu : u ≠ 0) (y z : A.M.F) (s : Finset Nat.Primes)
    (hs : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ u → ℓ ∈ s) : A.aux_sym_5421 u y z = ∑ ℓ ∈ s, A.logNnrealDef ℓ u y z := by
  refine finsum_eq_sum_of_support_subset _ fun ℓ hℓ => hs ℓ (by_contra fun h => hℓ ?_)
  change A.logNnrealDef ℓ u y z = 0
  rw [logNnrealDef, padicValInt.eq_zero_of_not_dvd h, Nat.cast_zero, ((A.pl ℓ).dist_nnreal_eq_zero_lem z z).2.2.2.1, aux_sym_9762.aux_eq_zero_lem_492, mul_zero]
theorem _root_.aux_sym_4249.aux_sym_279.log_le_lem_790 {u : ℤ} (hu : u ≠ 0) (y z : A.M.F) :
    |A.aux_sym_5421 u y z| ≤ Real.log |(u : ℝ)| * (aux_sym_2804 z.aux_sym_2728 * aux_sym_2804 y.aux_sym_2728) := by
  have fin : {ℓ : Nat.Primes | ((ℓ : ℕ) : ℤ) ∣ u}.Finite :=
    ((Set.finite_Iic u.natAbs).preimage Subtype.val_injective.injOn).subset fun ℓ hℓ =>
      Nat.le_of_dvd (Int.natAbs_pos.2 hu) (Int.natCast_dvd.1 hℓ)
  have one : ∀ ℓ : Nat.Primes, |A.logNnrealDef ℓ u y z| ≤
      Real.log ℓ * padicValInt ℓ u * (aux_sym_2804 z.aux_sym_2728 * aux_sym_2804 y.aux_sym_2728) := fun ℓ => by
    obtain ⟨-, -, aux_sym_7026, base, -⟩ := (A.pl ℓ).dist_nnreal_eq_zero_lem z z
    have h := (A.pl ℓ).dist_le_lem_175 y ((A.pl ℓ).aux_sym_344 ((padicValInt ℓ u : ℝ≥0) • z))
    rw [← base, aux_sym_7026 (padicValInt ℓ u) 0, NNReal.coe_zero, sub_zero, NNReal.abs_eq, NNReal.coe_natCast] at h
    rw [logNnrealDef, abs_mul, abs_of_nonneg (Real.log_natCast_nonneg _), mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.trans_eq (by ring)) (Real.log_natCast_nonneg _)
  rw [sum_eq_of_finset_lem_24 hu y z fin.toFinset fun ℓ h => fin.mem_toFinset.2 h]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun ℓ _ => one ℓ).trans ?_)
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (aux_sym_6881 _) (aux_sym_6881 _))
  exact sum_le_hasSum _ (fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
    (log_lem u)

end AuxNs273
end aux_sym_4249
