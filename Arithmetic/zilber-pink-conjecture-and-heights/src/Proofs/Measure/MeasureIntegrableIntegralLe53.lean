module
public import Proofs.Measure.MeasureIntegralFilterIff2
public import Proofs.Measure.MeasureMatrixDetLe7
public import Proofs.Measure.MeasureMatrixTendsto15
import Proofs.Measure.MeasureIntegralMatrixEq7
import Proofs.Measure.MeasurableMeasureIntegrableLe43
import Proofs.Prime.PrimeLogFinsupp2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace AuxNs273
open aux_sym_279
variable {A : aux_sym_279} (d : AuxNs273 A) {y z : A.M.F} {δ R : ℝ} {ι κ : Type} [Fintype ι] [Fintype κ]
private theorem log_le_lem_856 (ℓ : Nat.Primes) : 0 ≤ Real.log ℓ :=
  Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
private theorem sum_eq_lem_314 (ℓ : Nat.Primes) (X : Nat.Primes → ℝ) :
    ∑' aux_sym_3989, (if aux_sym_3989 = ℓ then (-1 : ℝ) else 0) * X aux_sym_3989 = -X ℓ := by
  rw [tsum_eq_single ℓ fun b hb => by simp [hb]]
  simp
private theorem aux_le_lem_620 (hy : AuxNs3783 y δ R) : 0 ≤ R := by
  by_contra hR
  have h := congrArg AuxStruct315.val (hy.2.1.symm.trans (hy.2.2 (-R) (by linarith)))
  have hm : AuxStruct315.val (⊤ : A.M.Sub Unit) = 1 := aux_sym_3844.aux_sym_10508.trans A.mass
  rw [aux_sym_7861.val_bot, hm] at h
  exact one_ne_zero h

theorem integrable_lem_83 (h : A.AuxNs1526 y) : Integrable fun a => d.deg (y.step a) :=
  aux_sym_6440.integrable_lem_55 h.1 (fun S => d.deg S) d.aux_lem_32774 d.aux_eq_zero_lem_858
theorem aux_sym_3481 (h : A.AuxNs1526 y) : 0 ≤ d.D y :=
  neg_nonneg.2 (integral_nonpos fun a => d.nonpos _ (h.2 a))
theorem aux_lem_13119 : d.D 0 = 0 := by
  simp [D, aux_sym_6440.aux_sym_8603, apply_ite d.deg, aux_eq_zero_lem_858, aux_lem_32774]
theorem aux_eq_lem_1792 {S : A.M.Sub Unit} : d.D (aux_sym_6440.aux_sym_294 S) = -d.deg S := by
  have : (fun a => d.deg ((aux_sym_6440.aux_sym_294 S).step a)) = (Set.Ioc 0 1).indicator fun _ => d.deg S := by
    ext a
    simp only [aux_sym_6440.aux_sym_4019, Set.indicator_apply, Set.mem_Ioc]
    by_cases h0 : a ≤ 0
    · simp [h0, not_lt.2 h0, aux_eq_zero_lem_858]
    · by_cases h1 : a ≤ 1 <;> simp [h0, h1, lt_of_not_ge h0, aux_lem_32774]
  simp [D, this, integral_indicator_const _ measurableSet_Ioc]
theorem aux_eq_lem_5493 (g : aux_sym_4202 aux_sym_247) (h : A.AuxNs1526 y) : d.D (A.toAuxStruct53.aux_sym_192 g y) = d.D y := by
  simp only [D, AuxStruct53.aux_sym_4406, d.act g _ (h.2 _)]
theorem aux_sym_2338 (ξ : ℝ≥0) (c : ℝ) (y : A.M.F) : d.D ((ξ • y).aux_sym_366 c) = ξ * d.D y := by
  rw [show d.D ((ξ • y).aux_sym_366 c) = d.D (ξ • y) from
    congrArg Neg.neg (integral_sub_right_eq_self (fun a => d.deg ((ξ • y).step a)) c)]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [aux_sym_10020.zero_smul', aux_lem_13119, NNReal.coe_zero, zero_mul]
  · simp only [D, aux_sym_6440.aux_sym_10291 hξ]
    rw [Measure.integral_comp_div (fun a => d.deg (y.step a)) (ξ : ℝ), NNReal.abs_eq, smul_eq_mul, mul_neg]
theorem aux_lem_9704 (h : A.AuxNs1526 y) (hδ : 0 < δ) : ∃ θ ∈ Set.Ico 0 δ, d.D (y.aux_decl_82 δ θ hδ) ≤ d.D y := by
  obtain ⟨θ, hθ, hle⟩ := aux_sym_6440.integral_le_lem_40 h.1 hδ (fun S => -d.deg S) (by simp [aux_lem_32774]) (by simp [aux_eq_zero_lem_858])
    fun a => neg_nonneg.2 (d.nonpos _ (h.2 a))
  exact ⟨θ, hθ, by simpa only [D, integral_neg] using hle⟩
theorem le_of_nnreal_lem_203 (h : A.AuxNs1526 y) (a : ℝ≥0) : d.D (y.aux_decl_133 a) ≤ d.D y := by
  simp only [D, neg_le_neg_iff]
  refine integral_mono (d.integrable_lem_83 h) (d.integrable_lem_83 (h.aux_decl_133 a)) fun b => ?_
  simp only [aux_sym_6440.aux_sym_7525]
  split_ifs <;> simp [aux_eq_zero_lem_858, aux_lem_32774, d.nonpos _ (h.2 b)]
theorem eventually_filter_lem_36 : ∀ᶠ C in atTop, d.nnrealDef_99 C := by
  filter_upwards [eventually_ge_atTop ((3 + 4 * √integralDef) * Real.pi)] with C hC x δ θ hδ a hx
  have hσ : 0 ≤ x.norm := (A.toAuxStruct53.aux_eq_zero_lem_665 hx).2 ▸ aux_sym_6881 _
  have aux_sym_5024 : ∀ b, (((A.F x).aux_decl_82 δ θ hδ).aux_decl_133 a).step b = ⊤ ∨ (((A.F x).aux_decl_82 δ θ hδ).aux_decl_133 a).step b = ⊥ ∨
      ∃ b', |b' - b| ≤ δ ∧ (((A.F x).aux_decl_82 δ θ hδ).aux_decl_133 a).step b = (A.F x).step b' := by
    intro b
    simp only [aux_sym_6440.aux_sym_7525, aux_sym_6440.aux_eq_lem_12189]
    split_ifs
    · exact .inl rfl
    · refine .inr (.inr ⟨_, ?_, rfl⟩)
      have e : δ * ((b - θ) / δ) = b - θ := mul_div_cancel₀ _ hδ.ne'
      have h1 := mul_le_mul_of_nonneg_left (Int.le_ceil ((b - θ) / δ)) hδ.le
      have h2 := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one ((b - θ) / δ)) hδ
      rw [abs_le]
      constructor <;> linarith
    · exact .inr (.inl rfl)
  have fin : A.AuxNs1526 (((A.F x).aux_decl_82 δ θ hδ).aux_decl_133 a) := ⟨aux_sym_6440.of_nnreal_lem_439 _ θ hδ a, fun b => by
    rcases aux_sym_5024 b with e | e | ⟨b', -, e⟩ <;> rw [e]
    exacts [aux_sym_279.aux_sym_5968, aux_sym_279.aux_sym_9692, aux_sym_279.aux_lem_27599 ⟨x, b', hx, rfl⟩]⟩
  refine ⟨fin, ?_⟩
  have hs : 0 < x.norm + δ := by linarith
  have hle : d.D (((A.F x).aux_decl_82 δ θ hδ).aux_decl_133 a) ≤
      ∫ b, (3 + 4 * √integralDef) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := by
    rw [D, ← integral_neg]
    refine integral_mono (d.integrable_lem_83 fin).neg ((integrable_lem_6 hs).const_mul _) fun b => ?_
    have hpos : 0 ≤ (3 + 4 * √integralDef) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := by positivity
    rcases aux_sym_5024 b with e | e | ⟨b', hb, e⟩
    · rw [e, aux_eq_zero_lem_858, neg_zero]
      exact hpos
    · rw [e, aux_lem_32774, neg_zero]
      exact hpos
    · have h1 := d.step _ ⟨x, b', hx, rfl⟩
      rw [A.toAuxStruct53.aux_eq_lem_13720 hx] at h1
      have h2 := aux_le_lem_7547 hσ hδ hb
      rw [e]
      linarith
  rw [integral_const_mul, integral_eq_lem_12 hs] at hle
  rw [(A.toAuxStruct53.aux_eq_zero_lem_665 hx).2]
  have := mul_le_mul_of_nonneg_right hC hs.le
  linarith
theorem aux_decl_805 : ∀ᶠ C in atTop, d.logDef_47 C := by
  filter_upwards [eventually_ge_atTop 96] with C hC y z δ R hδ hR aux_sym_10730 aux_sym_403 hy hz
  have hL : 0 ≤ R * Real.log (2 * R / δ) :=
    mul_nonneg (hδ.le.trans hR) (Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith))
  have key := d.integral_log_le_lem_6 hδ hR aux_sym_10730 aux_sym_403 hy hz (fun S => d.deg S) d.aux_lem_32774 d.aux_eq_zero_lem_858 (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by simp [abs_of_nonneg (log_le_lem_856 ℓ)]) 4 (by norm_num)
    fun S S' hS hS' => by simpa using d.aux_lem_171 hS hS'
  have := mul_le_mul_of_nonneg_right hC hL
  simp only [logSumDef_11, D]
  linarith

include d in
theorem aux_le_lem_4988 (hδ : 0 < δ) (aux_sym_10730 : A.AuxNs1526 y) (aux_sym_403 : A.AuxNs1526 z) (hy : AuxNs3783 y δ R) (hz : AuxNs3783 z δ R)
    (ℓ : Nat.Primes) (n : A.X ℓ) (hn : (A.pl ℓ).aux_sym_10069 n = 0) :
    (A.pl ℓ).b y n + (A.pl ℓ).b z n - A.aux_sym_139 ℓ y z ≤ (A.pl ℓ).b (y ⊞₂ z) n := by
  have key := d.integral_log_le_lem_6 hδ (le_max_right R δ) aux_sym_10730 aux_sym_403 (hy.aux_lem_11740 (le_max_left R δ))
    (hz.aux_lem_11740 (le_max_left R δ)) (fun S => A.aux_sym_7820 ℓ S n) (aux_sym_279.aux_eq_zero_lem_1641 ℓ n) (aux_sym_279.aux_eq_zero_lem_800 ℓ hn)
    (fun aux_sym_3989 => if aux_sym_3989 = ℓ then -1 else 0) (1 / Real.log 2) (fun aux_sym_3989 => ?_) 0 le_rfl fun S S' hS hS' => ?_
  · simp only [sum_eq_lem_314, mul_zero, sub_zero] at key
    rw [aux_sym_279.integral_eq_lem_46 ℓ aux_sym_10730.1 hn, aux_sym_279.integral_eq_lem_46 ℓ aux_sym_403.1 hn,
      aux_sym_279.integral_eq_lem_46 ℓ (aux_sym_10730.box aux_sym_403).1 hn]
    linarith
  · have h2 : Real.log 2 ≤ Real.log aux_sym_3989 := Real.log_le_log two_pos (by exact_mod_cast aux_sym_3989.2.two_le)
    split_ifs
    · rw [abs_neg, abs_one, one_div, inv_mul_eq_div, le_div_iff₀ (Real.log_pos one_lt_two), one_mul]
      exact h2
    · rw [abs_zero]
      positivity
  · simp only [sum_eq_lem_314]
    linarith [aux_sym_279.aux_le_lem_8079 ℓ d hS hS' n]
include d in
theorem dist_le_lem_179 (hδ : 0 < δ) (aux_sym_10730 : A.AuxNs1526 y) (aux_sym_403 : A.AuxNs1526 z) (hy : AuxNs3783 y δ R) (hz : AuxNs3783 z δ R) (P : Nat.Primes) :
    dist (A.auxDef_6224 P (y ⊞₂ z)) (A.auxDef_6224 P y ⊞₂ A.auxDef_6224 P z) ^ 2 ≤ 8 * R * A.aux_sym_139 P y z ∧
      aux_sym_6129 (A.auxDef_6224 P y) (A.auxDef_6224 P z) ≤ aux_sym_6129 y z + 4 * R * A.aux_sym_139 P y z := by
  have hR := aux_le_lem_620 hy
  have hl := mul_le_mul_of_nonneg_left (d.integral_le_lem_41 hδ aux_sym_10730 aux_sym_403 hy hz P) (by linarith : 0 ≤ 2 * (R + R))
  obtain ⟨h1, h2⟩ := aux_sym_6440.integral_dist_le_lem_3 (aux_sym_279.aux_lem_4015 P (AuxNs3783.box hδ hy hz)).aux_sym_7862
    (AuxNs3783.box hδ (aux_sym_279.aux_lem_4015 P hy) (aux_sym_279.aux_lem_4015 P hz)).aux_sym_7862
  have e1 := aux_eq_lem_15214 y z
  have e2 := aux_eq_lem_15214 (A.auxDef_6224 P y) (A.auxDef_6224 P z)
  rw [aux_sym_279.aux_eq_lem_7953, aux_sym_279.aux_eq_lem_7953] at e2
  rw [aux_sym_279.aux_eq_lem_7953] at h2
  constructor <;> linarith

variable (ν : AuxNs3 A) {S : A.M.Sub ι}
include d in
theorem le_of_matrix_lem_12 (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (hS : A.AuxNs457 S) (n : A.X ℓ) :
    0 ≤ A.matrixDef_271 ℓ t S n := by
  have hK : (A.pl ℓ).T.AuxNs94 (A.aux_sym_2528 ℓ S ⊓ AuxStruct26.Sub.aux_sym_254 t ⊥) := by
    rw [← aux_sym_279.of_matrix_lem_71]
    exact (A.fld_288 ℓ _).1
  have := (A.pl ℓ).T.le_of_matrix_lem_123 (n := n.pt.1) t (A.fld_288 ℓ S).1 hK (A.fld_288 ℓ (aux_sym_279.aux_sym_4418 t S)).1
    (A.aux_sym_6195 ℓ t S) (aux_sym_279.aux_ne_lem_227 ℓ (d.summable t S hS)) n.pt.2
  rw [← aux_sym_279.of_matrix_lem_71] at this
  simp only [aux_sym_279.matrixDef_271, aux_sym_279.aux_sym_7820, aux_sym_279.aux_sym_9836]
  linarith
theorem _root_.aux_sym_4249.aux_sym_279.eq_zero_of_matrix_lem_46 [DecidableEq ι] (ℓ : Nat.Primes) {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ}
    (h : s * t = 1) (S : A.M.Sub ι) (n : A.X ℓ) : A.matrixDef_271 ℓ t S n = 0 := by
  simp [aux_sym_279.matrixDef_271, aux_sym_279.eq_of_matrix_lem_838, aux_sym_279.eq_zero_of_matrix_lem_19 ℓ h, aux_sym_279.eq_of_matrix_lem_100 h, aux_sym_279.aux_eq_zero_lem_1641,
    aux_sym_279.eq_of_matrix_lem_33 ℓ h]
theorem log_sum_eq_of_matrix_lem (t : Matrix κ ι ℤ) (hS : A.AuxNs457 S) :
    d.aux_sym_10069 S t = d.logSumDef_23 ν S - d.logSumDef_23 ν (aux_decl_255 t S) - d.logSumDef_23 ν (aux_sym_279.aux_sym_4418 t S) +
      (∑ ℓ ∈ ν.supp, Real.log ℓ * A.matrixDef_271 ℓ t S (ν.n ℓ) +
        ∑' ℓ : {ℓ : Nat.Primes // ℓ ∉ ν.supp}, Real.log ℓ.1 * A.aux_sym_9836 ℓ.1 t S) := by
  have h2 := (aux_sym_279.log_of_matrix_lem (d.summable t S hS)).sum_add_tsum_compl (s := ν.supp)
  change _ + ∑' ℓ : {ℓ : Nat.Primes // ℓ ∉ ν.supp}, _ = _ at h2
  simp only [aux_sym_10069, logSumDef_23, aux_sym_279.aux_sym_358, aux_sym_279.matrixDef_271, ← h2, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  ring
theorem log_sum_le_of_matrix_lem (t : Matrix κ ι ℤ) (hS : A.AuxNs457 S) (s : Finset Nat.Primes) (hs : Disjoint s ν.supp) :
    d.logSumDef_23 ν S - d.logSumDef_23 ν (aux_decl_255 t S) - d.logSumDef_23 ν (aux_sym_279.aux_sym_4418 t S) + ∑ ℓ ∈ s, Real.log ℓ * A.aux_sym_9836 ℓ t S ≤
      d.aux_sym_10069 S t := by
  have hsum := aux_sym_279.log_of_matrix_lem (d.summable t S hS)
  have h1 := hsum.sum_le_tsum (ν.supp ∪ s) fun ℓ _ =>
    mul_nonneg (log_le_lem_856 ℓ) (by rw [aux_sym_279.eq_of_matrix_lem_838]; exact ENNReal.toReal_nonneg)
  rw [Finset.sum_union hs.symm] at h1
  have h2 := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ ν.supp) => mul_le_mul_of_nonneg_left
    (d.le_of_matrix_lem_12 ℓ t hS (ν.n ℓ)) (log_le_lem_856 ℓ)
  simp only [aux_sym_279.matrixDef_271, mul_zero, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const_zero] at h2
  simp only [logSumDef_23, aux_sym_10069, aux_sym_279.aux_sym_358] at h1 ⊢
  linarith
theorem aux_eq_lem_12969 (S : A.M.Sub ι) : d.logSumDef_23 (AuxNs3.triv A) S = d.deg S := by
  simp [logSumDef_23, AuxNs3.triv]
theorem aux_eq_lem_2290 (y : A.M.F) : d.aux_sym_7532 (AuxNs3.triv A) y = d.D y := by
  simp [aux_sym_7532, AuxNs3.triv]
theorem aux_eq_zero_lem_23 : d.logSumDef_23 ν (⊥ : A.M.Sub ι) = 0 := by
  simp [logSumDef_23, aux_lem_32774, aux_sym_279.aux_eq_zero_lem_1641]
theorem aux_eq_zero_lem_1733 : d.logSumDef_23 ν (⊤ : A.M.Sub ι) = 0 := by
  simp [logSumDef_23, aux_eq_zero_lem_858, aux_sym_279.aux_eq_zero_lem_800 _ (ν.aux_sym_10069 _)]
theorem eq_of_matrix_lem_818 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (hS : A.AuxNs457 S) :
    d.aux_sym_10069 S t = d.logSumDef_23 ν S - d.logSumDef_23 ν (aux_sym_279.aux_sym_4418 t S) := by
  simp [aux_sym_10069, logSumDef_23, aux_sym_279.eq_of_matrix_lem_100 h, aux_lem_32774, aux_sym_279.eq_of_matrix_lem_33 _ h, aux_sym_279.aux_sym_358, aux_sym_279.eq_of_matrix_lem_838,
    aux_sym_279.eq_zero_of_matrix_lem_19 _ h]
theorem aux_eq_lem_9917 {S' : A.M.Sub κ} (hS : A.AuxNs457 S) (hS' : A.AuxNs457 S') :
    d.logSumDef_23 ν (aux_decl_764 S S') = d.logSumDef_23 ν S + d.logSumDef_23 ν S' := by
  simp only [logSumDef_23, d.aux_sym_6126 S S' hS hS', aux_sym_279.aux_eq_lem_16328, mul_add, Finset.sum_add_distrib]
  ring
theorem sum_eq_lem_880 {U : ι → A.M.Sub Unit} (h : ∀ j, A.AuxNs457 (U j)) :
    d.logSumDef_23 ν (aux_sym_10033.aux_sym_3244 U) = ∑ j, d.logSumDef_23 ν (U j) := by
  simp only [logSumDef_23, d.sum_eq_lem_266 h, aux_sym_279.sum_eq_lem_389, Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
theorem integral_eq_lem_63 (h : A.AuxNs1526 y) : d.aux_sym_7532 ν y = -∫ a, d.logSumDef_23 ν (y.step a) := by
  have hb (ℓ : Nat.Primes) : Integrable fun a => A.aux_sym_7820 ℓ (y.step a) (ν.n ℓ) :=
    aux_sym_6440.integrable_lem_55 h.1 (A.aux_sym_7820 ℓ · (ν.n ℓ)) (aux_sym_279.aux_eq_zero_lem_1641 ℓ _) (aux_sym_279.aux_eq_zero_lem_800 ℓ (ν.aux_sym_10069 ℓ))
  simp only [aux_sym_7532, D, logSumDef_23, aux_sym_279.integral_eq_lem_46 _ h.1 (ν.aux_sym_10069 _)]
  rw [integral_add (d.integrable_lem_83 h) (integrable_finsetSum _ fun ℓ _ => (hb ℓ).const_mul _),
    integral_finsetSum _ fun ℓ _ => (hb ℓ).const_mul _]
  simp only [integral_const_mul]
  ring
theorem finset_sum_eq_lem_72 (h : A.AuxNs1526 y) {R : ℕ} (hy : aux_sym_10033.AuxNs2652 y R) :
    d.aux_sym_7532 ν y = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, d.logSumDef_23 ν (y.step i) := by
  rw [d.integral_eq_lem_63 ν h, (aux_iff_lem_984.2 hy).integral_lem_8 one_pos _ (d.aux_eq_zero_lem_23 ν) (d.aux_eq_zero_lem_1733 ν)
    (r := R) (by simp)]
  simp
theorem _root_.aux_sym_4249.aux_sym_279.finset_sum_eq_lem_53 (ℓ : Nat.Primes) {R : ℕ} (hy : aux_sym_10033.AuxNs2652 y R) (n : A.X ℓ)
    (hn : (A.pl ℓ).aux_sym_10069 n = 0) : (A.pl ℓ).b y n = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.aux_sym_7820 ℓ (y.step i) n := by
  have hm := aux_iff_lem_984.2 hy
  rw [aux_sym_279.integral_eq_lem_46 ℓ (hm.aux_lem_204 one_pos) hn,
    hm.integral_lem_8 one_pos (fun S => A.aux_sym_7820 ℓ S n) (aux_sym_279.aux_eq_zero_lem_1641 ℓ n) (aux_sym_279.aux_eq_zero_lem_800 ℓ hn) (r := R) (by simp)]
  simp
theorem log_le_lem_594 {C : ℝ} (hC : d.logDef_47 C) (hδ : 0 < δ) (hR : δ ≤ R) (aux_sym_10730 : A.AuxNs1526 y) (aux_sym_403 : A.AuxNs1526 z)
    (hy : AuxNs3783 y δ R) (hz : AuxNs3783 z δ R) :
    d.aux_sym_7532 ν (y ⊞₂ z) ≤ d.aux_sym_7532 ν y + d.aux_sym_7532 ν z + C * R * Real.log (2 * R / δ) := by
  have hb := hC y z δ R hδ hR aux_sym_10730 aux_sym_403 hy hz
  have hc := (d.log_lem_53 hδ aux_sym_10730 aux_sym_403 hy hz).sum_le_tsum ν.supp fun ℓ _ =>
    mul_nonneg (log_le_lem_856 ℓ) (aux_sym_279.aux_le_lem_7000 ℓ y z)
  have hl := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ ν.supp) => mul_le_mul_of_nonneg_left
    (d.aux_le_lem_4988 hδ aux_sym_10730 aux_sym_403 hy hz ℓ _ (ν.aux_sym_10069 ℓ)) (log_le_lem_856 ℓ)
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hl
  simp only [aux_sym_7532, logSumDef_11] at hb ⊢
  linarith
theorem _root_.aux_sym_4249.aux_sym_279.sum_eq_of_finset_lem_24 {u : ℤ} (hu : u ≠ 0) (y z : A.M.F) (s : Finset Nat.Primes)
    (hs : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ u → ℓ ∈ s) : A.aux_sym_5421 u y z = ∑ ℓ ∈ s, A.logNnrealDef ℓ u y z :=
  finsum_eq_sum_of_support_subset _ fun ℓ hℓ =>
    Classical.byContradiction fun hns => Function.mem_support.1 hℓ <| by
    rw [aux_sym_279.logNnrealDef, padicValInt.eq_zero_of_not_dvd fun hdvd => hns (hs ℓ hdvd), Nat.cast_zero,
      ((A.pl ℓ).dist_nnreal_eq_zero_lem z z).2.2.2.1, aux_sym_9762.aux_eq_zero_lem_492, mul_zero]
theorem _root_.aux_sym_4249.aux_sym_279.log_le_lem_790 {u : ℤ} (hu : u ≠ 0) (y z : A.M.F) :
    |A.aux_sym_5421 u y z| ≤ Real.log |(u : ℝ)| * (aux_sym_2804 z.aux_sym_2728 * aux_sym_2804 y.aux_sym_2728) := by
  classical
  set s : Finset Nat.Primes := u.natAbs.primeFactors.subtype Nat.Prime
  have hs : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ u → ℓ ∈ s := fun ℓ hℓ =>
    Finset.mem_subtype.2 (Nat.mem_primeFactors.2 ⟨ℓ.2, Int.natCast_dvd.1 hℓ, Int.natAbs_ne_zero.2 hu⟩)
  set f : Nat.Primes → ℝ := fun ℓ => Real.log ℓ * (padicValInt ℓ u : ℝ)
  have hsum : ∑ ℓ ∈ s, f ℓ = Real.log |(u : ℝ)| := by
    refine (hasSum_sum_of_ne_finset_zero fun ℓ hℓ => ?_).unique (log_lem u)
    simp [f, padicValInt.eq_zero_of_not_dvd fun h => hℓ (hs ℓ h)]
  have hloc : ∀ ℓ : Nat.Primes, |A.logNnrealDef ℓ u y z| ≤ f ℓ * (aux_sym_2804 z.aux_sym_2728 * aux_sym_2804 y.aux_sym_2728) := fun ℓ => by
    have h_step_45986 := ((A.pl ℓ).dist_nnreal_eq_zero_lem z z).2.2.1 (padicValInt ℓ u) 0
    simp only [((A.pl ℓ).dist_nnreal_eq_zero_lem z z).2.2.2.1] at h_step_45986
    have hb := (A.pl ℓ).dist_le_lem_175 y ((A.pl ℓ).aux_sym_344 ((padicValInt ℓ u : ℝ≥0) • z))
    rw [h_step_45986, NNReal.coe_zero, sub_zero, NNReal.abs_eq, NNReal.coe_natCast] at hb
    rw [aux_sym_279.logNnrealDef, abs_mul, abs_of_nonneg (log_le_lem_856 ℓ)]
    exact (mul_le_mul_of_nonneg_left hb (log_le_lem_856 ℓ)).trans_eq (by ring)
  rw [aux_sym_279.sum_eq_of_finset_lem_24 hu y z s hs, ← hsum, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ => hloc ℓ)

end AuxNs273
end aux_sym_4249
