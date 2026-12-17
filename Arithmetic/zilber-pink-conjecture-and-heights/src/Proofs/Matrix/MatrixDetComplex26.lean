import Mathlib
import Proofs.Derivation.DerivationMvpolyMatrix46
import Proofs.LinearMap.LinearMapComplexAnalytic2
import Proofs.MvPolynomial.MvpolyMatrixDet53
import Proofs.MvPolynomial.MvpolyMatrixDet14
import Proofs.Scheme.SchemeMvpolyMatrixDefs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_2662.GL.MatrixDetNs57

noncomputable section

open Filter Topology aux_sym_2662.F aux_sym_2662.GL

def aux_sym_7990 (ε : ℝ) : ℝ := 1 / (ε * Real.log 2) + 1

theorem aux_le_lem_9476 (ε : ℝ) (hε : 0 < ε) : 1 ≤ aux_sym_7990 ε := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have : 0 < 1 / (ε * Real.log 2) := one_div_pos.mpr (mul_pos hε hL)
  unfold aux_sym_7990
  linarith

theorem aux_le_lem_10391 (ε : ℝ) (hε : 0 < ε) (p : ℕ) (hp : 2 ≤ p) (k : ℕ) :
    ((k : ℝ) + 1) ≤ aux_sym_7990 ε * ((p : ℝ) ^ ε) ^ k := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_step_25659 : 0 < ε * Real.log 2 := mul_pos hε hL
  have h2 : (2 : ℝ) ^ ε ≤ (p : ℝ) ^ ε :=
    Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp) hε.le
  have h3 : 1 + ε * Real.log 2 ≤ (2 : ℝ) ^ ε := by
    have e : Real.log 2 * ε = ε * Real.log 2 := mul_comm _ _
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), e]
    linarith [Real.add_one_le_exp (ε * Real.log 2)]
  have h4 : (1 + ε * Real.log 2) ^ k ≤ ((p : ℝ) ^ ε) ^ k :=
    pow_le_pow_left₀ (by linarith) (h3.trans h2) k
  have h5 : 1 + (k : ℝ) * (ε * Real.log 2) ≤ (1 + ε * Real.log 2) ^ k :=
    one_add_mul_le_pow (by linarith) k
  have aux_sym_10106 : (1 / (ε * Real.log 2)) * ((k : ℝ) * (ε * Real.log 2)) = k := by
    field_simp
  have hB : 0 ≤ aux_sym_7990 ε := (zero_le_one.trans (aux_le_lem_9476 ε hε))
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h7 : 0 ≤ (k : ℝ) * (ε * Real.log 2) := mul_nonneg hk h_step_25659.le
  have h_step_21241 : 0 < 1 / (ε * Real.log 2) := one_div_pos.mpr h_step_25659
  calc ((k : ℝ) + 1) ≤ aux_sym_7990 ε * (1 + (k : ℝ) * (ε * Real.log 2)) := by
        have e : aux_sym_7990 ε * (1 + (k : ℝ) * (ε * Real.log 2)) =
            1 / (ε * Real.log 2) + (1 / (ε * Real.log 2)) * ((k : ℝ) * (ε * Real.log 2)) + 1 +
              (k : ℝ) * (ε * Real.log 2) := by
          unfold aux_sym_7990; ring
        rw [e, aux_sym_10106]
        linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (h5.trans h4) hB

theorem aux_le_lem_4803 (ε : ℝ) (hε : 0 < ε) (M : ℕ) (hM : ∀ p : ℕ, M ≤ p → 2 ≤ (p : ℝ) ^ ε)
    (p : ℕ) (hp : 2 ≤ p) (k : ℕ) :
    ((k : ℝ) + 1) ≤ (if p < M then aux_sym_7990 ε else 1) * ((p : ℝ) ^ ε) ^ k := by
  split_ifs with h
  · exact aux_le_lem_10391 ε hε p hp k
  · rw [one_mul]
    have h1 : ((k : ℝ) + 1) ≤ (2 : ℝ) ^ k := by
      have : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
      exact_mod_cast this
    exact h1.trans (pow_le_pow_left₀ (by norm_num) (hM p (not_lt.mp h)) k)

theorem aux_le_lem_4521 (ε : ℝ) (hε : 0 < ε) :
    ∀ p : ℕ, ⌈(2 : ℝ) ^ (1 / ε)⌉₊ ≤ p → 2 ≤ (p : ℝ) ^ ε := by
  intro p hp
  have h1 : (2 : ℝ) ^ (1 / ε) ≤ p := (Nat.le_ceil _).trans (by exact_mod_cast hp)
  have h2 : ((2 : ℝ) ^ (1 / ε)) ^ ε ≤ (p : ℝ) ^ ε :=
    Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) h1 hε.le
  rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one] at h2
  exact h2

theorem aux_lem_6662 : aux_sym_2662.GL.auxDef_12234 := by
  intro ε hε
  refine ⟨aux_sym_7990 ε ^ ⌈(2 : ℝ) ^ (1 / ε)⌉₊, fun N hN => ?_⟩
  have hM := aux_le_lem_4521 ε hε
  have aux_sym_6804 : N ≠ 0 := by omega
  have aux_sym_8200 : ∏ p ∈ N.primeFactors, p ^ (N.factorization p) = N := by
    have h := Nat.prod_factorization_pow_eq_self aux_sym_6804
    rw [Nat.prod_factorization_eq_prod_primeFactors] at h
    exact h
  have aux_sym_3331 : (N : ℝ) ^ ε = ∏ p ∈ N.primeFactors, (((p : ℝ) ^ ε) ^ (N.factorization p)) := by
    have e : (N : ℝ) = ∏ p ∈ N.primeFactors, ((p : ℝ) ^ (N.factorization p)) := by
      exact_mod_cast aux_sym_8200.symm
    rw [e, ← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg p), ← Real.rpow_mul_natCast (Nat.cast_nonneg p)]
    congr 1
    ring
  rw [Nat.card_divisors aux_sym_6804, aux_sym_3331]
  push_cast
  calc ∏ p ∈ N.primeFactors, ((N.factorization p : ℝ) + 1)
      ≤ ∏ p ∈ N.primeFactors,
          ((if p < ⌈(2 : ℝ) ^ (1 / ε)⌉₊ then aux_sym_7990 ε else 1) * ((p : ℝ) ^ ε) ^ (N.factorization p)) :=
        Finset.prod_le_prod₀ (fun p _ => by positivity)
          (fun p hp => aux_le_lem_4803 ε hε _ hM p (Nat.prime_of_mem_primeFactors hp).two_le _)
    _ = (∏ p ∈ N.primeFactors, (if p < ⌈(2 : ℝ) ^ (1 / ε)⌉₊ then aux_sym_7990 ε else 1)) *
          ∏ p ∈ N.primeFactors, ((p : ℝ) ^ ε) ^ (N.factorization p) := Finset.prod_mul_distrib
    _ ≤ aux_sym_7990 ε ^ ⌈(2 : ℝ) ^ (1 / ε)⌉₊ * ∏ p ∈ N.primeFactors, ((p : ℝ) ^ ε) ^ (N.factorization p) := by
        apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun p _ => by positivity)
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        apply pow_le_pow_right₀ (aux_le_lem_9476 ε hε)
        calc (N.primeFactors.filter (fun p => p < ⌈(2 : ℝ) ^ (1 / ε)⌉₊)).card
            ≤ (Finset.range ⌈(2 : ℝ) ^ (1 / ε)⌉₊).card := by
              apply Finset.card_le_card
              intro p hp
              rw [Finset.mem_filter] at hp
              exact Finset.mem_range.mpr hp.2
          _ = ⌈(2 : ℝ) ^ (1 / ε)⌉₊ := Finset.card_range _

open Classical in
def finsetDef_431 (D : AuxStruct249) (T : ℕ → ℝ) (S : AuxNs274 D.n 0) (Ti : Finset (Fin D.n)) : AuxNs274 D.n 0 :=
  fun m => (S m).filter (fun x => ∀ i ∈ aux_sym_8380 D, (3 * T m ^ 2 < (x.1 i).im ↔ i ∈ Ti))

open Classical in
theorem aux_lem_17992 : aux_sym_2662.GL.auxDef_12186 := by
  intro hP D T N S g h_step_23329 h_step_44604 aux_sym_9862
  obtain ⟨Ti, S', hsub, h_step_34892, hF⟩ := hP (X D.n 0) T h_step_23329.1 S (Finset (Fin D.n))
    (fun Ti => finsetDef_431 D T S Ti) aux_sym_9862
    (Filter.Eventually.of_forall fun m x hx =>
      ⟨(aux_sym_8380 D).filter (fun i => 3 * T m ^ 2 < (x.1 i).im),
        Finset.mem_filter.mpr ⟨hx, fun i hi =>
          ⟨fun h => Finset.mem_filter.mpr ⟨hi, h⟩, fun h => (Finset.mem_filter.mp h).2⟩⟩⟩)
  refine ⟨S', Ti ∩ aux_sym_8380 D, hsub, h_step_34892, Finset.inter_subset_right,
    Filter.Eventually.of_forall fun m x hx i hi => ?_⟩
  have h0 : x ∈ finsetDef_431 D T S Ti m := hF m hx
  have h := (Finset.mem_filter.mp h0).2 i hi
  rw [h, Finset.mem_inter]
  exact ⟨fun h' => ⟨h', hi⟩, fun h' => h'.1⟩

theorem aux_eq_lem_14849 {n : ℕ} (g : matrixDef_255 n) (i : Fin n) (r s : Fin 2) :
    toR g i r s = ((g i r s : ℤ) : ℝ) := rfl

theorem det_eq_lem_74 {n : ℕ} (g : matrixDef_255 n) (i : Fin n) : (toR g i).det = (((g i).det : ℤ) : ℝ) := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two, aux_eq_lem_14849, aux_eq_lem_14849, aux_eq_lem_14849, aux_eq_lem_14849]
  push_cast
  ring

theorem eq_of_complex_lem_441 {a b c d : ℝ} {z z' : ℂ}
    (h : (a : ℂ) * z' + (b : ℂ) = z * ((c : ℂ) * z' + (d : ℂ))) :
    z.im * ((c * z'.re + d) ^ 2 + (c * z'.im) ^ 2) = (a * d - b * c) * z'.im := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
    Complex.mul_im] at h1 h2
  linear_combination (c * z'.im) * h1 - (c * z'.re + d) * h2

theorem le_of_complex_norm_lem_15 {z : ℂ} (h1 : |z.re| ≤ 1 / 2) (h2 : 1 ≤ ‖z‖) (h3 : 0 < z.im) : 4 / 5 ≤ z.im := by
  have e : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by rw [Complex.sq_norm, Complex.normSq_apply]
  have hn : 1 ≤ ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hr : z.re * z.re ≤ 1 / 4 := by
    have h0 := abs_nonneg z.re
    have e2 : |z.re| * |z.re| = z.re * z.re := abs_mul_abs_self z.re
    nlinarith
  nlinarith

theorem aux_le_lem_104 {a b c d T : ℝ} (ha : |a| ≤ T) (hb : |b| ≤ T) (hc : |c| ≤ T) (hd : |d| ≤ T) :
    a * d - b * c ≤ 2 * T ^ 2 := by
  have hT : 0 ≤ T := (abs_nonneg a).trans ha
  have h1 : a * d ≤ T * T :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul ha hd (abs_nonneg _) hT)
  have h2 : -(b * c) ≤ T * T :=
    (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul hb hc (abs_nonneg _) hT)
  nlinarith

theorem aux_eq_zero_lem_861 (k : ℤ) : (k : ℝ) = 0 ∨ 1 ≤ (k : ℝ) ^ 2 := by
  rcases eq_or_ne k 0 with h | h
  · left
    simp [h]
  · right
    have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs h
    have h2 : (1 : ℤ) ≤ k ^ 2 := by nlinarith [sq_abs k, abs_nonneg k]
    exact_mod_cast h2

theorem eq_zero_of_complex_norm_lem_7 {a b c d T : ℝ} {z z' : ℂ} (hT : 1 ≤ T) (ha : |a| ≤ T) (hb : |b| ≤ T)
    (hc : |c| ≤ T) (hd : |d| ≤ T) (hci : c = 0 ∨ 1 ≤ c ^ 2) (aux_sym_10234 : |z.re| ≤ 1 / 2)
    (hz2 : 1 ≤ ‖z‖) (hz3 : 0 < z.im) (hz' : 3 * T ^ 2 < z'.im)
    (h : (a : ℂ) * z' + (b : ℂ) = z * ((c : ℂ) * z' + (d : ℂ))) : c = 0 := by
  rcases hci with h0 | h1
  · exact h0
  exfalso
  have hk := eq_of_complex_lem_441 h
  have hy := le_of_complex_norm_lem_15 aux_sym_10234 hz2 hz3
  have hΔ := aux_le_lem_104 ha hb hc hd
  have aux_sym_10464 : 1 ≤ T ^ 2 := by nlinarith
  have h_step_44101 : 0 < z'.im := by linarith
  have aux_sym_6589 : z'.im ^ 2 ≤ (c * z'.im) ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg z'.im]
  have h3 : z.im * z'.im ^ 2 ≤ 2 * T ^ 2 * z'.im := by
    have h4 : z.im * z'.im ^ 2 ≤ z.im * ((c * z'.re + d) ^ 2 + (c * z'.im) ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (c * z'.re + d)]) hz3.le
    rw [hk] at h4
    exact h4.trans (mul_le_mul_of_nonneg_right hΔ h_step_44101.le)
  have h4 : z.im * z'.im ≤ 2 * T ^ 2 := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hy h_step_44101.le]

theorem le_of_complex_lem_72 {a b c d T : ℝ} {z : ℂ} (hT : 1 ≤ T) (ha : |a| ≤ T) (hb : |b| ≤ T)
    (hc : |c| ≤ T) (hd : |d| ≤ T) (hc1 : 1 ≤ c ^ 2) (hz3 : 0 < z.im)
    (h : (a : ℂ) * z + (b : ℂ) = z * ((c : ℂ) * z + (d : ℂ))) : z.im ≤ 3 * T ^ 2 := by
  have hk := eq_of_complex_lem_441 h
  have hΔ := aux_le_lem_104 ha hb hc hd
  rw [mul_comm (a * d - b * c)] at hk
  have h1 : (c * z.re + d) ^ 2 + (c * z.im) ^ 2 = a * d - b * c := mul_left_cancel₀ hz3.ne' hk
  have h2 : z.im ^ 2 ≤ (c * z.im) ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg z.im]
  have h3 : z.im ^ 2 ≤ 2 * T ^ 2 := by nlinarith [sq_nonneg (c * z.re + d)]
  have aux_sym_10464 : 1 ≤ T ^ 2 := by nlinarith
  nlinarith

theorem norm_le_of_complex_lem_66 {a b c d T : ℝ} {z z' : ℂ} (hT : 3 ≤ T) (ha : |a| ≤ T) (hb : |b| ≤ T)
    (hc : |c| ≤ T) (hd : |d| ≤ T) (hci : c = 0 ∨ 1 ≤ c ^ 2) (hdi : d = 0 ∨ 1 ≤ d ^ 2)
    (aux_sym_6395 : 0 < a * d - b * c) (aux_sym_10234 : |z.re| ≤ 1 / 2) (hz3 : 0 < z.im) (h_step_35450 : 4 / 5 ≤ z'.im)
    (hz' : z'.im ≤ 3 * T ^ 2)
    (h : (a : ℂ) * z' + (b : ℂ) = z * ((c : ℂ) * z' + (d : ℂ))) : ‖z‖ ≤ T ^ 6 := by
  have hk := eq_of_complex_lem_441 h
  have hΔ := aux_le_lem_104 ha hb hc hd
  have aux_sym_10464 : 1 ≤ T ^ 2 := by nlinarith
  have hy : z.im ≤ 6 * T ^ 4 := by
    rcases hci with h0 | h1
    · subst h0
      have aux_sym_1538 : 1 ≤ d ^ 2 := by
        rcases hdi with h' | h'
        · subst h'
          simp at aux_sym_6395
        · exact h'
      have e : z.im * d ^ 2 = (a * d - b * 0) * z'.im := by rw [← hk]; ring
      have ha' : z.im ≤ z.im * d ^ 2 := by nlinarith
      have hb' : (a * d - b * 0) * z'.im ≤ 2 * T ^ 2 * z'.im :=
        mul_le_mul_of_nonneg_right hΔ (by linarith)
      have hc' : 2 * T ^ 2 * z'.im ≤ 2 * T ^ 2 * (3 * T ^ 2) :=
        mul_le_mul_of_nonneg_left hz' (by positivity)
      nlinarith
    · have h_step_44101 : 0 < z'.im := by linarith
      have aux_sym_6589 : z'.im ^ 2 ≤ (c * z'.im) ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg z'.im]
      have h3 : z.im * z'.im ^ 2 ≤    2 * T ^ 2 * z'.im := by
        have h4 : z.im * z'.im ^ 2    ≤ z.im * ((c * z'.re + d) ^ 2 + (c * z'.im) ^ 2) :=
          mul_le_mul_of_nonneg_left   (by nlinarith [sq_nonneg (c * z'.re + d)]) hz3.le
        rw [hk] at h4
        exact h4.trans (mul_le_mul_of_nonneg_right hΔ h_step_44101.le)
      have h4 : z.im * z'.im ≤ 2 *    T ^ 2 := by
        by_contra hcon
        rw [not_le] at hcon
        nlinarith
      have h5 : z.im * (4 / 5) ≤ z.im * z'.im := mul_le_mul_of_nonneg_left h_step_35450 hz3.le
      nlinarith
  have aux_sym_2708 : 1 ≤ T ^ 4 := by nlinarith
  have aux_sym_10106 : 9 * T ^ 4 ≤ T ^ 6 := by
    have e : T ^ 6 = T ^ 2 * T ^ 4 := by ring
    rw [e]
    have h_step_5649 : 9 ≤ T ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h_step_5649 (by positivity : (0 : ℝ) ≤ T ^ 4)]
  calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    _ ≤ 1 / 2 + 6 * T ^ 4 := by rw [abs_of_pos hz3]; linarith
    _ ≤ T ^ 6 := by linarith

theorem aux_lem_25920 : aux_sym_2662.GL.auxDef_6006 := by
  intro D T N S g Ti h_step_23329 h_step_46734 hTi h_step_23016
  filter_upwards [h_step_46734, h_step_23016, h_step_23329.1.eventually_ge_atTop 3] with m hR hO h3 x hx i
  obtain ⟨⟨hb, aux_sym_6395, aux_sym_5944⟩, -⟩ := hR x hx
  have aux_sym_9572 : (1 : ℝ) ≤ T m := by linarith
  obtain ⟨aux_sym_8919, hnm, aux_sym_6739, aux_sym_4142, heq, -⟩ := aux_sym_5944.2 i
  obtain ⟨h_step_2675, hnm', h_step_48710, -, heq', h_step_49739⟩ := aux_sym_5944.2 (D.a i)
  have aux_sym_4440 : ∀ j r s, |toR (g m x) j r s| ≤ T m := by
    intro j r s
    rw [aux_eq_lem_14849]
    exact hb j r s
  have ci : ∀ j r s, toR (g m x) j r s = 0 ∨ 1 ≤ (toR (g m x) j r s) ^ 2 :=
    fun j r s => aux_eq_zero_lem_861 _
  rw [Matrix.det_fin_two] at aux_sym_4142
  constructor
  · intro hj
    have hj0 := hTi hj
    have h_step_34892 : 3 * T m ^ 2 < (x.1 (D.a i)).im := (hO x hx (D.a i) hj0).mpr hj
    have hc0 : toR (g m x) i 1 0 = 0 :=
      eq_zero_of_complex_norm_lem_7 aux_sym_9572 (aux_sym_4440 i 0 0) (aux_sym_4440 i 0 1) (aux_sym_4440 i 1 0) (aux_sym_4440 i 1 1) (ci i 1 0) aux_sym_8919 hnm aux_sym_6739 h_step_34892 heq
    have h_step_39290 : g m x i 1 0 = 0 := by
      rw [aux_eq_lem_14849] at hc0
      exact_mod_cast hc0
    refine ⟨h_step_39290, ?_⟩
    have hd := aux_sym_6395 i
    rw [Matrix.det_fin_two, h_step_39290, mul_zero, sub_zero] at hd
    exact hd
  · intro hj
    have hle : (x.1 (D.a i)).im ≤ 3 * T m ^ 2 := by
      by_cases hj0 : D.a i ∈ aux_sym_8380 D
      · exact not_lt.mp (fun h => hj ((hO x hx (D.a i) hj0).mp h))
      · have aux_sym_10051 : D.a i ∈ D.aux_sym_1951 := by
          by_contra hn
          exact hj0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, D.aux_sym_9233 i, hn⟩)
        obtain ⟨aux_sym_9233, hc⟩ := h_step_49739 aux_sym_10051
        rw [aux_sym_9233] at heq'
        have hc1 : 1 ≤ (toR (g m x) (D.a i) 1 0) ^ 2 := (ci _ 1 0).resolve_left hc
        exact le_of_complex_lem_72 aux_sym_9572 (aux_sym_4440 _ 0 0) (aux_sym_4440 _ 0 1) (aux_sym_4440 _ 1 0) (aux_sym_4440 _ 1 1) hc1 h_step_48710 heq'
    exact norm_le_of_complex_lem_66 h3 (aux_sym_4440 i 0 0) (aux_sym_4440 i 0 1) (aux_sym_4440 i 1 0) (aux_sym_4440 i 1 1) (ci i 1 0) (ci i 1 1)
      aux_sym_4142 aux_sym_8919 aux_sym_6739 (le_of_complex_norm_lem_15 h_step_2675 hnm' h_step_48710) hle heq

def aux_sym_7877 (N : ℕ) : Finset ℤ :=
  N.divisors.image (fun d : ℕ => (d : ℤ)) ∪ N.divisors.image (fun d : ℕ => -(d : ℤ))

theorem card_le_lem_129 (N : ℕ) : (aux_sym_7877 N).card ≤ 2 * N.divisors.card := by
  unfold aux_sym_7877
  calc _ ≤ (N.divisors.image (fun d : ℕ => (d : ℤ))).card +
        (N.divisors.image (fun d : ℕ => -(d : ℤ))).card := Finset.card_union_le _ _
    _ ≤ N.divisors.card + N.divisors.card := add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * N.divisors.card := by ring

theorem aux_mem_lem_2055 {N : ℕ} (hN : N ≠ 0) {a b : ℤ} (h : a * b = (N : ℤ)) : a ∈ aux_sym_7877 N := by
  have hd : a.natAbs ∈ N.divisors := by
    rw [Nat.mem_divisors]
    refine ⟨?_, hN⟩
    have h1 : a ∣ (N : ℤ) := ⟨b, h.symm⟩
    have h2 := Int.natAbs_dvd_natAbs.mpr h1
    simpa using h2
  unfold aux_sym_7877
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  rcases Int.natAbs_eq a with e | e
  · exact Or.inl ⟨a.natAbs, hd, e.symm⟩
  · exact Or.inr ⟨a.natAbs, hd, e.symm⟩

def AuxNs217 (N : ℕ) : Finset (ℤ × ℤ) := (aux_sym_7877 N).image (fun a => (a, (N : ℤ) / a))

theorem card_le_lem_220 (N : ℕ) : (AuxNs217 N).card ≤ 2 * N.divisors.card :=
  Finset.card_image_le.trans (card_le_lem_129 N)

theorem aux_mem_lem_488 {N : ℕ} (hN : N ≠ 0) {a b : ℤ} (h : a * b = (N : ℤ)) : (a, b) ∈ AuxNs217 N := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [zero_mul] at h
    exact hN (by exact_mod_cast h.symm)
  refine Finset.mem_image.mpr ⟨a, aux_mem_lem_2055 hN h, ?_⟩
  rw [Int.eq_ediv_of_mul_eq_right ha h]

theorem aux_le_lem_1814 {n : ℕ} (aux_sym_2464 η ε C' : ℝ) (hT : 2 ≤ aux_sym_2464) (h_step_15580 : ε * n ≤ η / 8) (hε : 0 ≤ ε)
    (hC' : 1 ≤ C') (h_step_21241 : (2 * C') ^ n ≤ aux_sym_2464 ^ (η / 8)) (aux_sym_4774 : Fin n → ℕ)
    (h_step_41110 : ∀ i, (aux_sym_4774 i : ℝ) ≤ 2 * aux_sym_2464 ^ 2)
    (hτ : ∀ i, ((aux_sym_4774 i).divisors.card : ℝ) ≤ C' * (aux_sym_4774 i : ℝ) ^ ε) (I : Finset (Fin n)) :
    ((Fintype.piFinset (fun i => if i ∈ I then AuxNs217 (aux_sym_4774 i) else {((0 : ℤ), (0 : ℤ))})).card : ℝ)
      ≤ aux_sym_2464 ^ (η / 2) := by
  rw [Fintype.card_piFinset, Nat.cast_prod]
  have aux_sym_4786 : (0 : ℝ) ≤ aux_sym_2464 := by linarith
  have h_step_39840 : 1 ≤ aux_sym_2464 ^ (3 * ε) := Real.one_le_rpow (by linarith) (by linarith)
  have hfac : ∀ i, (((if i ∈ I then AuxNs217 (aux_sym_4774 i) else {((0 : ℤ), (0 : ℤ))}).card : ℕ) : ℝ)
      ≤ 2 * C' * aux_sym_2464 ^ (3 * ε) := by
    intro i
    split_ifs with hi
    · have h1 : (aux_sym_4774 i : ℝ) ≤ aux_sym_2464 ^ 3 := by
        nlinarith [h_step_41110 i, sq_nonneg aux_sym_2464, mul_nonneg (sq_nonneg aux_sym_2464) (sub_nonneg.2 hT)]
      have h2 : (aux_sym_4774 i : ℝ) ^ ε ≤ (aux_sym_2464 ^ 3) ^ ε := Real.rpow_le_rpow (Nat.cast_nonneg _) h1 hε
      have h3 : (aux_sym_2464 ^ 3 : ℝ) ^ ε = aux_sym_2464 ^ (3 * ε) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786]
        norm_num
      have h4 : C' * (aux_sym_4774 i : ℝ) ^ ε ≤ C' * aux_sym_2464 ^ (3 * ε) :=
        mul_le_mul_of_nonneg_left (h2.trans_eq h3) (by linarith)
      have h5 : ((AuxNs217 (aux_sym_4774 i)).card : ℝ) ≤ 2 * ((aux_sym_4774 i).divisors.card : ℝ) := by
        exact_mod_cast card_le_lem_220 (aux_sym_4774 i)
      linarith [hτ i]
    · rw [Finset.card_singleton, Nat.cast_one]
      nlinarith
  calc ∏ i, (((if i ∈ I then AuxNs217 (aux_sym_4774 i) else {((0 : ℤ), (0 : ℤ))}).card : ℕ) : ℝ)
      ≤ ∏ _i : Fin n, (2 * C' * aux_sym_2464 ^ (3 * ε)) :=
        Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => hfac i)
    _ = (2 * C' * aux_sym_2464 ^ (3 * ε)) ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = (2 * C') ^ n * aux_sym_2464 ^ (3 * ε * n) := by rw [mul_pow, ← Real.rpow_mul_natCast aux_sym_4786]
    _ ≤ aux_sym_2464 ^ (η / 8) * aux_sym_2464 ^ (3 * η / 8) := by
        apply mul_le_mul h_step_21241 (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
          (Real.rpow_nonneg aux_sym_4786 _) (Real.rpow_nonneg aux_sym_4786 _)
    _ = aux_sym_2464 ^ (η / 2) := by
        rw [← Real.rpow_add (by linarith)]
        congr 1
        ring

open Classical in
theorem aux_lem_19246 : aux_sym_2662.GL.finsetDef_319 := by
  intro h_step_50728 hPc h_step_1478 D T N S g I h_step_23329 h_step_46734 aux_sym_9862 hI
  obtain ⟨η, hη, hcard⟩ := aux_sym_9862
  have hε : 0 < η / (8 * ((D.n : ℝ) + 1)) := by positivity
  obtain ⟨C, hC⟩ := h_step_1478 _ hε
  have h_step_15580 : η / (8 * ((D.n : ℝ) + 1)) * D.n ≤ η / 8 := by
    have e : η / (8 * ((D.n : ℝ) + 1)) * ((D.n : ℝ) + 1) = η / 8 := by
      rw [← div_div, div_mul_cancel₀ _ (by positivity : ((D.n : ℝ) + 1) ≠ 0)]
    have h1 : η / (8 * ((D.n : ℝ) + 1)) * D.n ≤ η / (8 * ((D.n : ℝ) + 1)) * ((D.n : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hε.le
    linarith
  have aux_sym_9197 : (1 : ℝ) ≤ max C 1 := le_max_right _ _
  let φ : ℕ → X D.n 0 → Fin D.n → ℤ × ℤ :=
    fun m x i => if i ∈ I then (g m x i 0 0, g m x i 1 1) else (0, 0)
  let aux_sym_5928 : ℕ → Finset (Finset (X D.n 0)) :=
    fun m => ((S m).image (φ m)).image (fun v => (S m).filter (fun x => φ m x = v))
  have hcov : ∀ᶠ m in aux_sym_10496, ((aux_sym_5928 m).card : ℝ) ≤ T m ^ (η / 2) ∧
      ∀ x ∈ S m, ∃ B ∈ aux_sym_5928 m, x ∈ B := by
    have aux_sym_10464 := h_step_23329.1.eventually_ge_atTop 2
    have h_step_1213 := ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < η / 8)).comp h_step_23329.1).eventually_ge_atTop
      ((2 * max C 1) ^ D.n)
    filter_upwards [h_step_46734, hI, aux_sym_10464, h_step_1213] with m hR hIm h2 h_step_48699
    refine ⟨?_, fun x hx => ⟨(S m).filter (fun y => φ m y = φ m x),
      Finset.mem_image.mpr ⟨φ m x, Finset.mem_image_of_mem _ hx, rfl⟩,
      Finset.mem_filter.mpr ⟨hx, rfl⟩⟩⟩
    by_cases aux_sym_8036 : (S m).Nonempty
    · obtain ⟨x0, hx0⟩ := aux_sym_8036
      obtain ⟨⟨aux_sym_989, h_step_5008, h_step_1054⟩, -⟩ := hR x0 hx0
      have h_step_7190 : ∀ i, N m i ≠ 0 := by
        intro i h0
        have hp := (h_step_1054.2 i).2.2.2.1
        rw [det_eq_lem_74, h_step_5008 i, h0] at hp
        simp at hp
      have h_step_41110 : ∀ i, (N m i : ℝ) ≤ 2 * T m ^ 2 := by
        intro i
        have e : (N m i : ℝ) = (g m x0 i 0 0 : ℝ) * (g m x0 i 1 1 : ℝ) -
            (g m x0 i 0 1 : ℝ) * (g m x0 i 1 0 : ℝ) := by
          have hd := h_step_5008 i
          rw [Matrix.det_fin_two] at hd
          exact_mod_cast hd.symm
        rw [e]
        exact aux_le_lem_104 (aux_sym_989 i 0 0) (aux_sym_989 i 0 1) (aux_sym_989 i 1 0) (aux_sym_989 i 1 1)
      have hτ : ∀ i, ((N m i).divisors.card : ℝ) ≤ max C 1 * (N m i : ℝ) ^ (η / (8 * ((D.n : ℝ) + 1))) := by
        intro i
        have h1 := hC (N m i) (Nat.one_le_iff_ne_zero.mpr (h_step_7190 i))
        have h3 : C * (N m i : ℝ) ^ (η / (8 * ((D.n : ℝ) + 1))) ≤
            max C 1 * (N m i : ℝ) ^ (η / (8 * ((D.n : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        linarith
      have hsub : (S m).image (φ m) ⊆
          Fintype.piFinset (fun i => if i ∈ I then AuxNs217 (N m i) else {((0 : ℤ), (0 : ℤ))}) := by
        intro v aux_sym_6589
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp aux_sym_6589
        rw [Fintype.mem_piFinset]
        intro i
        by_cases hi : i ∈ I
        · simp only [φ, if_pos hi]
          exact aux_mem_lem_488 (h_step_7190 i) (hIm x hx i hi).2
        · simp only [φ, if_neg hi]
          exact Finset.mem_singleton_self _
      have h_step_45713 := aux_le_lem_1814 (T m) η _ (max C 1) h2 h_step_15580 hε.le aux_sym_9197 h_step_48699 (N m) h_step_41110 hτ I
      have hc1 : (aux_sym_5928 m).card ≤ ((S m).image (φ m)).card := Finset.card_image_le
      have aux_sym_514 := Finset.card_le_card hsub
      have hc3 : ((aux_sym_5928 m).card : ℝ) ≤
          ((Fintype.piFinset (fun i => if i ∈ I then AuxNs217 (N m i) else {((0 : ℤ), (0 : ℤ))})).card : ℝ) := by
        exact_mod_cast hc1.trans aux_sym_514
      exact hc3.trans h_step_45713
    · have hS0 : S m = ∅ := Finset.not_nonempty_iff_eq_empty.mp aux_sym_8036
      have h_step_8070 : aux_sym_5928 m = ∅ := by simp [aux_sym_5928, hS0]
      rw [h_step_8070, Finset.card_empty, Nat.cast_zero]
      exact Real.rpow_nonneg (by linarith) _
  obtain ⟨S', hsub, h_step_34892, aux_sym_398⟩ := hPc (X D.n 0) T h_step_23329.1 S η hη hcard aux_sym_5928 hcov
  let aux_sym_4028 : ℕ → Fin D.n → ℤ × ℤ := fun m =>
    if h : ∃ v, S' m ⊆ (S m).filter (fun x => φ m x = v) then h.choose else fun _ => (0, 0)
  refine ⟨S', fun m i => (aux_sym_4028 m i).1, fun m i => (aux_sym_4028 m i).2, hsub, h_step_34892, ?_⟩
  filter_upwards [aux_sym_398] with m hm x hx i hi
  obtain ⟨B, hB, hSB⟩ := hm
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hB
  have hex : ∃ v, S' m ⊆ (S m).filter (fun x => φ m x = v) := ⟨v, hSB⟩
  have h_step_51869 : aux_sym_4028 m = hex.choose := by
    simp only [aux_sym_4028]
    rw [dif_pos hex]
  have hx' := (Finset.mem_filter.mp (hex.choose_spec hx)).2
  rw [← h_step_51869] at hx'
  have hxi := congrFun hx' i
  simp only [φ, if_pos hi] at hxi
  show g m x i 0 0 = (aux_sym_4028 m i).1 ∧ g m x i 1 1 = (aux_sym_4028 m i).2
  rw [← hxi]
  exact ⟨rfl, rfl⟩

end

end aux_sym_2662.GL.MatrixDetNs57
