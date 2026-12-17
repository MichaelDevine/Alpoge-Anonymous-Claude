import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Integration.IntegralGaloisNumberField3
import Proofs.NumberField.NumberFieldPlaceIdeal13
import Proofs.Galois.GaloisNumberFieldIdeal10
import Proofs.Galois.GaloisNumberFieldIdeal4
import Proofs.Galois.GaloisNumberFieldIdealEq13
import Proofs.Galois.GaloisNumberFieldFinrankLe11
import Proofs.Galois.GaloisNumberFieldIdealEq11
import Proofs.NumberField.NumberFieldLogFinsetLe3
import Proofs.Galois.GaloisNumberFieldFinrankLe16
import Proofs.NumberField.NumberFieldFinrankIdealLe18

namespace AuxNs288
namespace AuxNs4586

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

private theorem ideal_log_le_lem_9 (v : HeightOneSpectrum (𝓞 K)) :
    0 ≤ Real.log (Ideal.absNorm v.asIdeal) := Real.log_natCast_nonneg _

private theorem aux_sym_4864 (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  obtain ⟨p, f, hp, hf, he⟩ := aux_sym_193.ideal_prime_lt_lem v
  rw [he]
  exact le_trans hp.two_le (Nat.le_self_pow (by omega) p)

private theorem finset_sum_eq_zero_lem_8 {X : Type} [AddCommMonoid X] (a n : ℕ) (h : n < a)
    (f : ℕ → X) : ∑ k ∈ Finset.Icc 1 n, (if a ^ k = n then f k else 0) = 0 := by
  refine Finset.sum_eq_zero fun k hk => if_neg ?_
  have aux_sym_6640 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
  have : a ≤ a ^ k := Nat.le_self_pow aux_sym_6640 a
  omega

private theorem ideal_finset_eq_lem_5 {X : Type} [AddCommMonoid X] (n M : ℕ) (h_step_40366 : n ≤ M)
    (f : HeightOneSpectrum (𝓞 K) → ℕ → X) (s : Finset (HeightOneSpectrum (𝓞 K)))
    (hs : ∀ v : HeightOneSpectrum (𝓞 K), Ideal.absNorm v.asIdeal ≤ M → v ∈ s) :
    ∑ᶠ v : HeightOneSpectrum (𝓞 K), ∑ k ∈ Finset.Icc 1 n,
      (if Ideal.absNorm v.asIdeal ^ k = n then f v k else 0) =
    ∑ v ∈ s, ∑ k ∈ Finset.Icc 1 n, (if Ideal.absNorm v.asIdeal ^ k = n then f v k else 0) := by
  apply finsum_eq_sum_of_support_subset
  intro v aux_sym_6589
  rw [Function.mem_support] at aux_sym_6589
  by_contra hvs
  apply aux_sym_6589
  apply finset_sum_eq_zero_lem_8
  by_contra h
  exact hvs (hs v (by omega))

open scoped Classical in
private theorem ideal_log_eq_lem_11 (σ : Gal(L/K)) (n M : ℕ) (h_step_40366 : n ≤ M)
    (s : Finset (HeightOneSpectrum (𝓞 K)))
    (hs : ∀ v : HeightOneSpectrum (𝓞 K), Ideal.absNorm v.asIdeal ≤ M → v ∈ s) :
    idealLogFinsetDef_2 σ n = ∑ v ∈ s, ∑ k ∈ Finset.Icc 1 n, (if Ideal.absNorm v.asIdeal ^ k = n then
      (if ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ galoisNumberFieldIdealDef τ then Real.log (Ideal.absNorm v.asIdeal)
        else 0) else 0) := by
  unfold idealLogFinsetDef_2
  simp only [ite_and]
  exact ideal_finset_eq_lem_5 n M h_step_40366 _ s hs

open scoped Classical in
private theorem aux_lem_8007 (hr : galoisNumberFieldPlaceDef) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (v : HeightOneSpectrum (𝓞 K)) (n k : ℕ) (hk : 1 ≤ k) :
    (if Ideal.absNorm v.asIdeal ^ k = n then
        (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * aux_sym_2043 hr σ v k else 0).im = 0 ∧
    (Nat.card Gal(L/K) : ℝ) * (if Ideal.absNorm v.asIdeal ^ k = n then
      (if ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ galoisNumberFieldIdealDef τ then Real.log (Ideal.absNorm v.asIdeal)
        else 0) else 0) ≤
      (if Ideal.absNorm v.asIdeal ^ k = n then
        (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * aux_sym_2043 hr σ v k else 0).re ∧
    (if Ideal.absNorm v.asIdeal ^ k = n then
        (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * aux_sym_2043 hr σ v k else 0).re -
      (Nat.card Gal(L/K) : ℝ) * (if Ideal.absNorm v.asIdeal ^ k = n then
      (if ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ galoisNumberFieldIdealDef τ then Real.log (Ideal.absNorm v.asIdeal)
        else 0) else 0) ≤
      (if v ∈ idealDef_16 K L then (if Ideal.absNorm v.asIdeal ^ k = n then
        (Nat.card Gal(L/K) : ℝ) / 2 * Real.log (Ideal.absNorm v.asIdeal) else 0) else 0) := by
  have hl := ideal_log_le_lem_9 v
  by_cases aux_sym_6589 : v ∈ idealDef_16 K L
  · have hc : ¬ ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ galoisNumberFieldIdealDef τ :=
      fun ⟨τ, _, hτ⟩ => aux_lem_14440 aux_sym_6589 τ hτ
    obtain ⟨h1, h2, h3⟩ := card_eq_zero_lem_6 hr hab σ v hk aux_sym_6589
    rw [if_pos aux_sym_6589, if_neg hc]
    split_ifs with hn
    · rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, h1]
      refine ⟨by ring, by simpa using mul_nonneg hl h2, ?_⟩
      nlinarith [mul_le_mul_of_nonneg_left h3 hl]
    · simp
  · rw [complex_card_eq_lem_14 hr hab σ v hk aux_sym_6589, if_neg aux_sym_6589]
    split_ifs with hn hc
    · rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      simp only [Complex.natCast_re, Complex.natCast_im]
      refine ⟨by ring, by rw [mul_comm], by rw [mul_comm]; simp⟩
    · simp
    · simp

theorem aux_eq_zero_lem_842 (hr : galoisNumberFieldPlaceDef) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (n : ℕ) : (complex_sum_aux_2 hr σ n).im = 0 := by
  classical
  have hs : ∀ v : HeightOneSpectrum (𝓞 K), Ideal.absNorm v.asIdeal ≤ n →
      v ∈ (aux_sym_193.aux_sym_10192 (K := K) n).toFinset :=
    fun v aux_sym_6589 => (aux_sym_193.aux_sym_10192 (K := K) n).mem_toFinset.mpr aux_sym_6589
  rw [ideal_complex_eq_lem_5, ideal_finset_eq_lem_5 n n le_rfl
    (fun v k => (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * aux_sym_2043 hr σ v k) _ hs,
    Complex.im_sum]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [Complex.im_sum]
  refine Finset.sum_eq_zero fun k hk => ?_
  exact (aux_lem_8007 hr hab σ v n k (Finset.mem_Icc.mp hk).1).1

theorem card_le_lem_316 (hr : galoisNumberFieldPlaceDef) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (n : ℕ) :
    (Nat.card Gal(L/K) : ℝ) * idealLogFinsetDef_2 σ n ≤ (complex_sum_aux_2 hr σ n).re := by
  classical
  have hs : ∀ v : HeightOneSpectrum (𝓞 K), Ideal.absNorm v.asIdeal ≤ n →
      v ∈ (aux_sym_193.aux_sym_10192 (K := K) n).toFinset :=
    fun v aux_sym_6589 => (aux_sym_193.aux_sym_10192 (K := K) n).mem_toFinset.mpr aux_sym_6589
  rw [ideal_complex_eq_lem_5, ideal_finset_eq_lem_5 n n le_rfl
    (fun v k => (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * aux_sym_2043 hr σ v k) _ hs,
    ideal_log_eq_lem_11 σ n n le_rfl _ hs, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  exact (aux_lem_8007 hr hab σ v n k (Finset.mem_Icc.mp hk).1).2.1

theorem log_finset_le_lem_27 (hr : galoisNumberFieldPlaceDef) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (x : ℝ) (hx : 2 ≤ x) :
    ∑ n ∈ Finset.Iic ⌊x⌋₊, ((complex_sum_aux_2 hr σ n).re - (Nat.card Gal(L/K) : ℝ) * idealLogFinsetDef_2 σ n) ≤
      2 * numberFieldLogDef_3 L * Real.log x := by
  classical
  set N := ⌊x⌋₊ with h_step_50861
  set g : ℝ := (Nat.card Gal(L/K) : ℝ) with h_step_45057
  set R' := (aux_lem_6955 (K := K) (L := L)).toFinset with hR'
  set U := (aux_sym_193.aux_sym_10192 (K := K) N).toFinset ∪ R' with hU
  have hsU : ∀ v : HeightOneSpectrum (𝓞 K), Ideal.absNorm v.asIdeal ≤ N → v ∈ U :=
    fun v aux_sym_6589 => Finset.mem_union_left _ ((aux_sym_193.aux_sym_10192 (K := K) N).mem_toFinset.mpr aux_sym_6589)
  have aux_sym_5024 : ∀ n ∈ Finset.Iic N, (complex_sum_aux_2 hr σ n).re - g * idealLogFinsetDef_2 σ n ≤
      ∑ v ∈ U, ∑ k ∈ Finset.Icc 1 n, (if v ∈ idealDef_16 K L then
        (if Ideal.absNorm v.asIdeal ^ k = n then
          g / 2 * Real.log (Ideal.absNorm v.asIdeal) else 0) else 0) := by
    intro n hn
    have hnN : n ≤ N := Finset.mem_Iic.mp hn
    rw [ideal_complex_eq_lem_5, ideal_finset_eq_lem_5 n N hnN
      (fun v k => (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * aux_sym_2043 hr σ v k) _ hsU,
      ideal_log_eq_lem_11 σ n N hnN _ hsU, Finset.mul_sum, Complex.re_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [Finset.mul_sum, Complex.re_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun k hk => ?_
    exact (aux_lem_8007 hr hab σ v n k (Finset.mem_Icc.mp hk).1).2.2
  have h_step_27863 : U.filter (· ∈ idealDef_16 K L) = R' := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_union, Set.Finite.mem_toFinset, U, R']
    tauto
  have hg : 0 < g := by
    rw [h_step_45057]; exact_mod_cast Nat.card_pos
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hN2 : 2 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  have h_step_21100 : (N : ℝ) ≤ x := Nat.floor_le hx0
  have h_step_7190 : (0 : ℝ) < N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    linarith
  have h_step_8977 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have h_step_3806 : Real.log N ≤ Real.log x := Real.log_le_log h_step_7190 h_step_21100
  have hD : 0 ≤ numberFieldLogDef_3 L := le_of_number_field_lem_55 L
  have aux_sym_7560 : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hcard : (R'.card : ℝ) * Real.log 2 ≤ 2 / g * numberFieldLogDef_3 L := by
    calc (R'.card : ℝ) * Real.log 2 = ∑ v ∈ R', Real.log 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ R', Real.log (Ideal.absNorm v.asIdeal) := by
          refine Finset.sum_le_sum fun v _ => Real.log_le_log (by norm_num) ?_
          exact_mod_cast aux_sym_4864 v
      _ = ∑ᶠ v ∈ idealDef_16 K L, Real.log (Ideal.absNorm v.asIdeal) :=
          (finsum_mem_eq_finite_toFinset_sum _ aux_lem_6955).symm
      _ ≤ 2 / g * numberFieldLogDef_3 L := ideal_log_le_lem
  have h3 : (R'.card : ℝ) * Real.log 2 * g ≤ 2 * numberFieldLogDef_3 L := by
    have e : 2 / g * numberFieldLogDef_3 L * g = 2 * numberFieldLogDef_3 L := by field_simp
    calc (R'.card : ℝ) * Real.log 2 * g ≤ 2 / g * numberFieldLogDef_3 L * g :=
          mul_le_mul_of_nonneg_right hcard hg.le
      _ = 2 * numberFieldLogDef_3 L := e
  calc ∑ n ∈ Finset.Iic N, ((complex_sum_aux_2 hr σ n).re - g * idealLogFinsetDef_2 σ n)
      ≤ ∑ n ∈ Finset.Iic N, ∑ v ∈ U, ∑ k ∈ Finset.Icc 1 n, (if v ∈ idealDef_16 K L then
        (if Ideal.absNorm v.asIdeal ^ k = n then
          g / 2 * Real.log (Ideal.absNorm v.asIdeal) else 0) else 0) :=
        Finset.sum_le_sum aux_sym_5024
    _ = ∑ v ∈ U, ∑ n ∈ Finset.Iic N, ∑ k ∈ Finset.Icc 1 n, (if v ∈ idealDef_16 K L then
        (if Ideal.absNorm v.asIdeal ^ k = n then
          g / 2 * Real.log (Ideal.absNorm v.asIdeal) else 0) else 0) := Finset.sum_comm
    _ = ∑ v ∈ U, (if v ∈ idealDef_16 K L then g / 2 * ∑ n ∈ Finset.Iic N, ∑ k ∈ Finset.Icc 1 n,
        (if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0)
        else 0) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs with aux_sym_6589
        · simp only [Finset.mul_sum, mul_ite, mul_zero]
        · simp
    _ = ∑ v ∈ R', g / 2 * ∑ n ∈ Finset.Iic N, ∑ k ∈ Finset.Icc 1 n,
        (if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0) := by
        rw [← Finset.sum_filter, h_step_27863]
    _ ≤ ∑ v ∈ R', g / 2 * Real.log N := by
        refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact log_finset_le_lem_36 _ N (aux_sym_4864 v)
    _ = (R'.card : ℝ) * (g / 2 * Real.log N) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = (R'.card : ℝ) * g * Real.log N * (1 / 2) := by ring
    _ ≤ (R'.card : ℝ) * g * Real.log N * Real.log 2 :=
        mul_le_mul_of_nonneg_left aux_sym_7560 (by positivity)
    _ = ((R'.card : ℝ) * Real.log 2 * g) * Real.log N := by ring
    _ ≤ (2 * numberFieldLogDef_3 L) * Real.log N := mul_le_mul_of_nonneg_right h3 h_step_8977
    _ ≤ 2 * numberFieldLogDef_3 L * Real.log x := mul_le_mul_of_nonneg_left h_step_3806 (by positivity)

end

end AuxNs4586
end AuxNs288
