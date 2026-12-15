module
public import Proofs.ArtinGalois.ArtinGaloisNs2296MvpolyPolyAbs
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

noncomputable section

namespace Corollaries.ArtinGaloisNs2296

open Polynomial Finset

private def mvpolyPolySumDef_20 {n : ℕ} (e : ℕ) (s : Fin n →₀ ℕ) : ℕ :=
  ∑ i : Fin n, s i * (e + 1) ^ (i : ℕ)

private def IsMvpolyPolyLePred44 {n : ℕ} (e : ℕ) : MvPolynomial (Fin n) ℤ →ₐ[ℤ] ℤ[X] :=
  MvPolynomial.aeval fun i : Fin n => (X : ℤ[X]) ^ ((e + 1) ^ (i : ℕ))

private lemma polynomial_rings_lt_lem_244 {n e : ℕ} {s : Fin n →₀ ℕ} (h : ∀ i, s i ≤ e) :
    mvpolyPolySumDef_20 e s < (e + 1) ^ n := by
  let f : Fin n → Fin (e + 1) := fun i => ⟨s i, Nat.lt_succ_of_le (h i)⟩
  have hf := (finFunctionFinEquiv f).isLt
  rw [finFunctionFinEquiv_apply] at hf
  exact hf

private lemma polynomial_rings_eq_lem_2380 {n e : ℕ} {s t : Fin n →₀ ℕ} (hs : ∀ i, s i ≤ e)
    (ht : ∀ i, t i ≤ e) (hst : mvpolyPolySumDef_20 e s = mvpolyPolySumDef_20 e t) : s = t := by
  let f : Fin n → Fin (e + 1) := fun i => ⟨s i, Nat.lt_succ_of_le (hs i)⟩
  let g : Fin n → Fin (e + 1) := fun i => ⟨t i, Nat.lt_succ_of_le (ht i)⟩
  have hfg : finFunctionFinEquiv f = finFunctionFinEquiv g := by
    apply Fin.ext
    rw [finFunctionFinEquiv_apply, finFunctionFinEquiv_apply]
    exact hst
  have := finFunctionFinEquiv.injective hfg
  ext i
  exact congrArg Fin.val (congrFun this i)

private lemma polynomial_rings_le_of_mvpoly_poly_lem_160 {n e : ℕ} {P : MvPolynomial (Fin n) ℤ}
    (hP : P.totalDegree ≤ e) {s : Fin n →₀ ℕ} (hs : s ∈ P.support) (i : Fin n) : s i ≤ e :=
  calc s i ≤ ∑ j, s j := Finset.single_le_sum (fun j _ => Nat.zero_le (s j)) (mem_univ i)
    _ = s.sum fun _ m => m := (Finsupp.sum_fintype s (fun _ m => m) fun _ => rfl).symm
    _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hs
    _ ≤ e := hP

private lemma mvpoly_poly_eq_lem_2458 {n : ℕ} (e : ℕ) (s : Fin n →₀ ℕ) (c : ℤ) :
    IsMvpolyPolyLePred44 e (MvPolynomial.monomial s c) = C c * X ^ mvpolyPolySumDef_20 e s := by
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ i : Fin n, ((X : ℤ[X]) ^ ((e + 1) ^ (i : ℕ))) ^ (s i) =
      X ^ mvpolyPolySumDef_20 e s := by
    rw [mvpolyPolySumDef_20, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul, mul_comm]
  rw [IsMvpolyPolyLePred44, MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), mvpoly_poly_tot_deg_le_lem_206, Polynomial.algebraMap_eq]

private lemma supp_coeff_mem_of_mvpoly_poly_lem_68 {n : ℕ} (e : ℕ) (P : MvPolynomial (Fin n) ℤ) :
    IsMvpolyPolyLePred44 e P =
      ∑ s ∈ P.support, C (P.coeff s) * X ^ mvpolyPolySumDef_20 e s := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun s _ => mvpoly_poly_eq_lem_2458 e s (P.coeff s)

private lemma supp_coeff_mem_of_mvpoly_poly_lem_134 {n : ℕ} (e : ℕ) (P : MvPolynomial (Fin n) ℤ) (k : ℕ) :
    (IsMvpolyPolyLePred44 e P).coeff k =
      ∑ s ∈ P.support, if k = mvpolyPolySumDef_20 e s then P.coeff s else 0 := by
  rw [supp_coeff_mem_of_mvpoly_poly_lem_68, Polynomial.finsetSum_coeff]
  exact Finset.sum_congr rfl fun s _ => coeff_C_mul_X_pow _ _ _

private lemma coeff_eq_of_mvpoly_poly_lem_346 {n e : ℕ} {P : MvPolynomial (Fin n) ℤ}
    (hP : P.totalDegree ≤ e) {s : Fin n →₀ ℕ} (hs : s ∈ P.support) :
    (IsMvpolyPolyLePred44 e P).coeff (mvpolyPolySumDef_20 e s) = P.coeff s := by
  rw [supp_coeff_mem_of_mvpoly_poly_lem_134, Finset.sum_eq_single s]
  · exact ite_eq_left_iff.2 fun h => absurd rfl h
  · intro t ht primeSpectrumIdealPrimeDef
    refine ite_eq_right_iff.2 fun h => absurd ?_ primeSpectrumIdealPrimeDef
    exact (polynomial_rings_eq_lem_2380 (polynomial_rings_le_of_mvpoly_poly_lem_160 hP hs)
      (polynomial_rings_le_of_mvpoly_poly_lem_160 hP ht) h).symm
  · intro h
    exact absurd hs h

private lemma coeff_eq_zero_of_mvpoly_poly_lem_28 {n e : ℕ} {P : MvPolynomial (Fin n) ℤ} {k : ℕ}
    (hk : ∀ s ∈ P.support, mvpolyPolySumDef_20 e s ≠ k) : (IsMvpolyPolyLePred44 e P).coeff k = 0 := by
  rw [supp_coeff_mem_of_mvpoly_poly_lem_134]
  exact Finset.sum_eq_zero fun s hs => ite_eq_right_iff.2 fun h => absurd h.symm (hk s hs)

private lemma coeff_abs_le_of_mvpoly_poly_lem_8 {n e H : ℕ} {P : MvPolynomial (Fin n) ℤ}
    (hP : P.totalDegree ≤ e) (hH : ∀ s, |P.coeff s| ≤ (H : ℤ)) (k : ℕ) :
    |(IsMvpolyPolyLePred44 e P).coeff k| ≤ (H : ℤ) := by
  by_cases h : ∃ s ∈ P.support, mvpolyPolySumDef_20 e s = k
  · obtain ⟨s, hs, rfl⟩ := h
    rw [coeff_eq_of_mvpoly_poly_lem_346 hP hs]
    exact hH s
  · push Not at h
    rw [coeff_eq_zero_of_mvpoly_poly_lem_28 h, abs_zero]
    exact Int.natCast_nonneg H

private lemma nat_deg_lt_of_mvpoly_poly_lem_10 {n e : ℕ} {P : MvPolynomial (Fin n) ℤ}
    (hP : P.totalDegree ≤ e) : (IsMvpolyPolyLePred44 e P).natDegree < (e + 1) ^ n := by
  have hpos : 0 < (e + 1) ^ n := by positivity
  have hle : (IsMvpolyPolyLePred44 e P).natDegree ≤ (e + 1) ^ n - 1 := by
    rw [supp_coeff_mem_of_mvpoly_poly_lem_68]
    refine natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans
      (Nat.le_sub_one_of_lt (polynomial_rings_lt_lem_244 (polynomial_rings_le_of_mvpoly_poly_lem_160 hP hs)))
  omega

private lemma polynomial_rings_ne_zero_of_mvpoly_poly_lem_14 {n e : ℕ} {P : MvPolynomial (Fin n) ℤ} (hP0 : P ≠ 0)
    (hP : P.totalDegree ≤ e) : IsMvpolyPolyLePred44 e P ≠ 0 := by
  obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.1 hP0
  intro h
  have := coeff_eq_of_mvpoly_poly_lem_346 hP (MvPolynomial.mem_support_iff.2 hs)
  rw [h, Polynomial.coeff_zero] at this
  exact hs this.symm

theorem coeff_eq_lem_62 : IsMvpolyPolyNeZeroPred46 := by
  intro n F A B e H hF hF0 hsize
  obtain ⟨IsPolyCoeffNatDegLePred6, hcoeff⟩ := hsize
  subst hF
  have hA : A ≠ 0 := left_ne_zero_of_mul hF0
  have hB : B ≠ 0 := right_ne_zero_of_mul hF0
  have h_mvpoly_poly_eq_hyp_34 := MvPolynomial.totalDegree_mul_of_isDomain hA hB
  have h_step_hyp_12108 : A.totalDegree ≤ e := by omega
  have hBe : B.totalDegree ≤ e := by omega
  refine ⟨h_step_hyp_12108, fun s => ?_⟩
  by_cases hs : s ∈ A.support
  swap
  · rw [MvPolynomial.notMem_support_iff.1 hs, abs_zero]
    exact Int.natCast_nonneg _
  set f := (IsMvpolyPolyLePred44 e (A * B)).map (Int.castRingHom ℂ) with hf
  set g := (IsMvpolyPolyLePred44 e A).map (Int.castRingHom ℂ) with hg
  set h := (IsMvpolyPolyLePred44 e B).map (Int.castRingHom ℂ) with hh
  have h_step_hyp_40452 : f = g * h := by rw [hf, hg, hh, map_mul, Polynomial.map_mul]
  have hinj : Function.Injective (Int.castRingHom ℂ) := fun a b hab => by
    simpa using hab
  have h_step_hyp_26740 : 1 ≤ h.mahlerMeasure := by
    refine one_le_mahlerMeasure_of_one_le_norm_leadingCoeff ?_
    have hlc : (IsMvpolyPolyLePred44 e B).leadingCoeff ≠ 0 :=
      leadingCoeff_ne_zero.2 (polynomial_rings_ne_zero_of_mvpoly_poly_lem_14 hB hBe)
    have h1 : (1 : ℤ) ≤ |(IsMvpolyPolyLePred44 e B).leadingCoeff| := Int.one_le_abs hlc
    rw [hh, leadingCoeff_map_of_injective hinj, eq_intCast, Complex.norm_intCast]
    exact_mod_cast h1
  have h_step_hyp_61688 : g.coeff (mvpolyPolySumDef_20 e s) = (A.coeff s : ℂ) := by
    rw [hg, Polynomial.coeff_map, coeff_eq_of_mvpoly_poly_lem_346 h_step_hyp_12108 hs, eq_intCast]
  have h_nat_deg_le_hyp_24 : g.natDegree < (e + 1) ^ n :=
    (natDegree_map_le).trans_lt (nat_deg_lt_of_mvpoly_poly_lem_10 h_step_hyp_12108)
  have h_step_hyp_35008 : f.natDegree < (e + 1) ^ n :=
    (natDegree_map_le).trans_lt (nat_deg_lt_of_mvpoly_poly_lem_10 IsPolyCoeffNatDegLePred6)
  have h_sum_mem_hyp_116 : ((g.natDegree.choose (mvpolyPolySumDef_20 e s) : ℕ) : ℝ) ≤ 2 ^ ((e + 1) ^ n) := by
    have : g.natDegree.choose (mvpolyPolySumDef_20 e s) ≤ 2 ^ ((e + 1) ^ n) :=
      (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos h_nat_deg_le_hyp_24.le)
    exact_mod_cast this
  have hM : f.mahlerMeasure ≤ (e + 1) ^ n * (H : ℝ) := by
    refine (mahlerMeasure_le_sum_norm_coeff f).trans ?_
    rw [Polynomial.sum_def]
    calc ∑ k ∈ f.support, ‖f.coeff k‖ ≤ ∑ k ∈ range ((e + 1) ^ n), ‖f.coeff k‖ :=
          sum_le_sum_of_subset_of_nonneg (supp_subset_range h_step_hyp_35008) fun _ _ _ => norm_nonneg _
      _ ≤ ∑ _k ∈ range ((e + 1) ^ n), (H : ℝ) := by
          refine sum_le_sum fun k _ => ?_
          have hk := coeff_abs_le_of_mvpoly_poly_lem_8 IsPolyCoeffNatDegLePred6 hcoeff k
          rw [hf, Polynomial.coeff_map, eq_intCast, Complex.norm_intCast]
          exact_mod_cast hk
      _ = (e + 1) ^ n * (H : ℝ) := by simp
  have key : (|A.coeff s| : ℝ) ≤ 2 ^ ((e + 1) ^ n) * ((e + 1) ^ n * H) :=
    calc (|A.coeff s| : ℝ) = ‖g.coeff (mvpolyPolySumDef_20 e s)‖ := by
          rw [h_step_hyp_61688, Complex.norm_intCast]
      _ ≤ g.natDegree.choose (mvpolyPolySumDef_20 e s) * (g * h).mahlerMeasure :=
          norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure _ _ _ h_step_hyp_26740
      _ ≤ 2 ^ ((e + 1) ^ n) * ((e + 1) ^ n * H) := by
          rw [← h_step_hyp_40452]
          exact mul_le_mul h_sum_mem_hyp_116 hM (mahlerMeasure_nonneg _) (by positivity)
  unfold linearRecurrenceDef_226
  exact_mod_cast key

end Corollaries.ArtinGaloisNs2296
