module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly121
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs5030

open Polynomial Finset

private def sumDef_59 {n : ℕ} (e : ℕ) (s : Fin n →₀ ℕ) : ℕ :=
  ∑ i : Fin n, s i * (e + 1) ^ (i : ℕ)

private def mvpolyPolyAlgHomDef_22 {n : ℕ} (e : ℕ) : MvPolynomial (Fin n) ℤ →ₐ[ℤ] ℤ[X] :=
  MvPolynomial.aeval fun i : Fin n => (X : ℤ[X]) ^ ((e + 1) ^ (i : ℕ))

private lemma aux_lt_lem_1166 {n e : ℕ} {s : Fin n →₀ ℕ} (h : ∀ i, s i ≤ e) :
    sumDef_59 e s < (e + 1) ^ n := by
  let f : Fin n → Fin (e + 1) := fun i => ⟨s i, Nat.lt_succ_of_le (h i)⟩
  have hf := (finFunctionFinEquiv f).isLt
  rw [finFunctionFinEquiv_apply] at hf
  exact hf

private lemma aux_eq_lem_5443 {n e : ℕ} {s t : Fin n →₀ ℕ} (hs : ∀ i, s i ≤ e)
    (ht : ∀ i, t i ≤ e) (hst : sumDef_59 e s = sumDef_59 e t) : s = t := by
  let f : Fin n → Fin (e + 1) := fun i => ⟨s i, Nat.lt_succ_of_le (hs i)⟩
  let g : Fin n → Fin (e + 1) := fun i => ⟨t i, Nat.lt_succ_of_le (ht i)⟩
  have hfg : finFunctionFinEquiv f = finFunctionFinEquiv g := by
    apply Fin.ext
    rw [finFunctionFinEquiv_apply, finFunctionFinEquiv_apply]
    exact hst
  have := finFunctionFinEquiv.injective hfg
  ext i
  exact congrArg Fin.val (congrFun this i)

private lemma le_of_mvpoly_lem_145 {n e : ℕ} {P : MvPolynomial (Fin n) ℤ}
    (hP : P.totalDegree ≤ e) {s : Fin n →₀ ℕ} (hs : s ∈ P.support) (i : Fin n) : s i ≤ e :=
  calc s i ≤ ∑ j, s j := Finset.single_le_sum (fun j _ => Nat.zero_le (s j)) (mem_univ i)
    _ = s.sum fun _ m => m := (Finsupp.sum_fintype s (fun _ m => m) fun _ => rfl).symm
    _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hs
    _ ≤ e := hP

private lemma mvpoly_eq_lem_220 {n : ℕ} (e : ℕ) (s : Fin n →₀ ℕ) (c : ℤ) :
    mvpolyPolyAlgHomDef_22 e (MvPolynomial.monomial s c) = C c * X ^ sumDef_59 e s := by
  have aux_sym_8200 : ∏ i : Fin n, ((X : ℤ[X]) ^ ((e + 1) ^ (i : ℕ))) ^ (s i) =
      X ^ sumDef_59 e s := by
    rw [sumDef_59, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul, mul_comm]
  rw [mvpolyPolyAlgHomDef_22, MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), aux_sym_8200, Polynomial.algebraMap_eq]

private lemma coeff_sum_mem_of_mvpoly_lem_7 {n : ℕ} (e : ℕ) (P : MvPolynomial (Fin n) ℤ) :
    mvpolyPolyAlgHomDef_22 e P =
      ∑ s ∈ P.support, C (P.coeff s) * X ^ sumDef_59 e s := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun s _ => mvpoly_eq_lem_220 e s (P.coeff s)

private lemma coeff_sum_eq_of_mvpoly_lem_57 {n : ℕ} (e : ℕ) (P : MvPolynomial (Fin n) ℤ) (k : ℕ) :
    (mvpolyPolyAlgHomDef_22 e P).coeff k =
      ∑ s ∈ P.support, if k = sumDef_59 e s then P.coeff s else 0 := by
  rw [coeff_sum_mem_of_mvpoly_lem_7, Polynomial.finsetSum_coeff]
  exact Finset.sum_congr rfl fun s _ => coeff_C_mul_X_pow _ _ _

private lemma coeff_eq_of_mvpoly_lem_69 {n e : ℕ} {P : MvPolynomial (Fin n) ℤ}
    (hP : P.totalDegree ≤ e) {s : Fin n →₀ ℕ} (hs : s ∈ P.support) :
    (mvpolyPolyAlgHomDef_22 e P).coeff (sumDef_59 e s) = P.coeff s := by
  rw [coeff_sum_eq_of_mvpoly_lem_57, Finset.sum_eq_single s]
  · exact ite_eq_left_iff.2 fun h => absurd rfl h
  · intro t ht aux_sym_1270
    refine ite_eq_right_iff.2 fun h => absurd ?_ aux_sym_1270
    exact (aux_eq_lem_5443 (le_of_mvpoly_lem_145 hP hs)
      (le_of_mvpoly_lem_145 hP ht) h).symm
  · intro h
    exact absurd hs h

private lemma coeff_eq_zero_of_mvpoly_lem_10 {n e : ℕ} {P : MvPolynomial (Fin n) ℤ} {k : ℕ}
    (hk : ∀ s ∈ P.support, sumDef_59 e s ≠ k) : (mvpolyPolyAlgHomDef_22 e P).coeff k = 0 := by
  rw [coeff_sum_eq_of_mvpoly_lem_57]
  exact Finset.sum_eq_zero fun s hs => ite_eq_right_iff.2 fun h => absurd h.symm (hk s hs)

private lemma coeff_le_of_mvpoly_lem_22 {n e H : ℕ} {P : MvPolynomial (Fin n) ℤ}
    (hP : P.totalDegree ≤ e) (hH : ∀ s, |P.coeff s| ≤ (H : ℤ)) (k : ℕ) :
    |(mvpolyPolyAlgHomDef_22 e P).coeff k| ≤ (H : ℤ) := by
  by_cases h : ∃ s ∈ P.support, sumDef_59 e s = k
  · obtain ⟨s, hs, rfl⟩ := h
    rw [coeff_eq_of_mvpoly_lem_69 hP hs]
    exact hH s
  · push Not at h
    rw [coeff_eq_zero_of_mvpoly_lem_10 h, abs_zero]
    exact Int.natCast_nonneg H

private lemma poly_lt_of_mvpoly_lem_4 {n e : ℕ} {P : MvPolynomial (Fin n) ℤ}
    (hP : P.totalDegree ≤ e) : (mvpolyPolyAlgHomDef_22 e P).natDegree < (e + 1) ^ n := by
  have hpos : 0 < (e + 1) ^ n := by positivity
  have hle : (mvpolyPolyAlgHomDef_22 e P).natDegree ≤ (e + 1) ^ n - 1 := by
    rw [coeff_sum_mem_of_mvpoly_lem_7]
    refine natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans
      (Nat.le_sub_one_of_lt (aux_lt_lem_1166 (le_of_mvpoly_lem_145 hP hs)))
  omega

private lemma ne_zero_of_mvpoly_lem_6 {n e : ℕ} {P : MvPolynomial (Fin n) ℤ} (hP0 : P ≠ 0)
    (hP : P.totalDegree ≤ e) : mvpolyPolyAlgHomDef_22 e P ≠ 0 := by
  obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.1 hP0
  intro h
  have := coeff_eq_of_mvpoly_lem_69 hP (MvPolynomial.mem_support_iff.2 hs)
  rw [h, Polynomial.coeff_zero] at this
  exact hs this.symm

theorem aux_lem_1760 : mvpolyDef_294 := by
  intro n F A B e H hF hF0 hsize
  obtain ⟨aux_sym_8921, hcoeff⟩ := hsize
  subst hF
  have hA : A ≠ 0 := left_ne_zero_of_mul hF0
  have hB : B ≠ 0 := right_ne_zero_of_mul hF0
  have h_step_36526 := MvPolynomial.totalDegree_mul_of_isDomain hA hB
  have h_step_10671 : A.totalDegree ≤ e := by omega
  have hBe : B.totalDegree ≤ e := by omega
  refine ⟨h_step_10671, fun s => ?_⟩
  by_cases hs : s ∈ A.support
  swap
  · rw [MvPolynomial.notMem_support_iff.1 hs, abs_zero]
    exact Int.natCast_nonneg _
  set f := (mvpolyPolyAlgHomDef_22 e (A * B)).map (Int.castRingHom ℂ) with hf
  set g := (mvpolyPolyAlgHomDef_22 e A).map (Int.castRingHom ℂ) with hg
  set h := (mvpolyPolyAlgHomDef_22 e B).map (Int.castRingHom ℂ) with hh
  have h_step_35717 : f = g * h := by rw [hf, hg, hh, map_mul, Polynomial.map_mul]
  have hinj : Function.Injective (Int.castRingHom ℂ) := fun a b hab => by
    simpa using hab
  have h_step_23650 : 1 ≤ h.mahlerMeasure := by
    refine one_le_mahlerMeasure_of_one_le_norm_leadingCoeff ?_
    have hlc : (mvpolyPolyAlgHomDef_22 e B).leadingCoeff ≠ 0 :=
      leadingCoeff_ne_zero.2 (ne_zero_of_mvpoly_lem_6 hB hBe)
    have h1 : (1 : ℤ) ≤ |(mvpolyPolyAlgHomDef_22 e B).leadingCoeff| := Int.one_le_abs hlc
    rw [hh, leadingCoeff_map_of_injective hinj, eq_intCast, Complex.norm_intCast]
    exact_mod_cast h1
  have h_step_54585 : g.coeff (sumDef_59 e s) = (A.coeff s : ℂ) := by
    rw [hg, Polynomial.coeff_map, coeff_eq_of_mvpoly_lem_69 h_step_10671 hs, eq_intCast]
  have h_step_10762 : g.natDegree < (e + 1) ^ n :=
    (natDegree_map_le).trans_lt (poly_lt_of_mvpoly_lem_4 h_step_10671)
  have h_step_30869 : f.natDegree < (e + 1) ^ n :=
    (natDegree_map_le).trans_lt (poly_lt_of_mvpoly_lem_4 aux_sym_8921)
  have h_step_38854 : ((g.natDegree.choose (sumDef_59 e s) : ℕ) : ℝ) ≤ 2 ^ ((e + 1) ^ n) := by
    have : g.natDegree.choose (sumDef_59 e s) ≤ 2 ^ ((e + 1) ^ n) :=
      (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos h_step_10762.le)
    exact_mod_cast this
  have hM : f.mahlerMeasure ≤ (e + 1) ^ n * (H : ℝ) := by
    refine (mahlerMeasure_le_sum_norm_coeff f).trans ?_
    rw [Polynomial.sum_def]
    calc ∑ k ∈ f.support, ‖f.coeff k‖ ≤ ∑ k ∈ range ((e + 1) ^ n), ‖f.coeff k‖ :=
          sum_le_sum_of_subset_of_nonneg (supp_subset_range h_step_30869) fun _ _ _ => norm_nonneg _
      _ ≤ ∑ _k ∈ range ((e + 1) ^ n), (H : ℝ) := by
          refine sum_le_sum fun k _ => ?_
          have hk := coeff_le_of_mvpoly_lem_22 aux_sym_8921 hcoeff k
          rw [hf, Polynomial.coeff_map, eq_intCast, Complex.norm_intCast]
          exact_mod_cast hk
      _ = (e + 1) ^ n * (H : ℝ) := by simp
  have key : (|A.coeff s| : ℝ) ≤ 2 ^ ((e + 1) ^ n) * ((e + 1) ^ n * H) :=
    calc (|A.coeff s| : ℝ) = ‖g.coeff (sumDef_59 e s)‖ := by
          rw [h_step_54585, Complex.norm_intCast]
      _ ≤ g.natDegree.choose (sumDef_59 e s) * (g * h).mahlerMeasure :=
          norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure _ _ _ h_step_23650
      _ ≤ 2 ^ ((e + 1) ^ n) * ((e + 1) ^ n * H) := by
          rw [← h_step_35717]
          exact mul_le_mul h_step_38854 hM (mahlerMeasure_nonneg _) (by positivity)
  unfold auxDef_13239
  exact_mod_cast key

end AuxNs3019.AuxNs5030
