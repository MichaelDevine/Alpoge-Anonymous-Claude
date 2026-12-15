import Proofs.CoreArithmetic.PolynomialRingsNs482ArtinGaloisNs440
import Proofs.PolynomialRings.WittSubspaceTowerNsDerivEqMvpoly
import Proofs.PolynomialRings.PolynomialRingsNs1452PolynomialRings204
import Proofs.PolynomialRings.PolynomialRingsNs482PolynomialRingsStruct396
import Proofs.PolynomialRings.PolynomialRingsNs482ArtinGaloisNs1314

noncomputable section

open MvPolynomial

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482
open WittSubspaceTowerNs PolynomialRingsNs1452 PolynomialRingsNs164 PolynomialRingsNs358

namespace PolynomialRingsNs544

theorem sum_mem_lem_1142 {M : Type*} [AddCommMonoid M] (i : Fin 3) (f : Fin 3 → M) :
    ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), f j = f (i + 1) + f (i + 2) := by
  have hs : ({i}ᶜ : Finset (Fin 3)) = {i + 1, i + 2} := by fin_cases i <;> decide
  rw [hs, Finset.sum_pair (by fin_cases i <;> decide)]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_806 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (x : Fin 3 → R)
    (p : MvPolynomial (Fin 3) R) : φ (eval x p) = eval (φ ∘ x) (map φ p) := by
  rw [eval_map]
  show φ (eval₂ (RingHom.id R) x p) = _
  rw [eval₂_comp_left, RingHom.comp_id]

theorem core_arithmetic_eq_zero_of_sum_lem {E : CoreArithmeticNs46} {n : ℕ}
    (h : (X none : ArtinGaloisNs1314) ^ (n + 1) ∣ X none ^ n * rename some E) : E = 0 := by
  obtain ⟨c, hc⟩ := h
  have h1 : rename some E = X none * c := by
    apply mul_left_cancel₀ (pow_ne_zero n (X_ne_zero (none : Option PolynomialRingsStruct396)))
    rw [hc]; ring
  have h2 := congrArg (aeval (R := ℤ) (fun o : Option PolynomialRingsStruct396 => o.elim (0 : CoreArithmeticNs46) X)) h1
  rw [aeval_rename, map_mul, aeval_X] at h2
  have h3 : ((fun o : Option PolynomialRingsStruct396 => o.elim (0 : CoreArithmeticNs46) X) ∘ some) = X := rfl
  rw [h3, aeval_X_left_apply] at h2
  simpa using h2

def deriv_sum_eq_of_diff_lem_2 (i : Fin 3) (δ : ℕ) (l k : Fin 3) : CoreArithmeticNs46 :=
  eval (wittSubspaceDef_876 i) (pderiv l (pderiv k (idealSumDef_2 δ)))

theorem deriv_sum_ne_lem {i : Fin 3} {δ : ℕ} (hδ : 1 ≤ δ) {u : Fin 3 → ℤ} (hu : u i = 0) :
    (X none : ArtinGaloisNs1314) ^ 2 ∣ IsSumEqZeroPred6 i δ u (eval (wittSubspaceDef_876 i) (idealSumDef_2 δ)) ∧
    (X none : ArtinGaloisNs1314) ^ 3 ∣ 2 * IsSumEqZeroPred6 i δ u (eval (wittSubspaceDef_876 i) (idealSumDef_2 δ)) -
      X none ^ 2 * rename some (∑ j, ∑ k, (u j : CoreArithmeticNs46) * (u k : CoreArithmeticNs46) * deriv_sum_eq_of_diff_lem_2 i δ j k) ∧
    ∀ k, k ≠ i → ((X none : ArtinGaloisNs1314) ^ 2 ∣ IsSumEqZeroPred6 i δ u (eval (wittSubspaceDef_876 i) (pderiv k (idealSumDef_2 δ))) +
      X none * rename some (∑ l, (u l : CoreArithmeticNs46) * deriv_sum_eq_of_diff_lem_2 i δ l k) ∧
      (X none : ArtinGaloisNs1314) ∣ IsSumEqZeroPred6 i δ u (eval (wittSubspaceDef_876 i) (pderiv k (idealSumDef_2 δ)))) := by
  set s : ArtinGaloisNs1314 := X none with hs
  set P0 : Fin 3 → ArtinGaloisNs1314 := fun j => rename some (wittSubspaceDef_876 i j) with hP0
  set V : Fin 3 → ArtinGaloisNs1314 := fun j => (u j : ArtinGaloisNs1314) with hV
  set B := polynomialRingsDef_382 i δ with h_step_hyp_21066
  have hP : polynomialRingsDef_1070 i u = P0 + s • V := by
    funext j; simp [polynomialRingsDef_1070, P0, V, s, smul_eq_mul, mul_comm]
  have h_witt_ne_hyp : V i = 0 := by simp [V, hu]
  have hξ : wittSubspaceDef_876 i i = 1 := by simp [wittSubspaceDef_876]
  have mvpoly_poly_coeff_eq_lem_106 : ∀ p : MvPolynomial (Fin 3) CoreArithmeticNs46,
      eval P0 (map (rename (some : PolynomialRingsStruct396 → Option PolynomialRingsStruct396)).toRingHom p) =
        rename some (eval (wittSubspaceDef_876 i) p) := by
    intro p; exact (polynomial_rings_eq_of_mvpoly_poly_lem_806 (rename (R := ℤ) (some : PolynomialRingsStruct396 → Option PolynomialRingsStruct396)).toRingHom (wittSubspaceDef_876 i) p).symm
  have hB0 : eval P0 B = 0 := by
    rw [h_step_hyp_21066, polynomialRingsDef_382, mvpoly_poly_coeff_eq_lem_106, polynomial_rings_eq_zero_of_mvpoly_poly_lem_218 δ _ hξ, map_zero]
  have hB1 : ∀ k, k ≠ i → eval P0 (pderiv k B) = 0 := by
    intro k hk
    rw [h_step_hyp_21066, polynomialRingsDef_382, pderiv_map, mvpoly_poly_coeff_eq_lem_106, deriv_eq_zero_of_mvpoly_poly_lem_32 δ _ hξ hk, map_zero]
  have val_fld_2436 : ∀ l k, l ≠ i → k ≠ i → eval P0 (pderiv l (pderiv k B)) = rename some (deriv_sum_eq_of_diff_lem_2 i δ l k) := by
    intro l k hl hk
    rw [h_step_hyp_21066, polynomialRingsDef_382, pderiv_map, pderiv_map, mvpoly_poly_coeff_eq_lem_106, map_sub, map_sub,
      deriv_eq_zero_of_mvpoly_poly_lem_36 δ _ _ hl hk, sub_zero]
    rfl
  have matrixLinearDef_1242 : ∑ k, V k * eval P0 (pderiv k B) = 0 := Finset.sum_eq_zero fun k _ => by
    by_cases hk : k = i
    · rw [hk, h_witt_ne_hyp, zero_mul]
    · rw [hB1 k hk, mul_zero]
  have e1 : s ^ 2 ∣ eval (polynomialRingsDef_1070 i u) B := by
    have h := ideal_deriv_mem_of_mvpoly_poly_lem_4 B P0 V s
    rw [Ideal.mem_span_singleton, hB0, matrixLinearDef_1242, mul_zero, sub_zero, sub_zero] at h
    rwa [hP]
  have e2 : ∀ k, k ≠ i → s ∣ eval (polynomialRingsDef_1070 i u) (pderiv k B) := by
    intro k hk
    have h := ideal_mem_of_mvpoly_poly_lem_10 (pderiv k B) P0 V s
    rw [Ideal.mem_span_singleton, hB1 k hk, sub_zero] at h
    rwa [hP]
  have matrix_linear_eq_lem_9940 : ∀ k, k ≠ i → s ^ 2 ∣ eval (polynomialRingsDef_1070 i u) (pderiv k B) -
      s * rename some (∑ l, (u l : CoreArithmeticNs46) * deriv_sum_eq_of_diff_lem_2 i δ l k) := by
    intro k hk
    have h := ideal_deriv_mem_of_mvpoly_poly_lem_4 (pderiv k B) P0 V s
    have hsum : ∑ l, V l * eval P0 (pderiv l (pderiv k B)) =
        rename some (∑ l, (u l : CoreArithmeticNs46) * deriv_sum_eq_of_diff_lem_2 i δ l k) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : l = i
      · rw [hl, h_witt_ne_hyp, hu]; simp
      · rw [val_fld_2436 l k hl hk, map_mul, map_intCast]
    rw [Ideal.mem_span_singleton, hB1 k hk, sub_zero, hsum] at h
    rwa [hP]
  have matrix_linear_eq_lem_662 : s ^ 3 ∣ 2 * eval (polynomialRingsDef_1070 i u) B -
      s ^ 2 * rename some (∑ j, ∑ k, (u j : CoreArithmeticNs46) * (u k : CoreArithmeticNs46) * deriv_sum_eq_of_diff_lem_2 i δ j k) := by
    have h := ideal_deriv_mem_of_mvpoly_poly_lem_6 B P0 V s
    have hsum : ∑ j, ∑ k, V j * V k * eval P0 (pderiv j (pderiv k B)) =
        rename some (∑ j, ∑ k, (u j : CoreArithmeticNs46) * (u k : CoreArithmeticNs46) * deriv_sum_eq_of_diff_lem_2 i δ j k) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hj : j = i
      · rw [hj, h_witt_ne_hyp, hu]; simp
      by_cases hk : k = i
      · rw [hk, h_witt_ne_hyp, hu]; simp
      rw [val_fld_2436 j k hj hk, map_mul, map_mul, map_intCast, map_intCast]
    rw [Ideal.mem_span_singleton, hB0, matrixLinearDef_1242, hsum] at h
    rw [hP]; simpa using h
  have hQ : ∑ j, V j * rename some (∑ l, (u l : CoreArithmeticNs46) * deriv_sum_eq_of_diff_lem_2 i δ l j) =
      rename some (∑ j, ∑ k, (u j : CoreArithmeticNs46) * (u k : CoreArithmeticNs46) * deriv_sum_eq_of_diff_lem_2 i δ j k) := by
    simp only [V, Fin.sum_univ_three, map_add, map_mul, map_intCast]; ring
  have h_cont_hyp_126 := deriv_sum_eq_lem_54 (i := i) hδ hu
  refine ⟨?_, ?_, fun k hk => ⟨?_, ?_⟩⟩
  · rw [h_cont_hyp_126, pow_two]
    refine dvd_add (dvd_neg.mpr (pow_two s ▸ e1)) (mul_dvd_mul_left s (Finset.dvd_sum fun j _ => ?_))
    by_cases hj : j = i
    · rw [hj, hu]; simp
    · exact dvd_mul_of_dvd_right (e2 j hj) _
  · have hsplit : 2 * IsSumEqZeroPred6 i δ u (eval (wittSubspaceDef_876 i) (idealSumDef_2 δ)) -
        s ^ 2 * rename some (∑ j, ∑ k, (u j : CoreArithmeticNs46) * (u k : CoreArithmeticNs46) * deriv_sum_eq_of_diff_lem_2 i δ j k) =
        -(2 * eval (polynomialRingsDef_1070 i u) B - s ^ 2 * rename some (∑ j, ∑ k, (u j : CoreArithmeticNs46) * (u k : CoreArithmeticNs46) * deriv_sum_eq_of_diff_lem_2 i δ j k)) +
        2 * s * ∑ j, V j * (eval (polynomialRingsDef_1070 i u) (pderiv j B) -
          s * rename some (∑ l, (u l : CoreArithmeticNs46) * deriv_sum_eq_of_diff_lem_2 i δ l j)) := by
      rw [h_cont_hyp_126, ← hQ]; simp only [Fin.sum_univ_three, V]; ring
    rw [hsplit]
    refine dvd_add (dvd_neg.mpr matrix_linear_eq_lem_662) ?_
    rw [show s ^ 3 = s * s ^ 2 by ring, mul_comm 2 s, mul_assoc]
    refine mul_dvd_mul_left s (dvd_mul_of_dvd_right (Finset.dvd_sum fun j _ => ?_) _)
    by_cases hj : j = i
    · rw [hj, h_witt_ne_hyp]; simp
    · exact dvd_mul_of_dvd_right (matrix_linear_eq_lem_9940 j hj) _
  · rw [deriv_eq_lem_328 hδ u hk]
    have := matrix_linear_eq_lem_9940 k hk
    rw [show -eval (polynomialRingsDef_1070 i u) (pderiv k (polynomialRingsDef_382 i δ)) + s * rename some (∑ l, (u l : CoreArithmeticNs46) * deriv_sum_eq_of_diff_lem_2 i δ l k) =
      -(eval (polynomialRingsDef_1070 i u) (pderiv k B) - s * rename some (∑ l, (u l : CoreArithmeticNs46) * deriv_sum_eq_of_diff_lem_2 i δ l k)) by ring]
    exact dvd_neg.mpr this
  · rw [deriv_eq_lem_328 hδ u hk]
    exact dvd_neg.mpr (e2 k hk)


theorem polynomial_rings_dvd_lem_10 {W : Type*} [CommRing W] {s z0 a matrix_linear_mem_lem_1776 mvpoly_poly_eq_lem_1986 matrix_linear_ne_zero_lem_38 polynomial_rings_eq_lem_4406 H1 H2 c1 c2 : W}
    (h0 : z0 * a + (matrix_linear_mem_lem_1776 * mvpoly_poly_eq_lem_1986 + matrix_linear_ne_zero_lem_38 * polynomial_rings_eq_lem_4406) = 0) (m0 : s ^ 2 ∣ z0) (m1 : s ^ 2 ∣ matrix_linear_mem_lem_1776 + s * H1)
    (log_sum_prod_exists_lem : s ^ 2 ∣ matrix_linear_ne_zero_lem_38 + s * H2) (r1 : s ∣ mvpoly_poly_eq_lem_1986 - c1) (r2 : s ∣ polynomial_rings_eq_lem_4406 - c2) :
    s ^ 2 ∣ s * (H1 * c1 + H2 * c2) := by
  have key : s * (H1 * c1 + H2 * c2) = z0 * a + ((matrix_linear_mem_lem_1776 + s * H1) * mvpoly_poly_eq_lem_1986 - s * (H1 * (mvpoly_poly_eq_lem_1986 - c1))) +
      ((matrix_linear_ne_zero_lem_38 + s * H2) * polynomial_rings_eq_lem_4406 - s * (H2 * (polynomial_rings_eq_lem_4406 - c2))) := by linear_combination -h0
  have hs : s ^ 2 = s * s := pow_two s
  rw [key]
  refine dvd_add (dvd_add (dvd_mul_of_dvd_left m0 _) (dvd_sub (dvd_mul_of_dvd_left m1 _) ?_))
    (dvd_sub (dvd_mul_of_dvd_left log_sum_prod_exists_lem _) ?_)
  · rw [hs]; exact mul_dvd_mul_left s (dvd_mul_of_dvd_right r1 _)
  · rw [hs]; exact mul_dvd_mul_left s (dvd_mul_of_dvd_right r2 _)

theorem polynomial_rings_prop_lem_1558 {W : Type*} [CommRing W]
    {s z0 a matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 coreArithmeticDef_976 matrix_linear_eq_zero_lem_1566 matrix_linear_eq_zero_lem_260 matrix_linear_eq_zero_lem_1064 Q H1 H2 c h_step_hyp_25778 h_step_hyp_540 h_step_hyp_17234 h_step_hyp_32116 : W}
    (h0 : z0 * a + (matrix_linear_mem_lem_1776 * matrix_linear_mem_lem_1776 * coreArithmeticDef_976 + matrix_linear_mem_lem_1776 * matrix_linear_ne_zero_lem_38 * matrix_linear_eq_zero_lem_1566 + (matrix_linear_ne_zero_lem_38 * matrix_linear_mem_lem_1776 * matrix_linear_eq_zero_lem_260 + matrix_linear_ne_zero_lem_38 * matrix_linear_ne_zero_lem_38 * matrix_linear_eq_zero_lem_1064)) = 0)
    (m0 : s ^ 3 ∣ 2 * z0 - s ^ 2 * Q) (m1 : s ^ 2 ∣ matrix_linear_mem_lem_1776 + s * H1) (log_sum_prod_exists_lem : s ^ 2 ∣ matrix_linear_ne_zero_lem_38 + s * H2)
    (n1 : s ∣ matrix_linear_mem_lem_1776) (polynomial_rings_not_lem_24 : s ∣ matrix_linear_ne_zero_lem_38) (mvpoly_poly_tot_deg_exists_lem_18 : s ∣ a - c) (h_dvd_hyp_216 : s ∣ coreArithmeticDef_976 - h_step_hyp_25778) (matrix_linear_eq_lem_13658 : s ∣ matrix_linear_eq_zero_lem_1566 - h_step_hyp_540)
    (h_dvd_hyp_182 : s ∣ matrix_linear_eq_zero_lem_260 - h_step_hyp_17234) (h_dvd_hyp_210 : s ∣ matrix_linear_eq_zero_lem_1064 - h_step_hyp_32116) :
    s ^ 3 ∣ s ^ 2 * (Q * c + 2 * (H1 * H1 * h_step_hyp_25778 + H1 * H2 * h_step_hyp_540 + H2 * H1 * h_step_hyp_17234 + H2 * H2 * h_step_hyp_32116)) := by
  have h_step_hyp_23818 : ∀ {x y : W}, s ^ 2 ∣ x → s ∣ y → s ^ 3 ∣ x * y := fun hx hy => by
    rw [pow_succ]; exact mul_dvd_mul hx hy
  have polynomial_rings_eq_lem_5398 : ∀ {x y : W}, s ∣ x → s ^ 2 ∣ y → s ^ 3 ∣ x * y := fun hx hy => by
    rw [pow_succ']; exact mul_dvd_mul hx hy
  have term : ∀ {mvpoly_poly_mem_lem_158 abs_mem_lem_412 h_step_hyp_52500 ArtinGaloisNs3002 b β : W}, s ^ 2 ∣ mvpoly_poly_mem_lem_158 + s * h_step_hyp_52500 → s ^ 2 ∣ abs_mem_lem_412 + s * ArtinGaloisNs3002 → s ∣ abs_mem_lem_412 → s ∣ b - β →
      s ^ 3 ∣ -((mvpoly_poly_mem_lem_158 + s * h_step_hyp_52500) * (abs_mem_lem_412 * b)) + s * (h_step_hyp_52500 * ((abs_mem_lem_412 + s * ArtinGaloisNs3002) * b)) -
        s ^ 2 * (h_step_hyp_52500 * ArtinGaloisNs3002 * (b - β)) := by
    intro mvpoly_poly_mem_lem_158 abs_mem_lem_412 h_step_hyp_52500 ArtinGaloisNs3002 b β hj hk matrix_eq_lem_630 IsCoreArithmeticEqPred2272
    refine dvd_sub (dvd_add (dvd_neg.mpr (h_step_hyp_23818 hj (dvd_mul_of_dvd_left matrix_eq_lem_630 _)))
      (polynomial_rings_eq_lem_5398 (dvd_refl s) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hk _) _))) ?_
    exact h_step_hyp_23818 (dvd_refl _) (dvd_mul_of_dvd_right IsCoreArithmeticEqPred2272 _)
  have key : s ^ 2 * (Q * c + 2 * (H1 * H1 * h_step_hyp_25778 + H1 * H2 * h_step_hyp_540 + H2 * H1 * h_step_hyp_17234 + H2 * H2 * h_step_hyp_32116)) =
      (-((2 * z0 - s ^ 2 * Q) * a) - s ^ 2 * (Q * (a - c))) +
      2 * ((-((matrix_linear_mem_lem_1776 + s * H1) * (matrix_linear_mem_lem_1776 * coreArithmeticDef_976)) + s * (H1 * ((matrix_linear_mem_lem_1776 + s * H1) * coreArithmeticDef_976)) - s ^ 2 * (H1 * H1 * (coreArithmeticDef_976 - h_step_hyp_25778))) +
        (-((matrix_linear_mem_lem_1776 + s * H1) * (matrix_linear_ne_zero_lem_38 * matrix_linear_eq_zero_lem_1566)) + s * (H1 * ((matrix_linear_ne_zero_lem_38 + s * H2) * matrix_linear_eq_zero_lem_1566)) - s ^ 2 * (H1 * H2 * (matrix_linear_eq_zero_lem_1566 - h_step_hyp_540))) +
        (-((matrix_linear_ne_zero_lem_38 + s * H2) * (matrix_linear_mem_lem_1776 * matrix_linear_eq_zero_lem_260)) + s * (H2 * ((matrix_linear_mem_lem_1776 + s * H1) * matrix_linear_eq_zero_lem_260)) - s ^ 2 * (H2 * H1 * (matrix_linear_eq_zero_lem_260 - h_step_hyp_17234))) +
        (-((matrix_linear_ne_zero_lem_38 + s * H2) * (matrix_linear_ne_zero_lem_38 * matrix_linear_eq_zero_lem_1064)) + s * (H2 * ((matrix_linear_ne_zero_lem_38 + s * H2) * matrix_linear_eq_zero_lem_1064)) - s ^ 2 * (H2 * H2 * (matrix_linear_eq_zero_lem_1064 - h_step_hyp_32116)))) := by
    linear_combination 2 * h0
  rw [key]
  refine dvd_add (dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_left m0 _)) (h_step_hyp_23818 (dvd_refl _) (dvd_mul_of_dvd_right mvpoly_poly_tot_deg_exists_lem_18 _)))
    (dvd_mul_of_dvd_right (dvd_add (dvd_add (dvd_add (term m1 m1 n1 h_dvd_hyp_216) (term m1 log_sum_prod_exists_lem polynomial_rings_not_lem_24 matrix_linear_eq_lem_13658))
      (term log_sum_prod_exists_lem m1 n1 h_dvd_hyp_182)) (term log_sum_prod_exists_lem log_sum_prod_exists_lem polynomial_rings_not_lem_24 h_dvd_hyp_210)) _)

theorem sum_eq_lem_1512 (i : Fin 3) (x y : ℤ) (u : Fin 3 → ℤ)
    (hu : u = Pi.single (i + 1) x + Pi.single (i + 2) y) (f : Fin 3 → CoreArithmeticNs46) :
    ∑ l, (u l : CoreArithmeticNs46) * f l = x * f (i + 1) + y * f (i + 2) := by
  subst hu
  simp [Pi.single_apply, add_mul, Finset.sum_add_distrib]

theorem sum_eq_lem_832 (i : Fin 3) (x y : ℤ) (u : Fin 3 → ℤ)
    (hu : u = Pi.single (i + 1) x + Pi.single (i + 2) y) (f : Fin 3 → Fin 3 → CoreArithmeticNs46) :
    ∑ j, ∑ k, (u j : CoreArithmeticNs46) * (u k : CoreArithmeticNs46) * f j k =
      x * (x * f (i + 1) (i + 1) + y * f (i + 1) (i + 2)) +
        y * (x * f (i + 2) (i + 1) + y * f (i + 2) (i + 2)) := by
  simp only [mul_assoc, ← Finset.mul_sum, sum_eq_lem_1512 i x y u hu]

theorem deriv_sum_exists_of_mvpoly_poly_lem {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 3 ≤ δ)
    (hΔ : IsSuppCoeffSumIffPred δ Δ) (i : Fin 3) :
    ∃ (a : CoreArithmeticNs46) (b : Fin 3 → Fin 3 → CoreArithmeticNs46),
      value_2 Δ (idealSumDef_2 δ) = eval (wittSubspaceDef_876 i) (idealSumDef_2 δ) * a +
        ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), ∑ k ∈ ({i}ᶜ : Finset (Fin 3)),
          eval (wittSubspaceDef_876 i) (pderiv j (idealSumDef_2 δ)) * eval (wittSubspaceDef_876 i) (pderiv k (idealSumDef_2 δ)) * b j k ∧
      ∀ l ∈ ({i}ᶜ : Finset (Fin 3)), ∀ m ∈ ({i}ᶜ : Finset (Fin 3)),
        (if l = m then a else 0) + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)),
          (b l j + b j l) * eval (wittSubspaceDef_876 i) (pderiv m (pderiv j (idealSumDef_2 δ))) ∈ idealDerivDef i δ := by
  have hδ1 : 1 ≤ δ := by omega
  have hδ2 : 2 ≤ δ := by omega
  have hj1 : i + 1 ≠ i := by fin_cases i <;> decide
  have hj2 : i + 2 ≠ i := by fin_cases i <;> decide
  have h12 : i + 1 ≠ i + 2 := by fin_cases i <;> decide
  have hui : ∀ x y : ℤ, (Pi.single (i + 1) x + Pi.single (i + 2) y : Fin 3 → ℤ) i = 0 := by
    intro x y; simp [hj1.symm, hj2.symm]
  have hD : value_2 Δ (idealSumDef_2 δ) ∈ idealDerivDef i δ := by
    have h := mvpoly_poly_ideal_mem_lem_22 i δ (value_2 Δ (idealSumDef_2 δ))
    rwa [polynomial_rings_eq_zero_of_mvpoly_poly_lem_24 hδ1 hΔ, sub_zero] at h
  obtain ⟨a, b, hab⟩ := deriv_sum_exists_lem_2 hD
  rw [sum_mem_lem_1142] at hab
  have first : ∀ x y : ℤ,
      ((x : CoreArithmeticNs46) * deriv_sum_eq_of_diff_lem_2 i δ (i + 1) (i + 1) + y * deriv_sum_eq_of_diff_lem_2 i δ (i + 2) (i + 1)) * matrixMatrixDef_8 i δ (b (i + 1)) +
      ((x : CoreArithmeticNs46) * deriv_sum_eq_of_diff_lem_2 i δ (i + 1) (i + 2) + y * deriv_sum_eq_of_diff_lem_2 i δ (i + 2) (i + 2)) * matrixMatrixDef_8 i δ (b (i + 2)) = 0 := by
    intro x y
    set u : Fin 3 → ℤ := Pi.single (i + 1) x + Pi.single (i + 2) y with h_step_hyp_27284
    have hu : u i = 0 := hui x y
    obtain ⟨m0, -, log_sum_prod_exists_lem⟩ := deriv_sum_ne_lem hδ1 hu
    have h0 := polynomial_rings_eq_zero_of_mvpoly_poly_lem_132 hδ1 hΔ hu
    rw [hab] at h0
    simp only [map_add, map_mul] at h0
    have r1 := ideal_mem_lem_260 i δ u (b (i + 1))
    have r2 := ideal_mem_lem_260 i δ u (b (i + 2))
    rw [Ideal.mem_span_singleton] at r1 r2
    have hd := polynomial_rings_dvd_lem_10 h0 m0 (log_sum_prod_exists_lem _ hj1).1 (log_sum_prod_exists_lem _ hj2).1 r1 r2
    have h := core_arithmetic_eq_zero_of_sum_lem (n := 1) (E := (∑ l, (u l : CoreArithmeticNs46) * deriv_sum_eq_of_diff_lem_2 i δ l (i + 1)) * matrixMatrixDef_8 i δ (b (i + 1)) +
      (∑ l, (u l : CoreArithmeticNs46) * deriv_sum_eq_of_diff_lem_2 i δ l (i + 2)) * matrixMatrixDef_8 i δ (b (i + 2))) (by
        rw [pow_one, map_add, map_mul, map_mul]; exact hd)
    rwa [sum_eq_lem_1512 i x y u h_step_hyp_27284, sum_eq_lem_1512 i x y u h_step_hyp_27284] at h
  have hsym : deriv_sum_eq_of_diff_lem_2 i δ (i + 2) (i + 1) = deriv_sum_eq_of_diff_lem_2 i δ (i + 1) (i + 2) := by
    simp only [deriv_sum_eq_of_diff_lem_2]; rw [deriv_eq_lem_566]
  have diff_det_eq_of_matrix_lem_6 := deriv_ne_zero_lem_30 i hδ2
  change deriv_sum_eq_of_diff_lem_2 i δ (i + 1) (i + 1) * deriv_sum_eq_of_diff_lem_2 i δ (i + 2) (i + 2) -
    deriv_sum_eq_of_diff_lem_2 i δ (i + 1) (i + 2) * deriv_sum_eq_of_diff_lem_2 i δ (i + 2) (i + 1) ≠ 0 at diff_det_eq_of_matrix_lem_6
  have artin_galois_ne_zero_lem_828 := first 1 0
  have h_eq_hyp_6922 := first 0 1
  push_cast at artin_galois_ne_zero_lem_828 h_eq_hyp_6922
  have hb1 : matrixMatrixDef_8 i δ (b (i + 1)) = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left diff_det_eq_of_matrix_lem_6
    linear_combination deriv_sum_eq_of_diff_lem_2 i δ (i + 2) (i + 2) * artin_galois_ne_zero_lem_828 - deriv_sum_eq_of_diff_lem_2 i δ (i + 1) (i + 2) * h_eq_hyp_6922
  have hb2 : matrixMatrixDef_8 i δ (b (i + 2)) = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left diff_det_eq_of_matrix_lem_6
    linear_combination deriv_sum_eq_of_diff_lem_2 i δ (i + 1) (i + 1) * h_eq_hyp_6922 - deriv_sum_eq_of_diff_lem_2 i δ (i + 2) (i + 1) * artin_galois_ne_zero_lem_828
  have hm1 : b (i + 1) ∈ idealDerivDef i δ := by
    have h := mvpoly_poly_ideal_mem_lem_22 i δ (b (i + 1)); rwa [hb1, sub_zero] at h
  have matrix_linear_eq_zero_lem_508 : b (i + 2) ∈ idealDerivDef i δ := by
    have h := mvpoly_poly_ideal_mem_lem_22 i δ (b (i + 2)); rwa [hb2, sub_zero] at h
  obtain ⟨h_le_hyp_4946, h_le_hyp_11092, h_le_hyp_2972⟩ := deriv_sum_exists_lem_2 hm1
  obtain ⟨h_step_hyp_20330, h_le_hyp_1686, h_le_hyp_1730⟩ := deriv_sum_exists_lem_2 matrix_linear_eq_zero_lem_508
  rw [sum_mem_lem_1142] at h_le_hyp_2972 h_le_hyp_1730
  obtain ⟨a', b', h_exists_hyp_268⟩ : ∃ (a' : CoreArithmeticNs46) (b' : Fin 3 → Fin 3 → CoreArithmeticNs46),
      value_2 Δ (idealSumDef_2 δ) = eval (wittSubspaceDef_876 i) (idealSumDef_2 δ) * a' +
        ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), ∑ k ∈ ({i}ᶜ : Finset (Fin 3)),
          eval (wittSubspaceDef_876 i) (pderiv j (idealSumDef_2 δ)) * eval (wittSubspaceDef_876 i) (pderiv k (idealSumDef_2 δ)) * b' j k := by
    refine ⟨a + eval (wittSubspaceDef_876 i) (pderiv (i + 1) (idealSumDef_2 δ)) * h_le_hyp_4946 +
      eval (wittSubspaceDef_876 i) (pderiv (i + 2) (idealSumDef_2 δ)) * h_step_hyp_20330,
      fun j k => if j = i + 1 then h_le_hyp_11092 k else h_le_hyp_1686 k, ?_⟩
    simp only [sum_mem_lem_1142, h12.symm, ↓reduceIte]
    rw [hab, h_le_hyp_2972, h_le_hyp_1730]; ring
  refine ⟨a', b', h_exists_hyp_268, ?_⟩
  have second : ∀ x y : ℤ,
      ((x : CoreArithmeticNs46) * (x * deriv_sum_eq_of_diff_lem_2 i δ (i + 1) (i + 1) + y * deriv_sum_eq_of_diff_lem_2 i δ (i + 1) (i + 2)) +
        y * (x * deriv_sum_eq_of_diff_lem_2 i δ (i + 2) (i + 1) + y * deriv_sum_eq_of_diff_lem_2 i δ (i + 2) (i + 2))) * matrixMatrixDef_8 i δ a' +
      2 * (((x : CoreArithmeticNs46) * deriv_sum_eq_of_diff_lem_2 i δ (i + 1) (i + 1) + y * deriv_sum_eq_of_diff_lem_2 i δ (i + 2) (i + 1)) *
          ((x : CoreArithmeticNs46) * deriv_sum_eq_of_diff_lem_2 i δ (i + 1) (i + 1) + y * deriv_sum_eq_of_diff_lem_2 i δ (i + 2) (i + 1)) * matrixMatrixDef_8 i δ (b' (i + 1) (i + 1)) +
        ((x : CoreArithmeticNs46) * deriv_sum_eq_of_diff_lem_2 i δ (i + 1) (i + 1) + y * deriv_sum_eq_of_diff_lem_2 i δ (i + 2) (i + 1)) *
          ((x : CoreArithmeticNs46) * deriv_sum_eq_of_diff_lem_2 i δ (i + 1) (i + 2) + y * deriv_sum_eq_of_diff_lem_2 i δ (i + 2) (i + 2)) * matrixMatrixDef_8 i δ (b' (i + 1) (i + 2)) +
        ((x : CoreArithmeticNs46) * deriv_sum_eq_of_diff_lem_2 i δ (i + 1) (i + 2) + y * deriv_sum_eq_of_diff_lem_2 i δ (i + 2) (i + 2)) *
          ((x : CoreArithmeticNs46) * deriv_sum_eq_of_diff_lem_2 i δ (i + 1) (i + 1) + y * deriv_sum_eq_of_diff_lem_2 i δ (i + 2) (i + 1)) * matrixMatrixDef_8 i δ (b' (i + 2) (i + 1)) +
        ((x : CoreArithmeticNs46) * deriv_sum_eq_of_diff_lem_2 i δ (i + 1) (i + 2) + y * deriv_sum_eq_of_diff_lem_2 i δ (i + 2) (i + 2)) *
          ((x : CoreArithmeticNs46) * deriv_sum_eq_of_diff_lem_2 i δ (i + 1) (i + 2) + y * deriv_sum_eq_of_diff_lem_2 i δ (i + 2) (i + 2)) * matrixMatrixDef_8 i δ (b' (i + 2) (i + 2))) = 0 := by
    intro x y
    set u : Fin 3 → ℤ := Pi.single (i + 1) x + Pi.single (i + 2) y with h_step_hyp_27284
    have hu : u i = 0 := hui x y
    obtain ⟨-, m1, log_sum_prod_exists_lem⟩ := deriv_sum_ne_lem hδ1 hu
    have h0 := polynomial_rings_eq_zero_of_mvpoly_poly_lem_132 hδ1 hΔ hu
    rw [h_exists_hyp_268] at h0
    simp only [sum_mem_lem_1142, map_add, map_mul] at h0
    have mvpoly_poly_tot_deg_exists_lem_18 := ideal_mem_lem_260 i δ u a'
    have h_dvd_hyp_216 := ideal_mem_lem_260 i δ u (b' (i + 1) (i + 1))
    have matrix_linear_eq_lem_13658 := ideal_mem_lem_260 i δ u (b' (i + 1) (i + 2))
    have h_dvd_hyp_182 := ideal_mem_lem_260 i δ u (b' (i + 2) (i + 1))
    have h_dvd_hyp_210 := ideal_mem_lem_260 i δ u (b' (i + 2) (i + 2))
    rw [Ideal.mem_span_singleton] at mvpoly_poly_tot_deg_exists_lem_18 h_dvd_hyp_216 matrix_linear_eq_lem_13658 h_dvd_hyp_182 h_dvd_hyp_210
    have hd := polynomial_rings_prop_lem_1558 h0 m1 (log_sum_prod_exists_lem _ hj1).1 (log_sum_prod_exists_lem _ hj2).1 (log_sum_prod_exists_lem _ hj1).2 (log_sum_prod_exists_lem _ hj2).2 mvpoly_poly_tot_deg_exists_lem_18 h_dvd_hyp_216 matrix_linear_eq_lem_13658 h_dvd_hyp_182 h_dvd_hyp_210
    have h := core_arithmetic_eq_zero_of_sum_lem (n := 2)
      (E := (∑ j, ∑ k, (u j : CoreArithmeticNs46) * (u k : CoreArithmeticNs46) * deriv_sum_eq_of_diff_lem_2 i δ j k) * matrixMatrixDef_8 i δ a' +
        2 * ((∑ l, (u l : CoreArithmeticNs46) * deriv_sum_eq_of_diff_lem_2 i δ l (i + 1)) * (∑ l, (u l : CoreArithmeticNs46) * deriv_sum_eq_of_diff_lem_2 i δ l (i + 1)) *
              matrixMatrixDef_8 i δ (b' (i + 1) (i + 1)) +
            (∑ l, (u l : CoreArithmeticNs46) * deriv_sum_eq_of_diff_lem_2 i δ l (i + 1)) * (∑ l, (u l : CoreArithmeticNs46) * deriv_sum_eq_of_diff_lem_2 i δ l (i + 2)) *
              matrixMatrixDef_8 i δ (b' (i + 1) (i + 2)) +
            (∑ l, (u l : CoreArithmeticNs46) * deriv_sum_eq_of_diff_lem_2 i δ l (i + 2)) * (∑ l, (u l : CoreArithmeticNs46) * deriv_sum_eq_of_diff_lem_2 i δ l (i + 1)) *
              matrixMatrixDef_8 i δ (b' (i + 2) (i + 1)) +
            (∑ l, (u l : CoreArithmeticNs46) * deriv_sum_eq_of_diff_lem_2 i δ l (i + 2)) * (∑ l, (u l : CoreArithmeticNs46) * deriv_sum_eq_of_diff_lem_2 i δ l (i + 2)) *
              matrixMatrixDef_8 i δ (b' (i + 2) (i + 2)))) (by
        simp only [map_add, map_mul, map_ofNat]; exact hd)
    rwa [sum_eq_lem_832 i x y u h_step_hyp_27284, sum_eq_lem_1512 i x y u h_step_hyp_27284,
      sum_eq_lem_1512 i x y u h_step_hyp_27284] at h
  have h_eq_hyp_7898 := second 1 0
  have h_eq_hyp_7820 := second 0 1
  have h_eq_hyp_9470 := second 1 1
  push_cast at h_eq_hyp_7898 h_eq_hyp_7820 h_eq_hyp_9470
  rw [hsym] at h_eq_hyp_7898 h_eq_hyp_7820 h_eq_hyp_9470 diff_det_eq_of_matrix_lem_6
  have hM : deriv_sum_eq_of_diff_lem_2 i δ (i + 1) (i + 1) * ((matrixMatrixDef_8 i δ (b' (i + 1) (i + 1)) + matrixMatrixDef_8 i δ (b' (i + 1) (i + 1))) *
        deriv_sum_eq_of_diff_lem_2 i δ (i + 1) (i + 2) + (matrixMatrixDef_8 i δ (b' (i + 1) (i + 2)) + matrixMatrixDef_8 i δ (b' (i + 2) (i + 1))) *
        deriv_sum_eq_of_diff_lem_2 i δ (i + 2) (i + 2)) +
      deriv_sum_eq_of_diff_lem_2 i δ (i + 1) (i + 2) * (matrixMatrixDef_8 i δ a' + (matrixMatrixDef_8 i δ (b' (i + 2) (i + 1)) + matrixMatrixDef_8 i δ (b' (i + 1) (i + 2))) *
        deriv_sum_eq_of_diff_lem_2 i δ (i + 1) (i + 2) + (matrixMatrixDef_8 i δ (b' (i + 2) (i + 2)) + matrixMatrixDef_8 i δ (b' (i + 2) (i + 2))) *
        deriv_sum_eq_of_diff_lem_2 i δ (i + 2) (i + 2)) = 0 := by
    have h2 : (2 : CoreArithmeticNs46) * (deriv_sum_eq_of_diff_lem_2 i δ (i + 1) (i + 1) * ((matrixMatrixDef_8 i δ (b' (i + 1) (i + 1)) + matrixMatrixDef_8 i δ (b' (i + 1) (i + 1))) *
        deriv_sum_eq_of_diff_lem_2 i δ (i + 1) (i + 2) + (matrixMatrixDef_8 i δ (b' (i + 1) (i + 2)) + matrixMatrixDef_8 i δ (b' (i + 2) (i + 1))) *
        deriv_sum_eq_of_diff_lem_2 i δ (i + 2) (i + 2)) +
      deriv_sum_eq_of_diff_lem_2 i δ (i + 1) (i + 2) * (matrixMatrixDef_8 i δ a' + (matrixMatrixDef_8 i δ (b' (i + 2) (i + 1)) + matrixMatrixDef_8 i δ (b' (i + 1) (i + 2))) *
        deriv_sum_eq_of_diff_lem_2 i δ (i + 1) (i + 2) + (matrixMatrixDef_8 i δ (b' (i + 2) (i + 2)) + matrixMatrixDef_8 i δ (b' (i + 2) (i + 2))) *
        deriv_sum_eq_of_diff_lem_2 i δ (i + 2) (i + 2))) = 0 := by
      linear_combination h_eq_hyp_9470 - h_eq_hyp_7898 - h_eq_hyp_7820
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hcompl : ∀ l : Fin 3, l ≠ i → l = i + 1 ∨ l = i + 2 := by fin_cases i <;> decide
  have hh : ∀ m j, eval (wittSubspaceDef_876 i) (pderiv m (pderiv j (idealSumDef_2 δ))) = deriv_sum_eq_of_diff_lem_2 i δ m j := fun _ _ => rfl
  intro l hl m hm
  rw [Finset.mem_compl, Finset.mem_singleton] at hl hm
  have hX := mvpoly_poly_ideal_mem_lem_22 i δ ((if l = m then a' else 0) + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)),
    (b' l j + b' j l) * eval (wittSubspaceDef_876 i) (pderiv m (pderiv j (idealSumDef_2 δ))))
  suffices hz : matrixMatrixDef_8 i δ ((if l = m then a' else 0) + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)),
      (b' l j + b' j l) * eval (wittSubspaceDef_876 i) (pderiv m (pderiv j (idealSumDef_2 δ)))) = 0 by
    rwa [hz, sub_zero] at hX
  rw [map_add, map_sum, apply_ite (matrixMatrixDef_8 i δ), map_zero, sum_mem_lem_1142]
  simp only [map_mul, map_add]
  rw [deriv_eq_lem_572 hδ1 hm hj1, deriv_eq_lem_572 hδ1 hm hj2, hh, hh]
  rcases hcompl l hl with rfl | rfl <;> rcases hcompl m hm with rfl | rfl
  · rw [ite_eq_left rfl]
    refine (mul_eq_zero.mp ?_).resolve_left diff_det_eq_of_matrix_lem_6
    linear_combination deriv_sum_eq_of_diff_lem_2 i δ (i + 2) (i + 2) * h_eq_hyp_7898 - deriv_sum_eq_of_diff_lem_2 i δ (i + 1) (i + 2) * hM
  · rw [ite_eq_right h12, hsym]
    refine (mul_eq_zero.mp ?_).resolve_left diff_det_eq_of_matrix_lem_6
    linear_combination deriv_sum_eq_of_diff_lem_2 i δ (i + 2) (i + 2) * hM - deriv_sum_eq_of_diff_lem_2 i δ (i + 1) (i + 2) * h_eq_hyp_7820
  · rw [ite_eq_right h12.symm]
    refine (mul_eq_zero.mp ?_).resolve_left diff_det_eq_of_matrix_lem_6
    linear_combination deriv_sum_eq_of_diff_lem_2 i δ (i + 1) (i + 1) * hM - deriv_sum_eq_of_diff_lem_2 i δ (i + 1) (i + 2) * h_eq_hyp_7898
  · rw [ite_eq_left rfl, hsym]
    refine (mul_eq_zero.mp ?_).resolve_left diff_det_eq_of_matrix_lem_6
    linear_combination deriv_sum_eq_of_diff_lem_2 i δ (i + 1) (i + 1) * h_eq_hyp_7820 - deriv_sum_eq_of_diff_lem_2 i δ (i + 1) (i + 2) * hM

end PolynomialRingsNs544

end Arithmetic2.MilnorWood.PolynomialRingsNs482
