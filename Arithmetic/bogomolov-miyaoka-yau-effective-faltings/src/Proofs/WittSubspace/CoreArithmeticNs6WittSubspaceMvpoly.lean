import Proofs.WittSubspace.CoreArithmeticNs6DefsSum32

noncomputable section
namespace Arithmetic2.Flat.CoreArithmeticNs6
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

namespace ArtinGaloisNs2698

section WittSubspaceWeightsNs4
variable {K : Type} [Field K]

lemma witt_subspace_prop_of_mvpoly_poly_lem_208 {σ : Type} {m n : ℕ} {g q : MvPolynomial σ K} (hg : g.IsHomogeneous m) (hg0 : g ≠ 0)
    (h : (g * q).IsHomogeneous (m + n)) : q.IsHomogeneous n := by
  have key : ∀ k, homogeneousComponent (m + k) (g * q) = g * homogeneousComponent k q := by
    intro k
    conv_lhs => rw [← sum_homogeneousComponent q]
    rw [Finset.mul_sum, map_sum]
    have h_abs_hyp_36 : ∀ j ∈ Finset.range (q.totalDegree + 1),
        homogeneousComponent (m + k) (g * homogeneousComponent j q) =
          if k = j then g * homogeneousComponent k q else 0 := by
      intro j _
      rw [homogeneousComponent_of_mem (hg.mul (homogeneousComponent_isHomogeneous j q))]
      by_cases hjk : k = j
      · subst hjk; simp
      · rw [if_neg (by omega), if_neg hjk]
    rw [Finset.sum_congr rfl h_abs_hyp_36, Finset.sum_ite_eq]
    split_ifs with hk
    · rfl
    · rw [homogeneousComponent_eq_zero k q (by simp at hk; omega), mul_zero]
  intro d hd
  have IsPolyCoeffNatDegLePred6 : d.degree = (Finsupp.weight 1) d := by rw [Finsupp.degree_eq_weight_one]; rfl
  rw [← IsPolyCoeffNatDegLePred6]
  by_contra coeff_ne_zero_of_val_lem
  have h1 : homogeneousComponent d.degree q = 0 := by
    have h0 : g * homogeneousComponent d.degree q = 0 := by
      rw [← key, homogeneousComponent_of_mem h, if_neg (by omega)]
    exact (mul_eq_zero.mp h0).resolve_left hg0
  have h2 := congrArg (fun P => P.coeff d) h1
  simp only [MvPolynomial.coeff_homogeneousComponent, if_pos rfl] at h2
  exact hd (by simpa using h2)

lemma witt_subspace_prop_of_mvpoly_poly_lem_324 {n : ℕ} {P : MvPolynomial (Fin 2) K} (hP : P.IsHomogeneous n)
    {g : Fin 2 → MvPolynomial (Fin 2) K} (hg : ∀ i, (g i).IsHomogeneous 1) : (bind₁ g P).IsHomogeneous n := by
  have h := hP.aeval g hg
  rw [one_mul] at h
  exact h

lemma mvpoly_poly_eq_lem_140 : ∀ i, (![X 1, X 0] i : MvPolynomial (Fin 2) K).IsHomogeneous 1 := by
  intro i; fin_cases i
  · exact isHomogeneous_X K 1
  · exact isHomogeneous_X K 0

lemma polynomial_rings_prop_of_mvpoly_poly_lem_832 : ∀ i, (![X 1, X 0 - X 1] i : MvPolynomial (Fin 2) K).IsHomogeneous 1 := by
  intro i; fin_cases i
  · exact isHomogeneous_X K 1
  · exact (isHomogeneous_X K 0).sub (isHomogeneous_X K 1)

variable {S : Type} [CommRing S] [Algebra K S]

lemma mvpoly_poly_eq_lem_1166 (x y : S) (P : MvPolynomial (Fin 2) K) : aeval ![x, y] (bind₁ ![X 1, X 0] P) = aeval ![y, x] P := by
  have hf : (fun i => aeval ![x, y] (![X 1, X 0] i : MvPolynomial (Fin 2) K)) = ![y, x] := by
    funext i; fin_cases i <;> simp
  rw [aeval_bind₁, hf]

lemma polynomial_rings_eq_of_mvpoly_poly_lem_1272 (x y : S) (P : MvPolynomial (Fin 2) K) :
    aeval ![x, y] (bind₁ ![X 1, X 0 - X 1] P) = aeval ![y, x - y] P := by
  have hf : (fun i => aeval ![x, y] (![X 1, X 0 - X 1] i : MvPolynomial (Fin 2) K)) = ![y, x - y] := by
    funext i; fin_cases i <;> simp
  rw [aeval_bind₁, hf]

end WittSubspaceWeightsNs4

end ArtinGaloisNs2698

open ArtinGaloisNs2698 in
theorem matrix_linear_eq_lem_6944 : MatrixLinearNs882 := by
  intro hSC h_step_hyp_23480 p _ hp
  obtain ⟨h_step_hyp_55576, h_eq_hyp_9320⟩ := hSC p hp
  obtain ⟨B, A, c, hc, hBA, diff_det_eq_of_matrix_lem_6⟩ := h_step_hyp_23480 p hp
  choose Q hQ using fun i => (hBA i).2
  have h_coeff_sum_eq_hyp_2 : (X 0 + X 1 : MvPolynomial (Fin 2) (AlgClosureLoc6 p)) ^ p = X 0 ^ p + X 1 ^ p := add_pow_char _ _ _
  refine ⟨fun i => ![B i, -bind₁ ![X 1, X 0] (B i), -bind₁ ![X 1, X 0 - X 1] (B i)],
    fun i => ![A i, bind₁ ![X 1, X 0] (A i), bind₁ ![X 1, X 0 - X 1] (Q i)], ?_, ?_, ?_⟩
  · intro i v
    obtain ⟨δ, hB, hA, h1, h2⟩ := (hBA i).1
    have hsum : (X 0 + X 1 : MvPolynomial (Fin 2) (AlgClosureLoc6 p)).IsHomogeneous 1 :=
      (isHomogeneous_X _ 0).add (isHomogeneous_X _ 1)
    have hg : ((X 0 + X 1 : MvPolynomial (Fin 2) (AlgClosureLoc6 p)) ^ p).IsHomogeneous p := by
      have h := hsum.pow p
      rwa [one_mul] at h
    have hg0 : (X 0 + X 1 : MvPolynomial (Fin 2) (AlgClosureLoc6 p)) ^ p ≠ 0 := by
      apply pow_ne_zero
      intro h
      have h' := congrArg (eval ![1, 0]) h
      simp at h'
    have h_step_hyp_16638 : (Q i).IsHomogeneous δ := by
      refine witt_subspace_prop_of_mvpoly_poly_lem_208 hg hg0 ?_
      rw [← hQ i]
      have h3 := (isHomogeneous_X_pow (R := AlgClosureLoc6 p) (1 : Fin 2) p).mul hA
      have h4 := hB.mul h_step_hyp_55576
      rw [add_comm δ p] at h4
      exact h3.sub h4
    fin_cases v
    · exact ⟨δ, hB, hA, h1, h2⟩
    · exact ⟨δ, (witt_subspace_prop_of_mvpoly_poly_lem_324 hB mvpoly_poly_eq_lem_140).neg, witt_subspace_prop_of_mvpoly_poly_lem_324 hA mvpoly_poly_eq_lem_140, h1, h2⟩
    · exact ⟨δ, (witt_subspace_prop_of_mvpoly_poly_lem_324 hB polynomial_rings_prop_of_mvpoly_poly_lem_832).neg, witt_subspace_prop_of_mvpoly_poly_lem_324 h_step_hyp_16638 polynomial_rings_prop_of_mvpoly_poly_lem_832, h1, h2⟩
  · intro S _ _ a b i v
    fin_cases v
    · rfl
    · change mvpoly_poly_finrank_eq_zero_lem (-bind₁ ![X 1, X 0] (B i)) (bind₁ ![X 1, X 0] (A i)) b a = mvpoly_poly_finrank_eq_zero_lem (B i) (A i) a b
      simp only [mvpoly_poly_finrank_eq_zero_lem, matrix_linear_eq_lem_8932, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_neg, mvpoly_poly_eq_lem_1166]
      ring
    · change mvpoly_poly_finrank_eq_zero_lem (-bind₁ ![X 1, X 0 - X 1] (B i)) (bind₁ ![X 1, X 0 - X 1] (Q i)) (a + b) a =
        mvpoly_poly_finrank_eq_zero_lem (B i) (A i) a b
      have matrix_linear_le_lem_250 := ((h_eq_hyp_9320 S a b).1)
      have hF : (a.coeff 0 + b.coeff 0) ^ p = a.coeff 0 ^ p + b.coeff 0 ^ p := by
        have h := congrArg (aeval ![a.coeff 0, b.coeff 0]) h_coeff_sum_eq_hyp_2
        simpa using h
      have h_eq_hyp_7032 := congrArg (aeval ![a.coeff 0, b.coeff 0]) (hQ i)
      simp only [map_sub, map_mul, map_pow, map_add, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons] at h_eq_hyp_7032
      simp only [mvpoly_poly_finrank_eq_zero_lem, matrix_linear_eq_lem_8932, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_neg, polynomial_rings_eq_of_mvpoly_poly_lem_1272,
        WittVector.add_coeff_zero, add_sub_cancel_left, matrix_linear_le_lem_250]
      linear_combination (-(aeval ![a.coeff 0, b.coeff 0] (B i)) * a.coeff 1) * hF - a.coeff 0 ^ p * h_eq_hyp_7032
  · intro a b hu
    by_contra coeff_ne_zero_of_val_lem
    push_neg at coeff_ne_zero_of_val_lem
    have ha : IsUnit a := isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hu)
    have hb : IsUnit b := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hu)
    have hab : IsUnit (a + b) := isUnit_of_mul_isUnit_right hu
    have ha0 : a.coeff 0 ≠ 0 := (ha.map (WittVector.constantCoeff (p := p) (R := AlgClosureLoc6 p))).ne_zero
    have polynomial_rings_eq_lem_496 : b.coeff 0 ≠ 0 := (hb.map (WittVector.constantCoeff (p := p) (R := AlgClosureLoc6 p))).ne_zero
    have h_eq_hyp_1056 : a.coeff 0 + b.coeff 0 ≠ 0 := by
      have h := (hab.map (WittVector.constantCoeff (p := p) (R := AlgClosureLoc6 p))).ne_zero
      rwa [WittVector.constantCoeff_apply, WittVector.add_coeff_zero] at h
    have e0 := coeff_ne_zero_of_val_lem 0
    have e1 := coeff_ne_zero_of_val_lem 1
    simp only [mvpoly_poly_finrank_eq_zero_lem, Matrix.cons_val_zero] at e0 e1
    have h_step_hyp_42908 := congrArg (aeval ![a.coeff 0, b.coeff 0]) diff_det_eq_of_matrix_lem_6
    simp only [map_sub, map_mul, map_pow, map_add, aeval_X, aeval_C, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Algebra.algebraMap_self, RingHom.id_apply] at h_step_hyp_42908
    have hz : a.coeff 0 ^ p * b.coeff 0 ^ p * c * (a.coeff 0 + b.coeff 0) ^ p = 0 := by
      linear_combination (aeval ![a.coeff 0, b.coeff 0] (B 1)) * e0 - (aeval ![a.coeff 0, b.coeff 0] (B 0)) * e1 -
        (a.coeff 0 ^ p * b.coeff 0 ^ p) * h_step_hyp_42908
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ha0) (pow_ne_zero _ polynomial_rings_eq_lem_496)) hc) (pow_ne_zero _ h_eq_hyp_1056) hz

end Arithmetic2.Flat.CoreArithmeticNs6
