import Proofs.ArtinGalois.ArtinGaloisNs2840Matrix798
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option pp.maxSteps 9

namespace ArtinGaloisNs2890.ArtinGaloisNs2840
open MvPolynomial hiding funext
open IntermediateField Matrix ArtinGaloisNs3042
noncomputable section

variable {k ι Ω : Type} [Field k] [IsAlgClosed k] [CharZero k] [Fintype ι] [DecidableEq ι] {d : ℕ} {F : ι → MvPolynomial ι k}
omit [IsAlgClosed k] [CharZero k] [Fintype ι] [DecidableEq ι] in
theorem mvpoly_poly_submodule_exists_lem_2 {P : MvPolynomial ι k} {n : ℕ} (h : P.IsHomogeneous n) : homogeneousComponent n P = P :=
  (homogeneousComponent_of_mem ((mem_homogeneousSubmodule n P).2 h)).trans (if_pos rfl)
omit [IsAlgClosed k] [CharZero k] [DecidableEq ι] in
theorem mvpoly_poly_matrix_mem_lem {n : ℕ} (h : ArtinGaloisNs82 (n + 1) F) (B w : Matrix ι ι (MvPolynomial ι k)) (c : k) (ideal_norm_ideal_iff_lem : w ∈ CombinatoricsGraphNs194 X)
    (hB : ∀ i j, (B i j).IsHomogeneous ((n + 1) * 2)) (e : w.map (bind₁ F) = B + c • (matrix_linear_ne_zero_lem_760 F * w * (matrix_linear_ne_zero_lem_760 F)ᵀ)) :
    ∃ w : Matrix ι ι (MvPolynomial ι k), (∀ i j, (w i j).IsHomogeneous 2) ∧ w ∈ CombinatoricsGraphNs194 X ∧
      w.map (bind₁ F) = B + c • (matrix_linear_ne_zero_lem_760 F * w * (matrix_linear_ne_zero_lem_760 F)ᵀ) := by
  have polynomial_rings_eq_of_mvpoly_poly_lem_1282 : ∀ i j, (matrix_linear_ne_zero_lem_760 F i j).IsHomogeneous n := fun i j => (h.hom i).pderiv
  refine ⟨of fun i j => homogeneousComponent 2 (w i j), fun i j => homogeneousComponent_isHomogeneous _ _,
    ⟨fun i j => ?_, fun i j l => ?_⟩, Matrix.ext fun i j => ?_⟩
  · rw [of_apply, of_apply, ideal_norm_ideal_iff_lem.1 i j, map_neg]
  · have : homogeneousComponent (1 + 2) (X i * w j l + X l * w i j) = homogeneousComponent (1 + 2) (X j * w i l) := by
      rw [ideal_norm_ideal_iff_lem.2 i j l]
    rw [map_add, matrix_linear_eq_of_mvpoly_poly_lem_232 (isHomogeneous_X k i), matrix_linear_eq_of_mvpoly_poly_lem_232 (isHomogeneous_X k l), matrix_linear_eq_of_mvpoly_poly_lem_232 (isHomogeneous_X k j)] at this
    exact this
  · have e1 : bind₁ F (w i j) = _ := (congrFun₂ e i j).trans (artinGaloisDef_934 c _ _ _ i j)
    rw [artinGaloisDef_934, Matrix.map_apply, of_apply, ← h.IsPolyCoeffNatDegNeZeroPred, e1, map_add, mvpoly_poly_submodule_exists_lem_2 (hB i j), map_smul, map_sum]
    refine congrArg (fun t => B i j + c • t) (Finset.sum_congr rfl fun b _ => ?_)
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show (n + 1) * 2 = n + n + 2 by ring]
    exact matrix_linear_eq_of_mvpoly_poly_lem_232 ((polynomial_rings_eq_of_mvpoly_poly_lem_1282 i a).mul (polynomial_rings_eq_of_mvpoly_poly_lem_1282 j b)) _ 2
omit [IsAlgClosed k] in
theorem mvpoly_poly_eq_lem_1644 [Nonempty ι] (w : Matrix ι ι (MvPolynomial ι k)) (mvpoly_poly_weighted_homog_le_lem_2 : ∀ i j, (w i j).IsHomogeneous 2) (ideal_norm_ideal_iff_lem : w ∈ CombinatoricsGraphNs194 X) :
    ∃ η : ι → MvPolynomial ι k, (∀ i, (η i).IsHomogeneous 1) ∧ w = matrixDef_798 X η := by
  have n0 : (Fintype.card ι : k) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have linear_recurrence_eq_lem_486 : ∀ (a : ι) (u : ι → MvPolynomial ι k), ∑ i, pderiv i (X a * u i) = X a * ∑ i, pderiv i (u i) + u a := fun a u => by
    simp only [Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, pderiv_X, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
  refine ⟨fun j => (Fintype.card ι : k)⁻¹ • ∑ i, pderiv i (w i j), fun j => (homogeneousSubmodule ι k 1).smul_mem _
    (Submodule.sum_mem _ fun i _ => (mvpoly_poly_weighted_homog_le_lem_2 i j).pderiv), Matrix.ext fun j l => ?_⟩
  have linear_recurrence_eq_lem_500 : ∑ i, pderiv i (X i * w j l) = 2 * w j l + (Fintype.card ι : MvPolynomial ι k) * w j l := by
    simp only [Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, pderiv_X_self, mul_one, (mvpoly_poly_weighted_homog_le_lem_2 j l).sum_X_mul_pderiv,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_ofNat]
  have linear_recurrence_eq_lem_320 : ∑ i, pderiv i (X i * w j l) + ∑ i, pderiv i (X l * w i j) = ∑ i, pderiv i (X j * w i l) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← map_add, ideal_norm_ideal_iff_lem.2 i j l]
  rw [linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_486 l fun i => w i j, linear_recurrence_eq_lem_486 j fun i => w i l] at linear_recurrence_eq_lem_320
  have linear_recurrence_eq_lem_844 : w l j = -w j l := ideal_norm_ideal_iff_lem.1 j l
  rw [matrix_ne_zero_lem_4, mul_smul_comm, smul_mul_assoc, ← smul_sub, eq_inv_smul_iff₀ n0, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  linear_combination linear_recurrence_eq_lem_320 - linear_recurrence_eq_lem_844
theorem mvpoly_poly_eq_lem_1354 [Nontrivial ι] {n : ℕ} (h : ArtinGaloisNs82 (n + 1) F) (B η : ι → MvPolynomial ι k) (hB : ∀ i, (B i).IsHomogeneous (n + 1))
    (h1 : ∀ i, (η i).IsHomogeneous 1) (e : (matrixDef_798 X η).map (bind₁ F) = matrixDef_798 F (B + matrix_linear_ne_zero_lem_760 F *ᵥ η)) :
    ∃ η : ι → MvPolynomial ι k, (∀ i, (η i).IsHomogeneous 1) ∧ ∀ i, B i + (matrix_linear_ne_zero_lem_760 F *ᵥ η) i = bind₁ F (η i) := by
  have polynomial_rings_eq_of_mvpoly_poly_lem_1282 : ∀ i j, (matrix_linear_ne_zero_lem_760 F i j).IsHomogeneous n := fun i j => (h.hom i).pderiv
  obtain ⟨G, hG⟩ : ∃ G : ι → MvPolynomial ι k, ∀ i, G i = B i + (matrix_linear_ne_zero_lem_760 F *ᵥ η) i - bind₁ F (η i) := ⟨_, fun _ => rfl⟩
  have g1 : ∀ i j, F i * G j = G i * F j := fun i j => by
    have := congrFun₂ e i j
    simp only [Matrix.map_apply, matrix_ne_zero_lem_4, map_sub, map_mul, bind₁_X_right, Pi.add_apply] at this
    rw [hG, hG]
    linear_combination -this
  obtain ⟨i, j, mvpolyPolyAbsDef_78⟩ := exists_pair_ne ι
  have c := h.core_arithmetic_eq_of_prime_lem_4 (a := X i) (b := X j) ((X_prime (i := i)).irreducible.isRelPrime_iff_not_dvd.2 (mt X_dvd_X.1 mvpolyPolyAbsDef_78))
  rw [bind₁_X_right, bind₁_X_right] at c
  obtain ⟨r, hr⟩ : F i ∣ G i := c.dvd_of_dvd_mul_right ⟨_, (g1 i j).symm⟩
  have polyDef_88 : (G i).IsHomogeneous (n + 1 + 0) := by
    have a1 : ((matrix_linear_ne_zero_lem_760 F *ᵥ η) i).IsHomogeneous (n + 1) :=
      IsHomogeneous.sum Finset.univ (fun l => matrix_linear_ne_zero_lem_760 F i l * η l) _ fun l _ => (polynomial_rings_eq_of_mvpoly_poly_lem_1282 i l).mul (h1 l)
    have a2 := (h1 i).aeval F h.hom
    rw [mul_one] at a2
    rw [hG]
    exact ((hB i).add a1).sub a2
  have g2 := matrix_linear_eq_of_mvpoly_poly_lem_232 (h.hom i) r 0
  rw [← hr, mvpoly_poly_submodule_exists_lem_2 polyDef_88, homogeneousComponent_zero] at g2
  have n1 : (n : k) ≠ 0 := Nat.cast_ne_zero.2 (by have := h.two; omega)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : k, r.coeff 0 = ρ * n := ⟨r.coeff 0 / n, (div_mul_cancel₀ _ n1).symm⟩
  rw [hρ] at g2
  have linear_recurrence_eq_lem_96 : F i ≠ 0 := by
    have := h.matrix_linear_ne_zero_of_matrix_lem_2 (X_ne_zero i)
    rwa [bind₁_X_right] at this
  refine ⟨η - ρ • (X : ι → MvPolynomial ι k), fun l => (homogeneousSubmodule ι k 1).sub_mem (h1 l)
    (Submodule.smul_mem _ _ (isHomogeneous_X k l)), fun l => ?_⟩
  have coreArithmeticDef_2204 : G l = C (ρ * n) * F l := mul_left_cancel₀ linear_recurrence_eq_lem_96 (by rw [g1 i l, g2, mul_assoc])
  rw [hG] at coreArithmeticDef_2204
  rw [mulVec_sub, mulVec_smul, matrix_deriv_exists_of_mvpoly_poly_lem h.hom]
  simp only [Pi.sub_apply, Pi.smul_apply, map_sub, map_smul, bind₁_X_right]
  simp only [smul_eq_C_mul, map_mul, map_add, map_one, Nat.cast_succ] at coreArithmeticDef_2204 ⊢
  linear_combination coreArithmeticDef_2204
theorem ArtinGaloisNs82.witt_subspace_eq_of_mvpoly_poly_lem [Nontrivial ι] (h : ArtinGaloisNs82 d F) (B : ι → MvPolynomial ι k) (hB : ∀ i, (B i).IsHomogeneous d)
    (w : Matrix ι ι (MvPolynomial ι k)) (ideal_norm_ideal_iff_lem : w ∈ CombinatoricsGraphNs194 X) (e : w.map (bind₁ F) = matrixDef_798 F B + (d : k)⁻¹ • (matrix_linear_ne_zero_lem_760 F * w * (matrix_linear_ne_zero_lem_760 F)ᵀ)) :
    ∃ η : ι → MvPolynomial ι k, (∀ i, (η i).IsHomogeneous 1) ∧ ∀ i, B i + (matrix_linear_ne_zero_lem_760 F *ᵥ η) i = bind₁ F (η i) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by have := h.two; omega⟩
  obtain ⟨w, mvpoly_poly_weighted_homog_le_lem_2, ideal_norm_ideal_iff_lem, e⟩ := mvpoly_poly_matrix_mem_lem h _ w _ ideal_norm_ideal_iff_lem (fun i j => by
    rw [mul_two, matrix_ne_zero_lem_4]
    exact ((h.hom i).mul (hB j)).sub ((hB i).mul (h.hom j))) e
  obtain ⟨η, h1, rfl⟩ := mvpoly_poly_eq_lem_1644 w mvpoly_poly_weighted_homog_le_lem_2 ideal_norm_ideal_iff_lem
  exact mvpoly_poly_eq_lem_1354 h B η hB h1 (e.trans (artin_galois_eq_of_matrix_lem_74 n.succ_ne_zero (matrix_deriv_exists_of_mvpoly_poly_lem h.hom) B η))

end
end ArtinGaloisNs2890.ArtinGaloisNs2840
