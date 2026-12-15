import Proofs.CoreArithmetic.Grp
import Proofs.ArtinGalois.ArtinGaloisNs2964ArtinGaloisLe
import Proofs.ArtinGalois.ArtinGaloisNs2408LogHeightFinrank
import Proofs.AbelianHeights.AbelianHeightsNs252MatrixLinearLe
set_option autoImplicit false

noncomputable section
namespace ArtinGaloisNs2964
open ArtinGaloisNs2408 MatrixLinearNs360.EffectiveForm Height MvPolynomial
namespace AbelianHeightsNs252
section
variable {K κ : Type} [Field K] [Fintype κ] (w : κ → K) (v : AbsoluteValue K ℝ) {g : ℕ} {P : MvPolynomial κ ℤ}
theorem artin_galois_mem_of_mvpoly_poly_lem_12 (h : Bounded2 g P) : v (eval₂ (Int.castRingHom K) w P) ≤ 2 ^ g * IsMatrixLinearLePred76 w v ^ g :=
  (matrix_linear_prop_of_mvpoly_poly_lem_276 w v P).trans (mul_le_mul (by exact_mod_cast h.2) (pow_le_pow_right₀ (mvpoly_poly_supp_le_lem_108 w v) h.1)
    (pow_nonneg (zero_le_one.trans (mvpoly_poly_supp_le_lem_108 w v)) _) (by positivity))
theorem matrix_linear_prop_of_matrix_det_lem_96 (n : IsNonarchimedean v) (h : Bounded2 g P) : v (eval₂ (Int.castRingHom K) w P) ≤ IsMatrixLinearLePred76 w v ^ g :=
  (polynomial_rings_eq_of_mvpoly_poly_lem_288 w v n P).trans (pow_le_pow_right₀ (mvpoly_poly_supp_le_lem_108 w v) h.1)
end
variable (K : ArtinGaloisNs3042.WittSubspaceNs70) {κ : Type} [Fintype κ]
theorem finrank_lt_lem_46 : (0 : ℝ) < Module.finrank ℚ K.F := Nat.cast_pos.2 (by have := K.fin; exact Module.finrank_pos)
theorem log_height_finrank_sum_le_lem : (totalWeight K.F : ℝ) = Module.finrank ℚ K.F := congrArg Nat.cast (NumberField.totalWeight_eq_finrank K.F)
theorem val_iff_lem_160 {a : K.F} {w : κ → K.F} {k e : ℕ} (h : logHeight₁ a ≤ k * totalWeight K.F + e * ∑ l, logHeight₁ (w l)) :
    log_height_finrank_eq_lem a ≤ k + e * ∑ l, log_height_finrank_eq_lem (w l) := by
  simp only [ArtinGaloisNs1898.log_height_finrank_lt_lem_6 K]
  rw [← Finset.sum_div, div_le_iff₀ (finrank_lt_lem_46 K), add_mul, mul_assoc, div_mul_cancel₀ _ (finrank_lt_lem_46 K).ne', ← log_height_finrank_sum_le_lem]
  exact h
theorem add (a b : K.F) : log_height_finrank_eq_lem (a + b : K.F) ≤ log_height_finrank_eq_lem a + log_height_finrank_eq_lem b + 1 := by
  have := div_le_div_of_nonneg_right (logHeight₁_add_le a b) (finrank_lt_lem_46 K).le
  rw [add_div, add_div, ← ArtinGaloisNs1898.log_height_finrank_lt_lem_6 K, ← ArtinGaloisNs1898.log_height_finrank_lt_lem_6 K, ← ArtinGaloisNs1898.log_height_finrank_lt_lem_6 K, log_height_finrank_sum_le_lem, mul_div_cancel_left₀ _ (finrank_lt_lem_46 K).ne'] at this
  linarith [Real.log_two_lt_d9]
omit [Fintype κ] in
theorem mvpoly_poly_eq_lem_4 (w : κ → K.F) : (aeval fun l => (w l : AlgebraicNumbers) : MvPolynomial κ ℤ →ₐ[ℤ] AlgebraicNumbers).toRingHom =
    (algebraMap K.F AlgebraicNumbers).comp (eval₂Hom (Int.castRingHom K.F) w) :=
  ringHom_ext' (Subsingleton.elim _ _) fun l =>
    (aeval_X (R := ℤ) (fun l => (w l : AlgebraicNumbers)) l).trans (congrArg (algebraMap K.F AlgebraicNumbers) (eval₂_X (Int.castRingHom K.F) w l)).symm
theorem lift (a : AlgebraicNumbers) (w : κ → AlgebraicNumbers) : ∃ (K : ArtinGaloisNs3042.WittSubspaceNs70) (a' : K.F) (w' : κ → K.F), a = a' ∧ w = fun l => (w' l : AlgebraicNumbers) :=
  ⟨.gen fun o : Option κ => o.elim a w, ⟨a, ArtinGaloisNs3042.WittSubspaceNs70.witt_subspace_mem_lem_370 (fun o : Option κ => o.elim a w) none⟩,
    fun l => ⟨w l, ArtinGaloisNs3042.WittSubspaceNs70.witt_subspace_mem_lem_370 (fun o : Option κ => o.elim a w) (some l)⟩, rfl, rfl⟩
end AbelianHeightsNs252
open AbelianHeightsNs252
theorem artin_galois_eq_lem_5498 : ComplexAnalyticNs108 := by
  refine ⟨fun a b => ⟨ArtinGaloisNs3042.witt_subspace_le_lem_930 _, ?_, ArtinGaloisNs1898.artin_galois_le_lem_814 a b, ArtinGaloisNs1898.artin_galois_eq_lem_2660 a⟩, fun κ _ g w => ⟨fun P hP => ?_, fun P a hP h0 ha => ?_⟩⟩
  · exact AbelianHeightsNs252.add (.gen ![a, b]) ⟨a, ArtinGaloisNs3042.WittSubspaceNs70.witt_subspace_mem_lem_370 ![a, b] 0⟩ ⟨b, ArtinGaloisNs3042.WittSubspaceNs70.witt_subspace_mem_lem_370 ![a, b] 1⟩
  · obtain ⟨K, -, w, -, rfl⟩ := AbelianHeightsNs252.lift 0 w
    have := val_iff_lem_160 K (sum_eq_lem_20 w one_ne_zero (eval₂ (Int.castRingHom K.F) w P) g g (fun v => by
      rw [map_one, one_mul]
      exact max_le (artin_galois_mem_of_mvpoly_poly_lem_12 w v hP) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ (mvpoly_poly_supp_le_lem_108 w v)))) fun v n => by
      rw [map_one, one_mul]
      exact max_le (matrix_linear_prop_of_matrix_det_lem_96 w v n hP) (one_le_pow₀ (mvpoly_poly_supp_le_lem_108 w v)))
    exact (congrArg log_height_finrank_eq_lem (RingHom.congr_fun (AbelianHeightsNs252.mvpoly_poly_eq_lem_4 K w) P)).trans_le (this.trans_eq (by ring))
  · obtain ⟨K, a, w, rfl, rfl⟩ := AbelianHeightsNs252.lift a w
    rw [AbelianHeightsNs252.mvpoly_poly_eq_lem_4 K w] at h0 ha
    have p0 : P.map (eval₂Hom (Int.castRingHom K.F) w) ≠ 0 := fun e => h0 (by rw [← Polynomial.map_map, e, Polynomial.map_zero])
    have pa : (P.map (eval₂Hom (Int.castRingHom K.F) w)).eval a = 0 := (map_eq_zero (algebraMap K.F AlgebraicNumbers)).1 (by
      rw [Polynomial.eval_map, Polynomial.hom_eval₂]
      exact ha)
    have dg : (P.map (eval₂Hom (Int.castRingHom K.F) w)).natDegree ≤ 2 ^ g :=
      (Polynomial.natDegree_map_le.trans hP.1).trans Nat.lt_two_pow_self.le
    have := val_iff_lem_160 K (sum_eq_lem_20 w (Polynomial.leadingCoeff_ne_zero.2 p0) a g (g + g) (fun v => by
      rw [pow_add, mul_assoc]
      refine matrix_linear_exists_of_poly_lem v pa (one_le_pow₀ one_le_two) (fun i => ?_) fun f C c h => (core_arithmetic_eq_lem_6146 v _ f h).trans (mul_le_mul_of_nonneg_right ?_ c)
      · rw [Polynomial.coeff_map]
        exact artin_galois_mem_of_mvpoly_poly_lem_12 w v (hP.2 i)
      · rw [Finset.card_range]
        exact_mod_cast dg) fun v n => by
      refine (matrix_linear_exists_of_poly_lem v pa le_rfl (fun i => ?_) fun f C c h => (IsInfPlaceFinPlaceEqPred v n _ f c h).trans_eq (one_mul C).symm).trans_eq (one_mul _)
      rw [Polynomial.coeff_map]
      exact matrix_linear_prop_of_matrix_det_lem_96 w v n (hP.2 i))
    have s : 0 ≤ ∑ l, log_height_finrank_eq_lem (w l) := Finset.sum_nonneg fun l _ => ArtinGaloisNs3042.witt_subspace_le_lem_930 _
    have t := mul_nonneg (Nat.cast_nonneg g : (0 : ℝ) ≤ g) s
    rw [Nat.cast_add] at this
    beta_reduce
    nlinarith
end ArtinGaloisNs2964
