import Proofs.Derivation.DerivationMvpolyLaurentEq2

noncomputable section

open scoped LaurentSeries
open MvPolynomial Matrix

namespace aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3344.AuxNs1996.AuxNs6284
open aux_sym_5167.aux_sym_7962.AuxNs1513

variable {R : Type} [CommRing R]

theorem matrix_eq_lem_255 (M : Matrix (Fin 3) (Fin 3) R) (u v : Fin 3 → R) :
    (M *ᵥ u) ⨯₃ (M *ᵥ v) = M.adjugateᵀ *ᵥ (u ⨯₃ v) := by
  ext i
  fin_cases i <;>
    simp [cross_apply, mulVec, dotProduct, Fin.sum_univ_three, adjugate_fin_three] <;> ring

theorem mvpoly_aeval_lem_20 {σ τ : Type} [Fintype σ] (P : MvPolynomial σ R) (v : σ → MvPolynomial τ R)
    (i : τ) : pderiv i (aeval v P) = ∑ j, pderiv i (v j) * aeval v (pderiv j P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_add, map_add, mul_add]
  | mul_X p n hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, pderiv_X, map_add,
      mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    simp [Pi.single_apply]
    rw [mul_comm]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

private theorem laurent_alg_hom_eq_lem_28 (r : R) : algebraMap R R⸨X⸩ r = HahnSeries.single 0 r := by
  simp [HahnSeries.algebraMap_apply']

private theorem alg_hom_coeff_eq_lem_8 (r : R) (y : R⸨X⸩) (n : ℤ) :
    (algebraMap R R⸨X⸩ r * y).coeff n = r * y.coeff n := by
  rw [laurent_alg_hom_eq_lem_28, HahnSeries.coeff_single_zero_mul]

private theorem laurent_alg_hom_lem_4 (r : R) (y : R⸨X⸩) :
    LaurentSeries.derivative R (algebraMap R R⸨X⸩ r * y) =
      algebraMap R R⸨X⸩ r * LaurentSeries.derivative R y := by
  rw [laurent_alg_hom_eq_lem_28, HahnSeries.single_zero_mul_eq_smul, HahnSeries.single_zero_mul_eq_smul,
    LinearMap.map_smul]

private theorem laurent_alg_hom_eq_of_matrix_lem (M : Matrix (Fin 3) (Fin 3) R) (X : Fin 3 → R⸨X⸩) (i : Fin 3) (n : ℤ) :
    ((M.map (algebraMap R R⸨X⸩) *ᵥ X) i).coeff n = (M *ᵥ fun j => (X j).coeff n) i := by
  simp only [mulVec, dotProduct, Matrix.map_apply, Fin.sum_univ_three, HahnSeries.coeff_add,
    alg_hom_coeff_eq_lem_8]

private theorem mvpoly_alg_hom_eq_of_matrix_lem {A : Type} [CommRing A] [Algebra R A] (M : Matrix (Fin 3) (Fin 3) R)
    (X : Fin 3 → A) (k : Fin 3) :
    aeval X ((M.map C *ᵥ MvPolynomial.X) k) = (M.map (algebraMap R A) *ᵥ X) k := by
  simp [mulVec, dotProduct, Fin.sum_univ_three]

private theorem mvpoly_alg_hom_eq_of_matrix_lem_2 {A : Type} [CommRing A] [Algebra R A]
    (M : Matrix (Fin 3) (Fin 3) R) (X : Fin 3 → A) (P : AuxNs781 R) :
    aeval X (aeval (M.map C *ᵥ MvPolynomial.X) P) = aeval (M.map (algebraMap R A) *ᵥ X) P := by
  rw [MvPolynomial.aeval_eq_bind₁, MvPolynomial.aeval_bind₁]
  exact congrArg (fun v => aeval v P) (funext fun k => mvpoly_alg_hom_eq_of_matrix_lem M X k)

private theorem mvpoly_eq_of_matrix_lem_3 (M : Matrix (Fin 3) (Fin 3) R) (j k : Fin 3) :
    pderiv k ((M.map C *ᵥ (MvPolynomial.X : Fin 3 → AuxNs781 R)) j) = C (M j k) := by
  fin_cases k <;> simp [mulVec, dotProduct, Fin.sum_univ_three, pderiv_X]

private theorem mvpoly_of_matrix_lem_2 (N : Matrix (Fin 3) (Fin 3) R) (k : Fin 3) :
    ((N.map C *ᵥ (MvPolynomial.X : Fin 3 → AuxNs781 R)) k).IsHomogeneous 1 := by
  simp only [mulVec, dotProduct, Matrix.map_apply, Fin.sum_univ_three]
  exact ((isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)).add (isHomogeneous_C_mul_X _ _)

private theorem laurent_alg_hom_of_matrix_lem {M N : Matrix (Fin 3) (Fin 3) R} (hNM : N * M = 1)
    {X : Fin 3 → R⸨X⸩} {y : R⸨X⸩} (hy : AuxNs19 X y) :
    AuxNs19 (M.map (algebraMap R R⸨X⸩) *ᵥ X) y := by
  intro l hl
  obtain ⟨n, H, hH, h⟩ := hy (Mᵀ *ᵥ l) (by
    rw [← hl]
    simp only [laurent_alg_hom_eq_of_matrix_lem]
    simp only [mulVec, dotProduct, transpose_apply, Fin.sum_univ_three]
    ring)
  refine ⟨n, aeval (N.map C *ᵥ MvPolynomial.X) H, ?_, ?_⟩
  · have h1 := hH.aeval _ (mvpoly_of_matrix_lem_2 N)
    rwa [one_mul] at h1
  · rw [mvpoly_alg_hom_eq_of_matrix_lem_2, mulVec_mulVec, ← Matrix.map_mul, hNM,
      Matrix.map_one _ (map_zero _) (map_one _), one_mulVec, ← h]
    congr 2
    simp only [mulVec, dotProduct, transpose_apply, Matrix.map_apply, Fin.sum_univ_three,
      ← HahnSeries.single_zero_mul_eq_smul, laurent_alg_hom_eq_lem_28, ← HahnSeries.C_apply, map_add,
      map_mul]
    ring

private theorem laurent_alg_hom_eq_lem_32 (M : GL (Fin 3) R) (X : Fin 3 → R⸨X⸩) :
    aux_decl_46 (M.1.map (algebraMap R R⸨X⸩) *ᵥ X) = aux_decl_46 X := by
  unfold aux_decl_46
  congr 1
  ext y
  constructor
  · intro hy
    have := laurent_alg_hom_of_matrix_lem (M := (M⁻¹ : GL (Fin 3) R).1) (N := M.1) (Units.mul_inv M) hy
    rwa [mulVec_mulVec, ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _),
      one_mulVec] at this
  · exact laurent_alg_hom_of_matrix_lem (Units.inv_mul M)

theorem laurent_alg_hom_eq_of_mvpoly_lem_2 (G G' : AuxNs781 R) (x : Fin 3 → R) (X : Fin 3 → R⸨X⸩)
    (ρ : R⸨X⸩) (hb : laurentDef_15 G x X ρ) (M : GL (Fin 3) R) (c : Rˣ)
    (hG : G = C (c : R) * aeval (M.1.map C *ᵥ MvPolynomial.X) G') :
    aux_decl_46 (M.1.map (algebraMap R R⸨X⸩) *ᵥ X) = aux_decl_46 X ∧
      ∃ ρ', laurentDef_15 G' (M.1 *ᵥ x) (M.1.map (algebraMap R R⸨X⸩) *ᵥ X) ρ' := by
  refine ⟨laurent_alg_hom_eq_lem_32 M X, ?_⟩
  obtain ⟨h0, hc, h_step_54782, h_step_45238, h_step_9400⟩ := hb
  have h_step_52789 : aeval X G = algebraMap R R⸨X⸩ c * aeval (M.1.map (algebraMap R R⸨X⸩) *ᵥ X) G' := by
    rw [hG, map_mul, aeval_C, mvpoly_alg_hom_eq_of_matrix_lem_2]
  have h_step_31858 : aux_sym_5438 G X = algebraMap R R⸨X⸩ c •
      ((M.1.map (algebraMap R R⸨X⸩))ᵀ *ᵥ aux_sym_5438 G' (M.1.map (algebraMap R R⸨X⸩) *ᵥ X)) := by
    funext k
    simp only [aux_sym_5438, Pi.smul_apply, smul_eq_mul]
    rw [hG, pderiv_C_mul, mvpoly_aeval_lem_20]
    simp only [mvpoly_eq_of_matrix_lem_3, map_mul, aeval_C, map_sum, mvpoly_alg_hom_eq_of_matrix_lem_2]
    simp only [mulVec, dotProduct, transpose_apply, Matrix.map_apply]
    rfl
  have aux_sym_2511 : (fun i => LaurentSeries.derivative R ((M.1.map (algebraMap R R⸨X⸩) *ᵥ X) i)) =
      M.1.map (algebraMap R R⸨X⸩) *ᵥ fun i => LaurentSeries.derivative R (X i) := by
    funext i
    simp only [mulVec, dotProduct, Matrix.map_apply, map_sum, laurent_alg_hom_lem_4]
  have aux_sym_6395 : IsUnit M.1.det := isUnit_det_of_left_inverse (Units.inv_mul M)
  refine ⟨algebraMap R R⸨X⸩ ((c : R) * M.1.det) * ρ, ?_, fun i => ?_, fun n hn => ?_, ?_, ?_⟩
  · have h1 := congrArg (algebraMap R R⸨X⸩ (↑c⁻¹ : R) * ·) (h_step_52789.symm.trans h0)
    simpa [← mul_assoc, ← map_mul] using h1
  · refine ⟨?_, fun n hn => ?_⟩
    · rw [laurent_alg_hom_eq_of_matrix_lem]
      congr 1
      funext j
      exact (hc j).1
    · rw [laurent_alg_hom_eq_of_matrix_lem]
      have h2 : (fun j => (X j).coeff n) = 0 := funext fun j => (hc j).2 n hn
      rw [h2, mulVec_zero]
      rfl
  · rw [alg_hom_coeff_eq_lem_8, h_step_54782 n hn, mul_zero]
  · rw [alg_hom_coeff_eq_lem_8]
    exact (c.isUnit.mul aux_sym_6395).mul h_step_45238
  · rw [aux_sym_2511, matrix_eq_lem_255, h_step_9400, h_step_31858, mulVec_smul, mulVec_smul, mulVec_mulVec, ← transpose_mul,
      mul_adjugate, transpose_smul, transpose_one, smul_mulVec, one_mulVec, smul_smul,
      smul_smul]
    congr 1
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, map_mul]
    ring

end aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3344.AuxNs1996.AuxNs6284
