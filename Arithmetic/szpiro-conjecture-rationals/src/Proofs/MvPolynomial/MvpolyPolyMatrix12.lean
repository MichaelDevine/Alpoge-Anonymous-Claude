module

public import Proofs.Polynomial.PolyFinsetSumEq
public import Proofs.Matrix.MatrixDetSubmoduleIff

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
namespace AuxNs1156
open aux_sym_10020 AuxNs355 aux_sym_10033 AuxStruct26.Sub aux_sym_3844
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {n : ℕ}

abbrev AuxNs2070 (K : Type) [Field K] : Type := MvPolynomial (Fin 3) K
def aux_sym_378 (l : Fin 3 → K) : AuxNs2070 K := ∑ i, MvPolynomial.C (l i) * MvPolynomial.X i
def matrixProdDef_3 (g : Matrix (Fin 3) (Fin 3) K) (m : Fin 3 → ℕ) : AuxNs2070 K := ∏ r, aux_sym_378 (g r) ^ m r
def aux_sym_176 (K : Type) [Field K] (m : Fin 3 → ℕ) : AuxNs2070 K := ∏ r, MvPolynomial.X r ^ m r
def matrixCoeffFinsuppDef {ι : Type} (f : ι → AuxNs2070 K) (n : ℕ) : Matrix (aux_sym_87 n) ι K := fun m j =>
  (f j).coeff (Finsupp.equivFunOnFinite.symm m.1)

theorem eq_of_matrix_lem_772 (g : Matrix (Fin 3) (Fin 3) K) (n : ℕ) : mvpolyMatrixCoeffDef_2 g n = matrixCoeffFinsuppDef (fun m : aux_sym_87 n => matrixProdDef_3 g m.1) n :=
  rfl

theorem aux_eq_lem_2432 (m : aux_sym_87 n) : m.1 0 + m.1 1 + m.1 2 = n := by
  simpa [Fin.sum_univ_three] using (Finset.mem_piAntidiag.1 m.2).1

theorem aux_eq_lem_481 (m : Fin 3 → ℕ) : aux_sym_176 K m = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm m) 1 := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  simp [aux_sym_176]

theorem aux_lem_8277 (l : Fin 3 → K) : (aux_sym_378 l).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => MvPolynomial.isHomogeneous_C_mul_X _ i

theorem aux_lem_32041 (l : Fin 3 → K) (j : ℕ) : (aux_sym_378 l ^ j).IsHomogeneous j := by
  simpa using (aux_lem_8277 l).pow j

theorem of_matrix_lem_14 (g : Matrix (Fin 3) (Fin 3) K) (m : aux_sym_87 n) : (matrixProdDef_3 g m.1).IsHomogeneous n := by
  have h := MvPolynomial.IsHomogeneous.prod Finset.univ (fun r => aux_sym_378 (g r) ^ m.1 r) m.1
    fun r _ => aux_lem_32041 (g r) _
  rwa [(Finset.mem_piAntidiag.1 m.2).1] at h

theorem coeff_sum_eq_lem_26 {F : AuxNs2070 K} (hF : F.IsHomogeneous n) :
    F = ∑ m : aux_sym_87 n, F.coeff (Finsupp.equivFunOnFinite.symm m.1) • aux_sym_176 K m.1 := by
  ext d
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, aux_eq_lem_481, MvPolynomial.coeff_monomial, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Equiv.symm_apply_eq]
  by_cases hd : d.degree = n
  · have hm : (d : Fin 3 → ℕ) ∈ Finset.piAntidiag Finset.univ n := by
      simpa [Finsupp.degree_eq_sum] using hd
    rw [Finset.sum_eq_single (⟨d, hm⟩ : aux_sym_87 n)
      (fun m _ h => ite_eq_right fun e => h (by exact Subtype.ext e)) (by simp)]
    rw [ite_eq_left (by rfl), Finsupp.equivFunOnFinite_symm_coe]
  · rw [hF.coeff_eq_zero hd]
    refine (Finset.sum_eq_zero fun m _ => ite_eq_right fun e => hd ?_).symm
    have := (Finset.mem_piAntidiag.1 m.2).1
    rw [e] at this
    simpa [Finsupp.degree_eq_sum] using this

theorem coeff_finsupp_eq_of_linear_map_lem (T : AuxNs2070 K →ₗ[K] K) {F : AuxNs2070 K} (hF : F.IsHomogeneous n) :
    ∑ m : aux_sym_87 n, T (aux_sym_176 K m.1) * F.coeff (Finsupp.equivFunOnFinite.symm m.1) = T F := by
  conv_rhs => rw [coeff_sum_eq_lem_26 hF]
  simp [mul_comm]

theorem aeval_prod_eq_lem_2 {A : Type} [CommRing A] [Algebra K A] (f : Fin 3 → A) (m : Fin 3 → ℕ) :
    MvPolynomial.aeval f (aux_sym_176 K m) = ∏ r, f r ^ m r := by
  simp [aux_sym_176]

theorem mvpoly_matrix_eq_lem_12 (γ : Matrix (Fin 3) (Fin 3) K) (l : Fin 3 → K) :
    MvPolynomial.aeval (fun r => aux_sym_378 (γ r)) (aux_sym_378 l) = aux_sym_378 (Matrix.vecMul l γ) := by
  simp only [aux_sym_378, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq,
    Matrix.vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem eq_of_matrix_lem_70 (g γ : Matrix (Fin 3) (Fin 3) K) (n : ℕ) : mvpolyMatrixCoeffDef_2 (g * γ) n = mvpolyMatrixCoeffDef_2 γ n * mvpolyMatrixCoeffDef_2 g n := by
  ext m m'
  have h := coeff_finsupp_eq_of_linear_map_lem ((MvPolynomial.lcoeff K (Finsupp.equivFunOnFinite.symm m.1)) ∘ₗ
    (MvPolynomial.aeval fun r => aux_sym_378 (γ r)).toLinearMap) (of_matrix_lem_14 g m')
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, aeval_prod_eq_lem_2, MvPolynomial.lcoeff_apply] at h
  refine Eq.trans ?_ h.symm
  simp only [matrixProdDef_3, map_prod, _root_.map_pow, mvpoly_matrix_eq_lem_12]
  rfl

theorem matrix_eq_lem_334 (n : ℕ) : mvpolyMatrixCoeffDef_2 (1 : Matrix (Fin 3) (Fin 3) K) n = 1 := by
  ext m m'
  have : matrixProdDef_3 (1 : Matrix (Fin 3) (Fin 3) K) m'.1 = aux_sym_176 K m'.1 := by
    simp [matrixProdDef_3, aux_sym_176, aux_sym_378, Matrix.one_apply, apply_ite MvPolynomial.C]
  rw [eq_of_matrix_lem_772, matrixCoeffFinsuppDef, this, aux_eq_lem_481, MvPolynomial.coeff_monomial, Matrix.one_apply]
  exact if_congr ((Equiv.injective _).eq_iff.trans (Subtype.ext_iff.symm.trans eq_comm)) rfl rfl

theorem eq_of_matrix_det_lem_76 {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) (n : ℕ) :
    aux_sym_254 (mvpolyMatrixCoeffDef_2 g n) (⊥ : M.Sub (aux_sym_87 n)) = ⊥ :=
  eq_of_matrix_lem_11 (s := mvpolyMatrixCoeffDef_2 g⁻¹ n) (by rw [← eq_of_matrix_lem_70, Matrix.mul_nonsing_inv g hg.isUnit, matrix_eq_lem_334])

theorem finset_sum_eq_lem_9 (f : ℕ → ℝ) (n : ℕ) :
    ∑ m : aux_sym_87 n, f (m.1 0) = ∑ d ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (d + 1), f j := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun m _ => ⟨m.1 0 + m.1 1, m.1 0⟩)
    (fun a ha => ⟨![a.2, a.1 - a.2, n - a.1], ?_⟩) (fun m _ => ?_) (by simp) (fun m _ => ?_) (fun a ha => ?_)
    fun _ _ => rfl
  · simp only [Finset.mem_sigma, Finset.mem_range] at ha
    simp only [Finset.mem_piAntidiag, Fin.sum_univ_three, Finset.mem_univ, implies_true, and_true]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    omega
  · have := aux_eq_lem_2432 m
    simp only [Finset.mem_sigma, Finset.mem_range]
    omega
  · have := aux_eq_lem_2432 m
    ext r
    fin_cases r <;> simp
    omega
  · simp only [Finset.mem_sigma, Finset.mem_range] at ha
    obtain ⟨d, j⟩ := a
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Sigma.mk.injEq, heq_eq_eq, and_true] at ha ⊢
    omega

theorem card_eq_lem_79 (n : ℕ) : (Fintype.card (aux_sym_87 n) : ℝ) = ((n + 2).choose 2 : ℕ) := by
  have h := finset_sum_eq_lem_9 (fun _ => 1) n
  simp only [Finset.sum_const, Finset.card_univ, Finset.card_range, nsmul_eq_mul, mul_one] at h
  rw [h, Nat.cast_choose_two]
  push_cast
  rw [Finset.sum_add_distrib, finset_sum_eq_lem_132]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

theorem eq_of_matrix_det_lem_70 {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ} (hz : AuxNs2652 z R)
    (hn : 2 * R ≤ n + 1) :
    aux_sym_6360 (⊤ : M.Sub (aux_sym_87 n)) - aux_sym_6360 (matrixDef_254 g z R n) = (n + 1) * aux_decl_680 z R - aux_decl_620 z R := by
  have h := aux_lem_23228 hz hn
  rw [← finset_sum_eq_lem_9 fun j => M.aux_sym_127 - aux_sym_6360 (z.step (R - j)), Finset.sum_sub_distrib] at h
  rw [matrixDef_254, AuxNs777.eq_of_matrix_lem_640 (eq_of_matrix_det_lem_76 hg n), sum_eq_lem_866, aux_eq_lem_930]
  simpa using h

end AuxNs1156
end aux_sym_4249.aux_sym_1256
