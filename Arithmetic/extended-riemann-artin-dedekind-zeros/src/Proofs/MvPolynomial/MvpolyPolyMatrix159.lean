module
public import Proofs.Polynomial.PolyFinsetSumEq2
public import Proofs.Matrix.MatrixDetFinsetIff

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

theorem eq_of_matrix_lem_772 (g : Matrix (Fin 3) (Fin 3) K) (n : ℕ) : mvpolyMatrixCoeffDef_2 g n = matrixCoeffFinsuppDef (fun m : aux_sym_87 n => matrixProdDef_3 g m.1) n := rfl

theorem aux_eq_lem_2432 (m : aux_sym_87 n) : m.1 0 + m.1 1 + m.1 2 = n := by
  simpa [Fin.sum_univ_three] using (Finset.mem_piAntidiag.1 m.2).1

theorem aux_eq_lem_481 (m : Fin 3 → ℕ) : aux_sym_176 K m = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm m) 1 := by
  simp [aux_sym_176, MvPolynomial.monomial_eq, Finsupp.prod_fintype]

theorem aux_lem_8277 (l : Fin 3 → K) : (aux_sym_378 l).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => MvPolynomial.isHomogeneous_C_mul_X (l i) i

theorem aux_lem_32041 (l : Fin 3 → K) (j : ℕ) : (aux_sym_378 l ^ j).IsHomogeneous j := by simpa using (aux_lem_8277 l).pow j

theorem of_matrix_lem_14 (g : Matrix (Fin 3) (Fin 3) K) (m : aux_sym_87 n) : (matrixProdDef_3 g m.1).IsHomogeneous n := by
  simpa [matrixProdDef_3, Fin.sum_univ_three, aux_eq_lem_2432 m] using
    MvPolynomial.IsHomogeneous.prod Finset.univ _ (fun r => m.1 r) fun r _ => aux_lem_32041 (g r) (m.1 r)

private def finsetFinsuppDef_12 (d : Fin 3 →₀ ℕ) (hd : d.degree = n) : aux_sym_87 n :=
  ⟨fun i => d i, Finset.mem_piAntidiag.2 ⟨by rw [← hd, Finsupp.degree_eq_sum], fun _ _ => Finset.mem_univ _⟩⟩

theorem coeff_sum_eq_lem_26 {F : AuxNs2070 K} (hF : F.IsHomogeneous n) :
    F = ∑ m : aux_sym_87 n, F.coeff (Finsupp.equivFunOnFinite.symm m.1) • aux_sym_176 K m.1 := by
  ext d
  simp only [aux_eq_lem_481, MvPolynomial.smul_monomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hd : d.degree = n
  · rw [Fintype.sum_eq_single (finsetFinsuppDef_12 d hd) fun m hm =>
      ite_eq_right fun h => hm (Subtype.ext (funext fun i => by simp [finsetFinsuppDef_12, ← h]))]
    simp [finsetFinsuppDef_12]
  · rw [hF.coeff_eq_zero hd, eq_comm]
    refine Finset.sum_eq_zero fun m _ => ite_eq_right ?_
    rintro rfl
    exact hd (by simpa [Finsupp.degree_eq_sum] using (Finset.mem_piAntidiag.1 m.2).1)

theorem coeff_finsupp_eq_of_linear_map_lem (T : AuxNs2070 K →ₗ[K] K) {F : AuxNs2070 K} (hF : F.IsHomogeneous n) :
    ∑ m : aux_sym_87 n, T (aux_sym_176 K m.1) * F.coeff (Finsupp.equivFunOnFinite.symm m.1) = T F := by
  conv_rhs => rw [coeff_sum_eq_lem_26 hF]
  simp [map_sum, mul_comm]

theorem aeval_prod_eq_lem_2 {A : Type} [CommRing A] [Algebra K A] (f : Fin 3 → A) (m : Fin 3 → ℕ) :
    MvPolynomial.aeval f (aux_sym_176 K m) = ∏ r, f r ^ m r := by simp [aux_sym_176, map_prod, _root_.map_pow]

theorem mvpoly_matrix_eq_lem_12 (γ : Matrix (Fin 3) (Fin 3) K) (l : Fin 3 → K) :
    MvPolynomial.aeval (fun r => aux_sym_378 (γ r)) (aux_sym_378 l) = aux_sym_378 (Matrix.vecMul l γ) := by
  simp [aux_sym_378, Matrix.vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

private theorem mvpoly_aeval_eq_of_matrix_lem (g γ : Matrix (Fin 3) (Fin 3) K) (a : Fin 3 → ℕ) :
    MvPolynomial.aeval (fun r => aux_sym_378 (γ r)) (matrixProdDef_3 g a) = matrixProdDef_3 (g * γ) a := by
  simp only [matrixProdDef_3, map_prod, _root_.map_pow, mvpoly_matrix_eq_lem_12]; rfl

theorem eq_of_matrix_lem_70 (g γ : Matrix (Fin 3) (Fin 3) K) (n : ℕ) : mvpolyMatrixCoeffDef_2 (g * γ) n = mvpolyMatrixCoeffDef_2 γ n * mvpolyMatrixCoeffDef_2 g n := by
  ext m m'
  rw [Matrix.mul_apply, eq_of_matrix_lem_772, matrixCoeffFinsuppDef, ← mvpoly_aeval_eq_of_matrix_lem, coeff_sum_eq_lem_26 (of_matrix_lem_14 g m'),
    map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, aeval_prod_eq_lem_2, MvPolynomial.coeff_smul, smul_eq_mul, mul_comm]
  rfl

theorem matrix_eq_lem_334 (n : ℕ) : mvpolyMatrixCoeffDef_2 (1 : Matrix (Fin 3) (Fin 3) K) n = 1 := by
  ext m m'
  rw [eq_of_matrix_lem_772, matrixCoeffFinsuppDef, show matrixProdDef_3 1 m'.1 = aux_sym_176 K m'.1 by simp [matrixProdDef_3, aux_sym_176, aux_sym_378, Matrix.one_apply],
    aux_eq_lem_481, MvPolynomial.coeff_monomial, Matrix.one_apply]
  simp only [EmbeddingLike.apply_eq_iff_eq, Subtype.ext_iff, eq_comm]

theorem eq_of_matrix_det_lem_76 {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) (n : ℕ) :
    aux_sym_254 (mvpolyMatrixCoeffDef_2 g n) (⊥ : M.Sub (aux_sym_87 n)) = ⊥ := by
  refine le_antisymm (fun y hy => ?_) bot_le
  have h : aux_sym_47 M.W (mvpolyMatrixCoeffDef_2 g⁻¹ n) (aux_sym_47 M.W (mvpolyMatrixCoeffDef_2 g n) y) = y := by
    rw [aux_sym_2966, ← eq_of_matrix_lem_70, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hg), matrix_eq_lem_334, aux_eq_lem_2299]; rfl
  simpa [show aux_sym_47 M.W (mvpolyMatrixCoeffDef_2 g n) y = 0 from hy] using h.symm

theorem finset_sum_eq_lem_9 (f : ℕ → ℝ) (n : ℕ) :
    ∑ m : aux_sym_87 n, f (m.1 0) = ∑ d ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (d + 1), f j := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun m _ => ⟨m.1 0 + m.1 1, m.1 0⟩)
    (fun x hx => ⟨![x.2, x.1 - x.2, n - x.1], Finset.mem_piAntidiag.2 ⟨?_, fun _ _ => Finset.mem_univ _⟩⟩)
    (fun m _ => ?_) (fun _ _ => Finset.mem_univ _) (fun m _ => ?_) (fun x hx => ?_) fun _ _ => rfl
  · simp [Fin.sum_univ_three] at hx ⊢
    omega
  · have := aux_eq_lem_2432 m
    simp
    omega
  · have := aux_eq_lem_2432 m
    refine Subtype.ext (funext fun k => ?_)
    fin_cases k <;> simp <;> omega
  · simp at hx ⊢
    congr 1
    omega

theorem card_eq_lem_79 (n : ℕ) : (Fintype.card (aux_sym_87 n) : ℝ) = ((n + 2).choose 2 : ℕ) := by
  simpa [← Nat.sum_range_add_choose] using finset_sum_eq_lem_9 (fun _ => (1 : ℝ)) n

theorem eq_of_matrix_det_lem_70 {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ} (hz : AuxNs2652 z R)
    (hn : 2 * R ≤ n + 1) :
    aux_sym_6360 (⊤ : M.Sub (aux_sym_87 n)) - aux_sym_6360 (matrixDef_254 g z R n) = (n + 1) * aux_decl_680 z R - aux_decl_620 z R := by
  rw [show matrixDef_254 g z R n = (aux_sym_3244 fun m : aux_sym_87 n => z.step (R - m.1 0)).map (mvpolyMatrixCoeffDef_2 g n) from rfl,
    AuxNs777.eq_of_matrix_lem_640 (eq_of_matrix_det_lem_76 hg n), sum_eq_lem_866, aux_eq_lem_930, ← Finset.card_univ,
    ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib,
    finset_sum_eq_lem_9 (fun j => M.aux_sym_127 - aux_sym_6360 (z.step (R - j))) n]
  exact_mod_cast aux_lem_23228 hz (q := n + 1) hn

end AuxNs1156
end aux_sym_4249.aux_sym_1256
