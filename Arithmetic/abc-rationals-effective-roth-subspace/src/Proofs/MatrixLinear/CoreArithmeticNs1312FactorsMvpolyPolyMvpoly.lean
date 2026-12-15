import Proofs.ArtinGalois.CoreArithmeticNs1312RenamingWittSubspaceEq
import Proofs.PolynomialRings.CoreArithmeticNs1312ShiftMvpolyPolyProd
import Proofs.CoreArithmetic.CoreArithmeticNs1312CoreArithmeticLt

section

noncomputable section

namespace ExplicitBounds.CoreArithmeticNs1312

open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial ExplicitBounds.WittSubspaceNs1048
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

section Factors

variable {K : Type} [Field K] {d r : ℕ}

private def mvpolyPolyMvpolyDef_248 (h : MvPolynomial (Fin 2) K) (κ δ j : ℕ) (i : Fin d) :
    MvPolynomial (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r × Fin d) K :=
  if j ≤ (i : ℕ) then mvpolyPolyMvpolyDef_128 K d r h i else matrixLinearDef_94 K d r κ δ i

private theorem prod_eq_of_mvpoly_poly_lem_24 (h : MvPolynomial (Fin 2) K) (κ δ j : ℕ) :
    IsMvpolyPolyProdLePred K d r h κ δ j = ∏ i, mvpolyPolyMvpolyDef_248 (r := r) h κ δ j i := by
  simp only [IsMvpolyPolyProdLePred, mvpolyPolyMvpolyDef_248, Finset.prod_ite, not_le]

private theorem prod_mem_of_mvpoly_poly_lem_16 (h : MvPolynomial (Fin 2) K) (κ δ : ℕ) {j : ℕ}
    (hj : j < d) :
    IsMvpolyPolyProdLePred K d r h κ δ j = mvpolyPolyMvpolyDef_128 K d r h ⟨j, hj⟩ *
        ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, mvpolyPolyMvpolyDef_248 (r := r) h κ δ j i ∧
      IsMvpolyPolyProdLePred K d r h κ δ (j + 1) = matrixLinearDef_94 K d r κ δ ⟨j, hj⟩ *
        ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, mvpolyPolyMvpolyDef_248 (r := r) h κ δ j i := by
  simp only [prod_eq_of_mvpoly_poly_lem_24]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d)),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d))]
  refine ⟨by simp [mvpolyPolyMvpolyDef_248], ?_⟩
  congr 1
  · simp [mvpolyPolyMvpolyDef_248]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have coeff_ne_zero_of_val_lem : (i : ℕ) ≠ j := fun e ↦ (Finset.mem_erase.1 hi).1 (Fin.ext e)
  simp only [mvpolyPolyMvpolyDef_248]
  split_ifs <;> first | rfl | omega

private theorem mvpoly_poly_card_le_lem_52 (s : Finset (Fin d)) (y : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r) :
    (∏ i ∈ s, (X (y, i) : MvPolynomial (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r × Fin d) K)).totalDegree ≤ d := by
  refine (totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ ↦ (totalDegree_X _).le).trans ?_
  simpa using s.card_le_univ

private theorem tot_deg_le_of_mvpoly_poly_lem_50 (h : MvPolynomial (Fin 2) K) {δ : ℕ}
    (hh : h.IsHomogeneous δ) (i : Fin d) : (mvpolyPolyMvpolyDef_128 K d r h i).totalDegree ≤ δ := by
  have H : (mvpolyPolyMvpolyDef_128 K d r h i).IsHomogeneous (1 * δ) := by
    rw [mvpolyPolyMvpolyDef_128, aeval_def]
    refine hh.eval₂ _ _ (fun c ↦ isHomogeneous_C _ c) fun k ↦ ?_
    fin_cases k
    · exact isHomogeneous_X _ _
    · exact (isHomogeneous_X _ _).sub (isHomogeneous_X _ _)
  rw [one_mul] at H
  exact H.totalDegree_le

private theorem tot_deg_le_lem_92 (κ δ : ℕ) (i : Fin d) :
    (matrixLinearDef_94 K d r κ δ i).totalDegree ≤
      δ + mvpolyPolyDef_1026 d κ i + mvpolyPolyDef_1026 d κ i * d := by
  refine (totalDegree_mul _ _).trans (add_le_add ((totalDegree_mul _ _).trans
    (add_le_add ?_ ?_)) ?_) <;> refine (totalDegree_pow _ _).trans ?_
  · simp
  · simp
  · exact Nat.mul_le_mul_left _ (mvpoly_poly_card_le_lem_52 _ _)

end Factors

private theorem matrix_linear_mem_of_mvpoly_poly_lem_96 {ι : Type} {p : ℕ}
    [Fact p.Prime] {dep : ι → ℕ} (h0 : ∀ l, 1 ≤ dep l) {K : Type} [Field K]
    (f : MvPolynomial ι K) {N : ℕ} (hf : f.totalDegree ≤ N) : IsPolynomialRingsExistsPred102 p dep K f ∈ IsSubmoduleAbsLePred p dep K 1 N := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha ↦
    witt_subspace_mem_lem_182 (witt_subspace_mem_of_mvpoly_poly_lem_120 h0 (isHomogeneous_monomial _ rfl)) ?_
  exact_mod_cast (le_totalDegree ha).trans hf

private theorem matrix_linear_le_lem_1750 {d : ℕ} (hd : 1 ≤ d) (κ : ℕ) {i j : ℕ} (h : i ≤ j) : Arithmetic2.WittSubspaceNs70.SchemesCurvesNs400 d κ i ≤
    Arithmetic2.WittSubspaceNs70.SchemesCurvesNs400 d κ j :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h)

private theorem matrix_linear_le_lem_690 {d : ℕ} (hd : 1 ≤ d) {r : ℕ} (hr : 2 ≤ r) (s l m κ : ℕ)
    {j : ℕ} (hj : j < d) :
    d * (κ + (d + 1) * Arithmetic2.WittSubspaceNs70.SchemesCurvesNs400 d κ j) + Arithmetic2.WittSubspaceNs70.SchemesCurvesNs400 d κ (j + 1) * d + 3 * Arithmetic2.WittSubspaceNs70.SchemesCurvesNs400 d κ (j +
        1) + κ ≤
      Arithmetic2.WittSubspaceNs70.polynomial_rings_eq_lem_3802 d r s l m κ / 2 := by
  have hG : Arithmetic2.WittSubspaceNs70.SchemesCurvesNs400 d κ (j + 1) = 8 * d * Arithmetic2.WittSubspaceNs70.SchemesCurvesNs400 d κ j := by unfold Arithmetic2.WittSubspaceNs70.SchemesCurvesNs400; ring
  have hκ : κ + 1 ≤ Arithmetic2.WittSubspaceNs70.SchemesCurvesNs400 d κ j := Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
  have IsSumExistsPred28 : 8 * d * (κ + 1) ≤ Arithmetic2.WittSubspaceNs70.SchemesCurvesNs400 d κ (j + 1) := hG ▸ Nat.mul_le_mul_left _ hκ
  have h_le_hyp_6002 := Nat.mul_le_mul_left (50 * d) (matrix_linear_le_lem_1750 hd κ (show j + 1 ≤ d + 1 by omega))
  have h_step_hyp_62032 : 50 * d * Arithmetic2.WittSubspaceNs70.SchemesCurvesNs400 d κ (d + 1) ≤ Arithmetic2.WittSubspaceNs70.polynomial_rings_eq_lem_3802 d r s l m κ / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num), Arithmetic2.WittSubspaceNs70.polynomial_rings_eq_lem_3802]
    calc 50 * d * Arithmetic2.WittSubspaceNs70.SchemesCurvesNs400 d κ (d + 1) * 2 = 100 * d * 1 * Arithmetic2.WittSubspaceNs70.SchemesCurvesNs400 d κ (d + 1) := by ring
      _ ≤ 100 * d * r ^ 4 * (Arithmetic2.WittSubspaceNs70.MatrixLinearNs1090 m * (l + s + 1) + Arithmetic2.WittSubspaceNs70.SchemesCurvesNs400 d κ (d + 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))) (Nat.le_add_left                      _ _)
  have ha : (d + 1) * Arithmetic2.WittSubspaceNs70.SchemesCurvesNs400 d κ j ≤ Arithmetic2.WittSubspaceNs70.SchemesCurvesNs400 d κ (j + 1) := by
    rw [hG]; exact Nat.mul_le_mul_right _ (by omega)
  have hb := Nat.mul_le_mul_left d ha
  have hc : Arithmetic2.WittSubspaceNs70.SchemesCurvesNs400 d κ (j + 1) ≤ d * Arithmetic2.WittSubspaceNs70.SchemesCurvesNs400 d κ (j + 1) := Nat.le_mul_of_pos_left _ hd
  nlinarith

theorem submodule_prod_mem_of_mvpoly_poly_lem (s l m κ d r k : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) (hl : 2 * s + 1 ≤ l)
    (hk : Arithmetic2.WittSubspaceNs70.polynomial_rings_eq_lem_3802 d r s l m κ ≤ k) (p : ℕ) [Fact p.Prime] (hp : k < p)
    (h : MvPolynomial (Fin 2) (AlgClosureLoc6 p)) (δ : ℕ) (h0 : h ≠ 0) (hh : h.IsHomogeneous δ)
    (hδ : δ ≤ κ) (j : ℕ) (hj : j < d) :
    IsPolynomialRingsExistsPred102 p (primeDef_132 d r m) _ (IsMvpolyPolyProdLePred (AlgClosureLoc6 p) d r h κ δ (j + 1)) ∈
      (Submodule.span (AlgClosureLoc6 p)
          {(∏ i, IsPolynomialRingsExistsPred102 p (primeDef_132 d r m) _ (X (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.c, i))) ^ Arithmetic2.WittSubspaceNs70.SchemesCurvesNs400 d κ (j +
              1)} ⊔
              submoduleDef_300 p (AlgClosureLoc6 p) d r m k ⊔
        Submodule.span (AlgClosureLoc6 p)
          {IsPolynomialRingsExistsPred102 p (primeDef_132 d r m) _ (IsMvpolyPolyProdLePred (AlgClosureLoc6 p) d r h κ δ j)}) *
      IsSubmoduleAbsLePred p (primeDef_132 d r m) _ 1 ((Arithmetic2.WittSubspaceNs70.polynomial_rings_eq_lem_3802 d r s l m κ / 2 : ℕ) : ℝ) := by
  have hB := matrix_linear_le_lem_690 hd hr s l m κ hj
  obtain ⟨h_le_hyp_7938, h_step_hyp_47136⟩ := prod_mem_of_mvpoly_poly_lem_16 (r := r) h κ δ hj
  obtain ⟨Q₁, Q₂, Q₃, Q₄, h1, h2, h3, h4, hE⟩ :=
    mvpoly_poly_tot_deg_le_lem_30 (AlgClosureLoc6 p) d r h δ (Arithmetic2.WittSubspaceNs70.SchemesCurvesNs400 d κ (j + 1)) ⟨j, hj⟩ h0 hh
  set i₀ : Fin d := ⟨j, hj⟩
  set G := Arithmetic2.WittSubspaceNs70.SchemesCurvesNs400 d κ (j + 1)
  set R := ∏ i ∈ Finset.univ.erase i₀, mvpolyPolyMvpolyDef_248 (K := AlgClosureLoc6 p) (r := r) h κ δ j i
  set C := (∏ i ∈ Finset.univ.erase i₀, (X (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.c, i) : MvPolynomial (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r ×
      Fin d) (AlgClosureLoc6 p))) ^ G
  have polyCoeffSumDef_2 :
      (X (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.c, i₀) : MvPolynomial (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r × Fin d) (AlgClosureLoc6 p)) ^ G * C = (∏ i, X
          (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.c, i)) ^ G := by
    rw [← mul_pow, Finset.mul_prod_erase Finset.univ
        (fun i ↦ X (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.c, i)) (Finset.mem_univ i₀)]
  have key : IsMvpolyPolyProdLePred (AlgClosureLoc6 p) d r h κ δ (j + 1) =
      IsMvpolyPolyProdLePred (AlgClosureLoc6 p) d r h κ δ j * (C * Q₁) + (∏ i, X (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.c, i)) ^ G * (R * Q₂) +
        mvpolyPolyProdDef_60 (AlgClosureLoc6 p) d r 4 i₀ * (R * C * Q₃) + mvpolyPolyProdDef_60 (AlgClosureLoc6 p) d r 5 i₀ * (R * C * Q₄) := by
    have hm : matrixLinearDef_94 (AlgClosureLoc6 p) d r κ δ i₀ = X (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.c, i₀) ^ δ * X
        (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.m, i₀) ^ G * C := rfl
    rw [h_step_hyp_47136, h_le_hyp_7938, hm, hE, ← polyCoeffSumDef_2]
    ring
  have schemes_curves_mem_lem_272 : 1 ≤ k := by have := (combinatorics_graph_le_lem_2138 s l m κ d r hd hr).1; omega
  have hrel (t : Fin 7) : IsPolynomialRingsExistsPred102 p (primeDef_132 d r m) _ (mvpolyPolyProdDef_60 (AlgClosureLoc6 p) d r t i₀) ∈
      submoduleDef_300 p (AlgClosureLoc6 p) d r m k := by
    have := artin_galois_le_of_prime_lem_24 p d r m k i₀
      (Submodule.mem_map_of_mem (artin_galois_mem_of_prime_lem_2 p r m k t schemes_curves_mem_lem_272))
    rwa [AlgHom.toLinearMap_apply, witt_subspace_eq_of_mvpoly_poly_lem_106] at this
  have h_step_hyp_11156 (i : Fin d) :
      (mvpolyPolyMvpolyDef_248 (K := AlgClosureLoc6 p) (r := r) h κ δ j i).totalDegree ≤ κ + (d + 1) * Arithmetic2.WittSubspaceNs70.SchemesCurvesNs400 d κ j :=
          by
    unfold mvpolyPolyMvpolyDef_248
    split_ifs with hji
    · exact (tot_deg_le_of_mvpoly_poly_lem_50 h hh i).trans (by omega)
    · refine (tot_deg_le_lem_92 κ δ i).trans ?_
      have := matrix_linear_le_lem_1750 hd κ (show (i : ℕ) + 1 ≤ j by omega)
      have := Nat.mul_le_mul_right d this
      unfold mvpolyPolyDef_1026
      nlinarith
  have hR : R.totalDegree ≤ d * (κ + (d + 1) * Arithmetic2.WittSubspaceNs70.SchemesCurvesNs400 d κ j) := by
    refine (totalDegree_finsetProd _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ h_step_hyp_11156 i).trans ?_)
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans (by simp))
  have hC : C.totalDegree ≤ G * d := (totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ (mvpoly_poly_card_le_lem_52 _ _))
  have hD (y : MvPolynomial (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r × Fin d) (AlgClosureLoc6 p)) (hy : y.totalDegree ≤ Arithmetic2.WittSubspaceNs70.polynomial_rings_eq_lem_3802 d
      r s l m κ / 2) :
      IsPolynomialRingsExistsPred102 p (primeDef_132 d r m) _ y ∈
        IsSubmoduleAbsLePred p (primeDef_132 d r m) _ 1 ((Arithmetic2.WittSubspaceNs70.polynomial_rings_eq_lem_3802 d r s l m κ / 2 : ℕ) : ℝ) :=
    matrix_linear_mem_of_mvpoly_poly_lem_96 (fun _ ↦ Nat.succ_pos m) y hy
  have h_step_hyp_58062 := totalDegree_mul R C
  rw [key, map_add, map_add, map_add]
  refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_ <;> rw [map_mul] <;>
    refine Submodule.mul_mem_mul ?_ (hD _ ((totalDegree_mul _ _).trans (by omega)))
  · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · rw [map_pow, map_prod]
    exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right (hrel 4))
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right (hrel 5))

end ExplicitBounds.CoreArithmeticNs1312
