import Proofs.MatrixLinear.CoreArithmeticNs1312MatrixLinear1212
import Proofs.PolynomialRings.PolynomialRingsNs940MvpolyPolyExists

section

noncomputable section

namespace ExplicitBounds.CoreArithmeticNs1312

open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.PolynomialRingsNs940 (mvpoly_poly_eq_lem_1514)

section Shift

variable {K : Type} [Field K]

private def mvpolyPolyProdDef_6 (h : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  aeval ![X 0, X 1 - X 0] h

private lemma polynomial_rings_ne_zero_of_mvpoly_poly_lem_56 {h : MvPolynomial (Fin 2) K} (h0 : h ≠ 0) :
    mvpolyPolyProdDef_6 h ≠ 0 := by
  have coreArithmeticDef_2274 : (aeval ![X 0, X 0 + X 1]).comp (aeval ![X 0, X 1 - X 0]) =
      AlgHom.id K (MvPolynomial (Fin 2) K) :=
    algHom_ext fun j => by fin_cases j <;> simp
  intro e
  apply h0
  rw [← AlgHom.id_apply (R := K) h, ← coreArithmeticDef_2274, AlgHom.comp_apply]
  exact (congrArg _ e).trans (map_zero _)

private lemma matrix_linear_prop_lem_1752 {h : MvPolynomial (Fin 2) K} {δ : ℕ}
    (hh : h.IsHomogeneous δ) : (mvpolyPolyProdDef_6 h).IsHomogeneous δ := by
  have hx (j : Fin 2) : (![X 0, X 1 - X 0] j : MvPolynomial (Fin 2) K).IsHomogeneous 1 := by
    fin_cases j
    · exact isHomogeneous_X K 0
    · exact (isHomogeneous_X K 1).sub (isHomogeneous_X K 0)
  simpa [mvpolyPolyProdDef_6] using hh.aeval _ hx

end Shift

variable {K : Type} [Field K] {d r : ℕ}

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_1122 (h : MvPolynomial (Fin 2) K) (i : Fin d) :
    rename ![((Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.a : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r), i), (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.c, i)] (mvpolyPolyProdDef_6 h) =
        mvpolyPolyMvpolyDef_128 K d r h i := by
  have : (rename ![((Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.a : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r), i), (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.c, i)]).comp (aeval
      ![X 0, X 1 - X 0]) =
      aeval (R := K) ![X (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.a, i), X (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.c, i) - X (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.a,
          i)] :=
    algHom_ext fun j => by fin_cases j <;> simp
  exact DFunLike.congr_fun this h

private def mvpolyPolyDef_1018 (i : Fin d) : MvPolynomial (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r × Fin d) K :=
  X (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.t, i) * X (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.a, i) + X (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.s, i) * (X
      (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.c, i) - X (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.a, i))

private lemma polynomial_rings_prop_lem_644 (i : Fin d) :
    (mvpolyPolyDef_1018 (K := K) (r := r) i).IsHomogeneous 2 :=
  ((isHomogeneous_X K _).mul (isHomogeneous_X K _)).add
    ((isHomogeneous_X K _).mul ((isHomogeneous_X K _).sub (isHomogeneous_X K _)))

private lemma mvpoly_poly_eq_lem_2080 (h : MvPolynomial (Fin 2) K) (δ G : ℕ)
    (i : Fin d) (h0 : h ≠ 0) (hh : h.IsHomogeneous δ) :
    ∃ Q₁ Q₂ : MvPolynomial (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r × Fin d) K, Q₁.IsHomogeneous (2 * G) ∧
      Q₂.IsHomogeneous (G + δ) ∧
      X (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.c, i) ^ δ * mvpolyPolyDef_1018 i ^ G =
        mvpolyPolyMvpolyDef_128 K d r h i * Q₁ + X (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.c, i) ^ G * Q₂ := by
  have key (k : Fin (G + 1)) : ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous G ∧
      q₂.IsHomogeneous δ ∧
      X 1 ^ δ * (X 0 ^ (k : ℕ) * (X 1 - X 0) ^ (G - k)) = mvpolyPolyProdDef_6 h * q₁ + X 1 ^ G * q₂ := by
    have hF : (X 0 ^ (k : ℕ) * (X 1 - X 0) ^ (G - k) : MvPolynomial (Fin 2) K).IsHomogeneous G := by
      convert (isHomogeneous_X_pow (0 : Fin 2) (k : ℕ)).mul
        (((isHomogeneous_X K (1 : Fin 2)).sub (isHomogeneous_X K 0)).pow (G - k)) using 1
      have := k.is_lt
      omega
    simpa using mvpoly_poly_eq_lem_1514 (polynomial_rings_ne_zero_of_mvpoly_poly_lem_56 h0) (matrix_linear_prop_lem_1752 hh) hF le_rfl
  choose q₁ q₂ h₁ h₂ e using key
  let f := ![((Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.a : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r), i), (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.c, i)]
  let w (k : Fin (G + 1)) : MvPolynomial (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r × Fin d) K :=
    X (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.t, i) ^ (k : ℕ) * X (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.s, i) ^ (G - k) * C (G.choose k : K)
  have hw (k : Fin (G + 1)) : (w k).IsHomogeneous G := by
    convert ((isHomogeneous_X_pow (R := K) (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.t, i) (k : ℕ)).mul
      (isHomogeneous_X_pow (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.s, i) (G - k))).mul (isHomogeneous_C _ (G.choose k :
          K)) using 1
    have := k.is_lt
    omega
  refine ⟨∑ k, w k * rename f (q₁ k), ∑ k, w k * rename f (q₂ k),
    IsHomogeneous.sum _ _ _ fun k _ => by
      simpa [two_mul] using (hw k).mul ((h₁ k).rename_isHomogeneous),
    IsHomogeneous.sum _ _ _ fun k _ => (hw k).mul ((h₂ k).rename_isHomogeneous), ?_⟩
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, mvpolyPolyDef_1018, add_pow,
    Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  have mvpolyPolyDef_862 := congrArg (rename f) (e k)
  simp only [map_mul, map_add, map_pow, map_sub, rename_X, polynomial_rings_eq_of_mvpoly_poly_lem_1122, f,
    Matrix.cons_val_zero, Matrix.cons_val_one] at mvpolyPolyDef_862
  simp only [w, mul_pow, map_natCast]
  linear_combination
    X (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.t, i) ^ (k : ℕ) * X (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.s, i) ^ (G - k) * (G.choose k :
        MvPolynomial _ K) * mvpolyPolyDef_862

private lemma polynomial_rings_eq_lem_7330 (i : Fin d) :
    mvpolyPolyProdDef_60 K d r 4 i = X (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.c, i) - (X (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.a, i) + X
        (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.b, i)) := by
  simp [mvpolyPolyProdDef_60, Arithmetic2.WittSubspaceNs70.rel]

private lemma polynomial_rings_eq_lem_6568 (i : Fin d) :
    mvpolyPolyProdDef_60 K d r 5 i =
      X (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.m, i) - (X (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.s, i) * X (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.b, i) + X
          (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.t, i) * X (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.a, i)) := by
  simp [mvpolyPolyProdDef_60, Arithmetic2.WittSubspaceNs70.rel]

theorem mvpoly_poly_tot_deg_le_lem_30 (K : Type) [Field K] (d r : ℕ) (h : MvPolynomial (Fin 2) K)
    (δ G : ℕ) (i : Fin d) (h0 : h ≠ 0) (hh : h.IsHomogeneous δ) :
    ∃ Q₁ Q₂ Q₃ Q₄ : MvPolynomial (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r × Fin d) K, Q₁.totalDegree ≤ 2 * G ∧
      Q₂.totalDegree ≤ G + δ ∧ Q₃.totalDegree ≤ 3 * G + δ ∧ Q₄.totalDegree ≤ 3 * G + δ ∧
      X (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.c, i) ^ δ * X (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.m, i) ^ G =
        mvpolyPolyMvpolyDef_128 K d r h i * Q₁ + X (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.c, i) ^ G * Q₂ + mvpolyPolyProdDef_60 K d r 4 i * Q₃
            +
          mvpolyPolyProdDef_60 K d r 5 i * Q₄ := by
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hsum⟩ := mvpoly_poly_eq_lem_2080 (r := r) h δ G i h0 hh
  let D : MvPolynomial (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r × Fin d) K :=
    ∑ j ∈ Finset.range G, X (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.c, i) ^ δ * (X (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.m, i) ^ j *
        mvpolyPolyDef_1018 i ^ (G - 1 - j))
  have hD (j : ℕ) :
      (X (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.c, i) ^ δ * (X (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.m, i) ^ j * mvpolyPolyDef_1018 (K := K)
          (r := r) i ^ (G - 1 - j))
        ).IsHomogeneous (δ + (j + 2 * (G - 1 - j))) :=
    (isHomogeneous_X_pow _ _).mul ((isHomogeneous_X_pow _ _).mul
      ((polynomial_rings_prop_lem_644 i).pow _))
  have h_tot_deg_le_hyp_78 : D.totalDegree ≤ 2 * G + δ := by
    refine totalDegree_finsetSum_le fun j hj => (hD j).totalDegree_le.trans ?_
    have := Finset.mem_range.mp hj
    omega
  refine ⟨Q₁, Q₂, -(X (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.s, i) * D), D, hQ₁.totalDegree_le, hQ₂.totalDegree_le, ?_,
    h_tot_deg_le_hyp_78.trans (by omega), ?_⟩
  · rw [totalDegree_neg, Finset.mul_sum]
    refine totalDegree_finsetSum_le fun j hj => ?_
    refine ((isHomogeneous_X K _).mul (hD j)).totalDegree_le.trans ?_
    have := Finset.mem_range.mp hj
    omega
  · have hg := geom_sum₂_mul (X (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.m, i) : MvPolynomial (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r × Fin d)
      K) (mvpolyPolyDef_1018 i) G
    rw [polynomial_rings_eq_lem_7330, polynomial_rings_eq_lem_6568]
    simp only [D, ← Finset.mul_sum]
    unfold mvpolyPolyDef_1018 at hsum hg ⊢
    linear_combination hsum - X (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.c, i) ^ δ * hg

end ExplicitBounds.CoreArithmeticNs1312
