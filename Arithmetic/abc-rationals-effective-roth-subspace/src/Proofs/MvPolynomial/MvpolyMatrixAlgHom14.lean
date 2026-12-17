import Proofs.MvPolynomial.MvpolySubmoduleAlgHom13
import Proofs.MvPolynomial.MvpolyAlgHomFinsetEqZero2

section

noncomputable section

namespace aux_sym_4781.AuxNs2318

open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2845 (mvpoly_eq_lem_134)

section Shift

variable {K : Type} [Field K]

private def mvpolyDef_52 (h : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  aeval ![X 0, X 1 - X 0] h

private lemma ne_zero_of_mvpoly_lem_20 {h : MvPolynomial (Fin 2) K} (h0 : h ≠ 0) :
    mvpolyDef_52 h ≠ 0 := by
  have aux_sym_8526 : (aeval ![X 0, X 0 + X 1]).comp (aeval ![X 0, X 1 - X 0]) =
      AlgHom.id K (MvPolynomial (Fin 2) K) :=
    algHom_ext fun j => by fin_cases j <;> simp
  intro e
  apply h0
  rw [← AlgHom.id_apply (R := K) h, ← aux_sym_8526, AlgHom.comp_apply]
  exact (congrArg _ e).trans (map_zero _)

private lemma aux_lem_23370 {h : MvPolynomial (Fin 2) K} {δ : ℕ}
    (hh : h.IsHomogeneous δ) : (mvpolyDef_52 h).IsHomogeneous δ := by
  have hx (j : Fin 2) : (![X 0, X 1 - X 0] j : MvPolynomial (Fin 2) K).IsHomogeneous 1 := by
    fin_cases j
    · exact isHomogeneous_X K 0
    · exact (isHomogeneous_X K 1).sub (isHomogeneous_X K 0)
  simpa [mvpolyDef_52] using hh.aeval _ hx

end Shift

variable {K : Type} [Field K] {d r : ℕ}

private lemma of_mvpoly_lem_366 (h : MvPolynomial (Fin 2) K) (i : Fin d) :
    rename ![((aux_sym_5167.aux_sym_349.AuxStruct24.a : aux_sym_5167.aux_sym_349.AuxStruct24 r), i), (aux_sym_5167.aux_sym_349.AuxStruct24.c, i)] (mvpolyDef_52 h) =
        mvpolyAevalDef_27 K d r h i := by
  have : (rename ![((aux_sym_5167.aux_sym_349.AuxStruct24.a : aux_sym_5167.aux_sym_349.AuxStruct24 r), i), (aux_sym_5167.aux_sym_349.AuxStruct24.c, i)]).comp (aeval
      ![X 0, X 1 - X 0]) =
      aeval (R := K) ![X (aux_sym_5167.aux_sym_349.AuxStruct24.a, i), X (aux_sym_5167.aux_sym_349.AuxStruct24.c, i) - X (aux_sym_5167.aux_sym_349.AuxStruct24.a,
          i)] :=
    algHom_ext fun j => by fin_cases j <;> simp
  exact DFunLike.congr_fun this h

private def mvpolyDef_239 (i : Fin d) : MvPolynomial (aux_sym_5167.aux_sym_349.AuxStruct24 r × Fin d) K :=
  X (aux_sym_5167.aux_sym_349.AuxStruct24.t, i) * X (aux_sym_5167.aux_sym_349.AuxStruct24.a, i) + X (aux_sym_5167.aux_sym_349.AuxStruct24.s, i) * (X
      (aux_sym_5167.aux_sym_349.AuxStruct24.c, i) - X (aux_sym_5167.aux_sym_349.AuxStruct24.a, i))

private lemma aux_lem_10525 (i : Fin d) :
    (mvpolyDef_239 (K := K) (r := r) i).IsHomogeneous 2 :=
  ((isHomogeneous_X K _).mul (isHomogeneous_X K _)).add
    ((isHomogeneous_X K _).mul ((isHomogeneous_X K _).sub (isHomogeneous_X K _)))

private lemma mvpoly_exists_lem_3 (h : MvPolynomial (Fin 2) K) (δ G : ℕ)
    (i : Fin d) (h0 : h ≠ 0) (hh : h.IsHomogeneous δ) :
    ∃ Q₁ Q₂ : MvPolynomial (aux_sym_5167.aux_sym_349.AuxStruct24 r × Fin d) K, Q₁.IsHomogeneous (2 * G) ∧
      Q₂.IsHomogeneous (G + δ) ∧
      X (aux_sym_5167.aux_sym_349.AuxStruct24.c, i) ^ δ * mvpolyDef_239 i ^ G =
        mvpolyAevalDef_27 K d r h i * Q₁ + X (aux_sym_5167.aux_sym_349.AuxStruct24.c, i) ^ G * Q₂ := by
  have key (k : Fin (G + 1)) : ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous G ∧
      q₂.IsHomogeneous δ ∧
      X 1 ^ δ * (X 0 ^ (k : ℕ) * (X 1 - X 0) ^ (G - k)) = mvpolyDef_52 h * q₁ + X 1 ^ G * q₂ := by
    have hF : (X 0 ^ (k : ℕ) * (X 1 - X 0) ^ (G - k) : MvPolynomial (Fin 2) K).IsHomogeneous G := by
      convert (isHomogeneous_X_pow (0 : Fin 2) (k : ℕ)).mul
        (((isHomogeneous_X K (1 : Fin 2)).sub (isHomogeneous_X K 0)).pow (G - k)) using 1
      have := k.is_lt
      omega
    simpa using mvpoly_eq_lem_134 (ne_zero_of_mvpoly_lem_20 h0) (aux_lem_23370 hh) hF le_rfl
  choose q₁ q₂ h₁ h₂ e using key
  let f := ![((aux_sym_5167.aux_sym_349.AuxStruct24.a : aux_sym_5167.aux_sym_349.AuxStruct24 r), i), (aux_sym_5167.aux_sym_349.AuxStruct24.c, i)]
  let w (k : Fin (G + 1)) : MvPolynomial (aux_sym_5167.aux_sym_349.AuxStruct24 r × Fin d) K :=
    X (aux_sym_5167.aux_sym_349.AuxStruct24.t, i) ^ (k : ℕ) * X (aux_sym_5167.aux_sym_349.AuxStruct24.s, i) ^ (G - k) * C (G.choose k : K)
  have hw (k : Fin (G + 1)) : (w k).IsHomogeneous G := by
    convert ((isHomogeneous_X_pow (R := K) (aux_sym_5167.aux_sym_349.AuxStruct24.t, i) (k : ℕ)).mul
      (isHomogeneous_X_pow (aux_sym_5167.aux_sym_349.AuxStruct24.s, i) (G - k))).mul (isHomogeneous_C _ (G.choose k :
          K)) using 1
    have := k.is_lt
    omega
  refine ⟨∑ k, w k * rename f (q₁ k), ∑ k, w k * rename f (q₂ k),
    IsHomogeneous.sum _ _ _ fun k _ => by
      simpa [two_mul] using (hw k).mul ((h₁ k).rename_isHomogeneous),
    IsHomogeneous.sum _ _ _ fun k _ => (hw k).mul ((h₂ k).rename_isHomogeneous), ?_⟩
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, mvpolyDef_239, add_pow,
    Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  have aux_sym_6527 := congrArg (rename f) (e k)
  simp only [map_mul, map_add, map_pow, map_sub, rename_X, of_mvpoly_lem_366, f,
    Matrix.cons_val_zero, Matrix.cons_val_one] at aux_sym_6527
  simp only [w, mul_pow, map_natCast]
  linear_combination
    X (aux_sym_5167.aux_sym_349.AuxStruct24.t, i) ^ (k : ℕ) * X (aux_sym_5167.aux_sym_349.AuxStruct24.s, i) ^ (G - k) * (G.choose k :
        MvPolynomial _ K) * aux_sym_6527

private lemma aux_eq_lem_16371 (i : Fin d) :
    mvpolyDef_320 K d r 4 i = X (aux_sym_5167.aux_sym_349.AuxStruct24.c, i) - (X (aux_sym_5167.aux_sym_349.AuxStruct24.a, i) + X
        (aux_sym_5167.aux_sym_349.AuxStruct24.b, i)) := by
  simp [mvpolyDef_320, aux_sym_5167.aux_sym_349.rel]

private lemma aux_lem_29385 (i : Fin d) :
    mvpolyDef_320 K d r 5 i =
      X (aux_sym_5167.aux_sym_349.AuxStruct24.m, i) - (X (aux_sym_5167.aux_sym_349.AuxStruct24.s, i) * X (aux_sym_5167.aux_sym_349.AuxStruct24.b, i) + X
          (aux_sym_5167.aux_sym_349.AuxStruct24.t, i) * X (aux_sym_5167.aux_sym_349.AuxStruct24.a, i)) := by
  simp [mvpolyDef_320, aux_sym_5167.aux_sym_349.rel]

theorem mvpoly_le_lem_39 (K : Type) [Field K] (d r : ℕ) (h : MvPolynomial (Fin 2) K)
    (δ G : ℕ) (i : Fin d) (h0 : h ≠ 0) (hh : h.IsHomogeneous δ) :
    ∃ Q₁ Q₂ Q₃ Q₄ : MvPolynomial (aux_sym_5167.aux_sym_349.AuxStruct24 r × Fin d) K, Q₁.totalDegree ≤ 2 * G ∧
      Q₂.totalDegree ≤ G + δ ∧ Q₃.totalDegree ≤ 3 * G + δ ∧ Q₄.totalDegree ≤ 3 * G + δ ∧
      X (aux_sym_5167.aux_sym_349.AuxStruct24.c, i) ^ δ * X (aux_sym_5167.aux_sym_349.AuxStruct24.m, i) ^ G =
        mvpolyAevalDef_27 K d r h i * Q₁ + X (aux_sym_5167.aux_sym_349.AuxStruct24.c, i) ^ G * Q₂ + mvpolyDef_320 K d r 4 i * Q₃
            +
          mvpolyDef_320 K d r 5 i * Q₄ := by
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hsum⟩ := mvpoly_exists_lem_3 (r := r) h δ G i h0 hh
  let D : MvPolynomial (aux_sym_5167.aux_sym_349.AuxStruct24 r × Fin d) K :=
    ∑ j ∈ Finset.range G, X (aux_sym_5167.aux_sym_349.AuxStruct24.c, i) ^ δ * (X (aux_sym_5167.aux_sym_349.AuxStruct24.m, i) ^ j *
        mvpolyDef_239 i ^ (G - 1 - j))
  have hD (j : ℕ) :
      (X (aux_sym_5167.aux_sym_349.AuxStruct24.c, i) ^ δ * (X (aux_sym_5167.aux_sym_349.AuxStruct24.m, i) ^ j * mvpolyDef_239 (K := K)
          (r := r) i ^ (G - 1 - j))
        ).IsHomogeneous (δ + (j + 2 * (G - 1 - j))) :=
    (isHomogeneous_X_pow _ _).mul ((isHomogeneous_X_pow _ _).mul
      ((aux_lem_10525 i).pow _))
  have h_step_44953 : D.totalDegree ≤ 2 * G + δ := by
    refine totalDegree_finsetSum_le fun j hj => (hD j).totalDegree_le.trans ?_
    have := Finset.mem_range.mp hj
    omega
  refine ⟨Q₁, Q₂, -(X (aux_sym_5167.aux_sym_349.AuxStruct24.s, i) * D), D, hQ₁.totalDegree_le, hQ₂.totalDegree_le, ?_,
    h_step_44953.trans (by omega), ?_⟩
  · rw [totalDegree_neg, Finset.mul_sum]
    refine totalDegree_finsetSum_le fun j hj => ?_
    refine ((isHomogeneous_X K _).mul (hD j)).totalDegree_le.trans ?_
    have := Finset.mem_range.mp hj
    omega
  · have hg := geom_sum₂_mul (X (aux_sym_5167.aux_sym_349.AuxStruct24.m, i) : MvPolynomial (aux_sym_5167.aux_sym_349.AuxStruct24 r × Fin d)
      K) (mvpolyDef_239 i) G
    rw [aux_eq_lem_16371, aux_lem_29385]
    simp only [D, ← Finset.mul_sum]
    unfold mvpolyDef_239 at hsum hg ⊢
    linear_combination hsum - X (aux_sym_5167.aux_sym_349.AuxStruct24.c, i) ^ δ * hg

end aux_sym_4781.AuxNs2318
