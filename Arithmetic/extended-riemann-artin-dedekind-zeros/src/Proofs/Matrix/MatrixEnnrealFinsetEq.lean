module
public import Proofs.General.EnnrealMem
public import Proofs.Matrix.MatrixSubmoduleEnnrealEq12
public import Proofs.Matrix.MatrixEnnrealEq3
public import Proofs.Polynomial.PolyMatrixFinsetEq2
import Proofs.Matrix.MatrixSubmoduleLinearMapEqZero5

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace aux_sym_9833.Field.AuxNs4887
open aux_sym_4249 aux_sym_4249.aux_sym_10033

variable {𝔽 : Type} [Field 𝔽] {M : aux_sym_3844.{0} 𝔽} {T : aux_sym_223} (b : MatrixComapStruct M T) {n : T.Sub Unit} {E : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ]


theorem aux_eq_lem_7292 (J : ℕ) : matrixDef_85 J J = 1 := by
  ext r i
  simp [matrixDef_85, Matrix.one_apply, Fin.ext_iff]

theorem aux_eq_lem_8294 {J N : ℕ} (h : J ≤ N) : matrixDef_85 J (N + 1) = matrixDef_85 N (N + 1) * matrixDef_85 J N := by
  ext r i
  simp only [matrixDef_85, Matrix.mul_apply]
  rw [Finset.sum_eq_single (⟨i, by omega⟩ : Fin N)]
  · simp
  · intro j _ hj
    have hji : (j : ℕ) ≠ i := fun e => hj (Fin.ext e)
    simp [hji]
  · simp

theorem aux_eq_lem_5699 (N : ℕ) : matrixDef_85 N (N + 1) = auxDef_4167 (1 : ℤ) 1 N - auxDef_4167 (1 : ℤ) 0 N := by
  ext r i
  simp [matrixDef_85, auxDef_4167]

theorem aux_sym_1172 {ι κ μ : Type} [Fintype κ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    aux_sym_9362 𝔽 (s * t) = aux_sym_9362 𝔽 s * aux_sym_9362 𝔽 t :=
  Matrix.map_mul (f := Int.castRingHom 𝔽)

theorem aux_le_lem_1085 (G : AuxNs427 M) (N : ℕ) :
    (G.S N).map (aux_sym_9362 𝔽 (matrixDef_85 N (N + 1))) ≤ G.S (N + 1) := by
  have h0 : (G.S N).map (aux_sym_9362 𝔽 (auxDef_4167 (1 : ℤ) 0 N)) ≤ G.S (N + 1) := by
    have e := G.aux_sym_9817 N 0
    simp only [neg_zero] at e
    rw [← e]
    exact inf_le_left
  have h1 : (G.S N).map (aux_sym_9362 𝔽 (auxDef_4167 (1 : ℤ) 1 N)) ≤ G.S (N + 1) := by
    have e := G.aux_sym_9817 N (-1)
    simp only [neg_neg] at e
    rw [← e]
    exact inf_le_left
  have hc : aux_sym_9362 𝔽 (matrixDef_85 N (N + 1)) = aux_sym_9362 𝔽 (auxDef_4167 (1 : ℤ) 1 N) - aux_sym_9362 𝔽 (auxDef_4167 (1 : ℤ) 0 N) := by
    rw [aux_eq_lem_5699]
    ext r i
    simp [aux_sym_9362]
  rw [hc]
  rw [AuxStruct26.Sub.aux_iff_lem_16] at h0 h1 ⊢
  intro y hy
  obtain ⟨x, hx, rfl⟩ := AuxStruct26.Sub.aux_sym_206.1 hy
  rw [eq_of_matrix_lem_242]
  exact (G.S (N + 1)).1.sub_mem (h1 (AuxStruct26.Sub.aux_sym_206.2 ⟨x, hx, rfl⟩)) (h0 (AuxStruct26.Sub.aux_sym_206.2 ⟨x, hx, rfl⟩))

theorem aux_le_lem_9452 (G : AuxNs427 M) (J : ℕ) :
    ∀ N, J ≤ N → (G.S J).map (aux_sym_9362 𝔽 (matrixDef_85 J N)) ≤ G.S N := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    have h1 : aux_sym_9362 𝔽 (matrixDef_85 J J) = 1 := by
      rw [aux_eq_lem_7292]
      ext r i
      simp [aux_sym_9362, Matrix.one_apply]
    rw [h1, AuxStruct26.Sub.aux_lem_78]
  | succ N h_step_20789 ih =>
    rw [aux_eq_lem_8294 h_step_20789, aux_sym_1172, ← AuxStruct26.Sub.aux_eq_lem_195]
    exact (AuxStruct26.Sub.aux_lem_91 _ ih).trans (aux_le_lem_1085 G N)

theorem aux_le_lem_8098 {S S' : M.Sub ι} (h : S ≤ S') : aux_sym_23 b n E S ≤ aux_sym_23 b n E S' :=
  inf_le_inf_left _ ((aux_sym_223.aux_sym_4375 (-E) (b.pure S).1.1 (b.pure S').1.1).2 (b.aux_sym_2528.monotone h))

theorem aux_le_lem_7555 (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (h_step_23960 : n ≤ T.aux_sym_9569 (-E) T.o) (G : AuxNs427 M) (v : ℤ) {P : ℕ} (hP : 0 < P) (J k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    s * (J * G.rk - G.dg) ≤
      (T.rel ((aux_sym_23 b n E (G.S (k + J))).map (polyMatrixCoeffDef_8 (polyProdDef_10 v P J) J (k + J)))
        (T.aux_sym_9569 s (n.pow (Fin J)))).toReal := by
  obtain ⟨-, hRI, -, -⟩ := aux_eq_zero_lem_1537 v P J k
  have hle : aux_sym_23 b n E (G.S J) ≤ (aux_sym_23 b n E (G.S (k + J))).map (polyMatrixCoeffDef_8 (polyProdDef_10 v P J) J (k + J)) := by
    calc aux_sym_23 b n E (G.S J)
        = ((aux_sym_23 b n E (G.S J)).map (matrixDef_85 J (k + J))).map (polyMatrixCoeffDef_8 (polyProdDef_10 v P J) J (k + J)) := by
          rw [AuxStruct26.Sub.aux_eq_lem_195, hRI, AuxStruct26.Sub.aux_lem_78]
      _ ≤ (aux_sym_23 b n E ((G.S J).map (aux_sym_9362 𝔽 (matrixDef_85 J (k + J))))).map
            (polyMatrixCoeffDef_8 (polyProdDef_10 v P J) J (k + J)) :=
          AuxStruct26.Sub.aux_lem_91 _ (le_of_matrix_lem_148 b hE hn _ _)
      _ ≤ (aux_sym_23 b n E (G.S (k + J))).map (polyMatrixCoeffDef_8 (polyProdDef_10 v P J) J (k + J)) :=
          AuxStruct26.Sub.aux_lem_91 _ (aux_le_lem_8098 b (aux_le_lem_9452 G J (k + J) (by omega)))
  have aux_sym_8976 : ENNReal.ofReal (s * aux_sym_3844.aux_sym_6360 (G.S J)) ≤
      T.rel ((aux_sym_23 b n E (G.S (k + J))).map (polyMatrixCoeffDef_8 (polyProdDef_10 v P J) J (k + J))) (T.aux_sym_9569 s (n.pow (Fin J))) := by
    rw [← ennreal_eq_lem_29 b hE hn hon h_step_23960 (G.S J) hs]
    exact aux_sym_4249.AuxNs2399.aux_le_lem_5168 _ hle _
  have aux_sym_10764 : T.rel ((aux_sym_23 b n E (G.S (k + J))).map (polyMatrixCoeffDef_8 (polyProdDef_10 v P J) J (k + J)))
      (T.aux_sym_9569 s (n.pow (Fin J))) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := T.rel (aux_sym_23 b n E ((G.S (k + J)).map
      (aux_sym_9362 𝔽 (polyMatrixCoeffDef_8 (polyProdDef_10 v P J) J (k + J))))) (T.aux_sym_9569 s (n.pow (Fin J)))) ?_ ?_
    · rw [ennreal_eq_lem_29 b hE hn hon h_step_23960 _ hs]
      exact ENNReal.ofReal_ne_top
    · exact aux_sym_4249.AuxNs2399.aux_le_lem_5168 _ (le_of_matrix_lem_148 b hE hn _ _) _
  calc s * (J * G.rk - G.dg) ≤ s * aux_sym_3844.aux_sym_6360 (G.S J) := mul_le_mul_of_nonneg_left (G.fld_1967 J) hs
    _ ≤ (ENNReal.ofReal (s * aux_sym_3844.aux_sym_6360 (G.S J))).toReal := by
        rw [ENNReal.toReal_ofReal']
        exact le_max_left _ _
    _ ≤ _ := ENNReal.toReal_mono aux_sym_10764 aux_sym_8976

end aux_sym_9833.Field.AuxNs4887
