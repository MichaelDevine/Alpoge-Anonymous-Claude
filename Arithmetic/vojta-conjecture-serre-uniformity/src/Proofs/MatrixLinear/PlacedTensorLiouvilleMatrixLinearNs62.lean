module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleSubmoduleMatrixSum

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace MatrixLinearNs110
namespace MatrixLinearNs1942
variable {A : MatrixLinearNs110} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

def MatrixLinearNs62 (S : A.M.Sub ι) (S' : A.M.Sub κ) : Prop := ∃ e : ι ≃ κ, combinatoricsGraphDef_24 e S = S'

theorem matrix_linear_eq_lem_12528 {S : A.M.Sub ι} {S' : A.M.Sub κ} (e : ι ≃ κ)
    (h : ∀ x : κ → A.M.W, (fun i => x (e i)) ∈ S.1 ↔ x ∈ S'.1) : combinatoricsGraphDef_24 e S = S' :=
  submodule_matrix_sum_eq_lem fun x => (matrix_linear_iff_lem_1054 e S x).trans (h x)

theorem matrix_linear_iff_lem_280 {S : A.M.Sub ι} {S' : A.M.Sub κ} {e : ι ≃ κ} (h : combinatoricsGraphDef_24 e S = S') (x : κ → A.M.W) :
    (fun i => x (e i)) ∈ S.1 ↔ x ∈ S'.1 := by
  rw [← h, matrix_linear_iff_lem_1054]

theorem MatrixLinearNs62.core_arithmetic_eq_lem_114 (S : A.M.Sub ι) : MatrixLinearNs62 S S := ⟨.refl ι, matrix_linear_eq_lem_12528 _ fun _ => Iff.rfl⟩

theorem MatrixLinearNs62.symm {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : MatrixLinearNs62 S S') : MatrixLinearNs62 S' S := by
  obtain ⟨e, h⟩ := h
  refine ⟨e.symm, matrix_linear_eq_lem_12528 _ fun x => ?_⟩
  rw [← matrix_linear_iff_lem_280 h]
  simp

theorem MatrixLinearNs62.trans {S : A.M.Sub ι} {S' : A.M.Sub κ} {S'' : A.M.Sub μ} (h : MatrixLinearNs62 S S') (h' : MatrixLinearNs62 S' S'') :
    MatrixLinearNs62 S S'' := by
  obtain ⟨e, h⟩ := h
  obtain ⟨e', h'⟩ := h'
  refine ⟨e.trans e', matrix_linear_eq_lem_12528 _ fun x => ?_⟩
  rw [← matrix_linear_iff_lem_280 h', ← matrix_linear_iff_lem_280 h]
  rfl

theorem MatrixLinearNs62.matrix_linear_prop_lem_1388 {S : A.M.Sub ι} {S' : A.M.Sub κ} {T : A.M.Sub μ} {T' : A.M.Sub ν} (h : MatrixLinearNs62 S S') (h' : MatrixLinearNs62 T T') :
    MatrixLinearNs62 (matrix_linear_prop_lem_1388 S T) (matrix_linear_prop_lem_1388 S' T') := by
  obtain ⟨e, h⟩ := h
  obtain ⟨e', h'⟩ := h'
  refine ⟨e.sumCongr e', matrix_linear_eq_lem_12528 _ fun x => ?_⟩
  rw [matrix_linear_iff_lem_132, matrix_linear_iff_lem_132, ← matrix_linear_iff_lem_280 h', ← matrix_linear_iff_lem_280 h]
  rfl

theorem MatrixLinearNs62.card_eq_lem_300 {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : MatrixLinearNs62 S S') (n : ℕ) : MatrixLinearNs62 (card_eq_lem_300 n S) (card_eq_lem_300 n S') := by
  obtain ⟨e, h⟩ := h
  refine ⟨e.prodCongr (.refl _), matrix_linear_eq_lem_12528 _ fun x => ?_⟩
  rw [matrix_linear_iff_lem_6, matrix_linear_iff_lem_6]
  refine forall_congr' fun j => ?_
  rw [← matrix_linear_iff_lem_280 h]
  rfl

theorem matrix_linear_eq_lem_2712 (S : A.M.Sub ι) (T : A.M.Sub κ) : MatrixLinearNs62 (matrix_linear_prop_lem_1388 S T) (matrix_linear_prop_lem_1388 T S) :=
  ⟨Equiv.sumComm ι κ, matrix_linear_eq_lem_12528 _ fun x => by rw [matrix_linear_iff_lem_132, matrix_linear_iff_lem_132, and_comm]; rfl⟩

theorem matrix_linear_prop_lem_228 (S : A.M.Sub ι) (T : A.M.Sub κ) (V : A.M.Sub μ) :
    MatrixLinearNs62 (matrix_linear_prop_lem_1388 (matrix_linear_prop_lem_1388 S T) V) (matrix_linear_prop_lem_1388 S (matrix_linear_prop_lem_1388 T V)) :=
  ⟨Equiv.sumAssoc ι κ μ, matrix_linear_eq_lem_12528 _ fun x => by simp only [matrix_linear_iff_lem_132, and_assoc]; rfl⟩

theorem matrix_linear_eq_lem_5718 [IsEmpty κ] (S : A.M.Sub ι) (T : A.M.Sub κ) : MatrixLinearNs62 (matrix_linear_prop_lem_1388 S T) S := by
  refine ⟨Equiv.sumEmpty ι κ, matrix_linear_eq_lem_12528 _ fun x => ?_⟩
  rw [matrix_linear_iff_lem_132, Subsingleton.elim (fun k => x (Equiv.sumEmpty ι κ (.inr k))) 0]
  exact and_iff_left T.1.zero_mem

theorem matrix_linear_prop_lem_2134 (n : ℕ) (S : A.M.Sub ι) (T : A.M.Sub κ) :
    MatrixLinearNs62 (card_eq_lem_300 n (matrix_linear_prop_lem_1388 S T)) (matrix_linear_prop_lem_1388 (card_eq_lem_300 n S) (card_eq_lem_300 n T)) :=
  ⟨Equiv.sumProdDistrib ι κ _, matrix_linear_eq_lem_12528 _ fun x => by simp only [matrix_linear_iff_lem_132, matrix_linear_iff_lem_6, forall_and]; rfl⟩

theorem matrix_linear_eq_lem_3864 (n : ℕ) (U : ι → A.M.Sub Unit) :
    card_eq_lem_300 n (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U) = ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun p : ι × Fin n => U p.1 :=
  submodule_matrix_sum_eq_lem fun x => by
    simp only [matrix_linear_iff_lem_6, matrix_linear_iff_lem_502, Prod.forall]
    exact forall_comm

theorem matrix_linear_eq_lem_9310 (m n : ℕ) (S : A.M.Sub ι) : MatrixLinearNs62 (card_eq_lem_300 m (card_eq_lem_300 n S)) (card_eq_lem_300 (n * m) S) := by
  refine ⟨(Equiv.prodAssoc _ _ _).trans ((Equiv.refl ι).prodCongr finProdFinEquiv), matrix_linear_eq_lem_12528 _ fun x => ?_⟩
  simp only [matrix_linear_iff_lem_6]
  rw [forall_comm, ← finProdFinEquiv.forall_congr_right, Prod.forall]
  rfl

def matrixLinearDef_662 (ι : Type) (n : ℕ) : ι ⊕ ι × Fin n ≃ ι × Fin (n + 1) where
  toFun := Sum.elim (fun i => (i, 0)) fun p => (p.1, p.2.succ)
  invFun p := Fin.cases (.inl p.1) (fun j => .inr (p.1, j)) p.2
  left_inv := by rintro (i | ⟨i, j⟩) <;> simp
  right_inv := by
    rintro ⟨i, j⟩
    induction j using Fin.cases <;> simp

theorem matrix_linear_eq_lem_13848 {n : ℕ} (S : Fin (n + 1) → A.M.Sub ι) :
    combinatoricsGraphDef_24 (matrixLinearDef_662 ι n) (matrix_linear_prop_lem_1388 (S 0) (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun j : Fin n => S j.succ)) = CoreArithmeticNs170.Sub.coreArithmeticDef_34 S :=
  matrix_linear_eq_lem_12528 _ fun x => by
    rw [matrix_linear_iff_lem_132, matrix_linear_iff_lem_6, matrix_linear_iff_lem_6, Fin.forall_fin_succ]
    rfl

theorem matrix_inj_eq_lem_36 (n : ℕ) (S : A.M.Sub ι) : MatrixLinearNs62 (matrix_linear_prop_lem_1388 S (card_eq_lem_300 n S)) (card_eq_lem_300 (n + 1) S) :=
  ⟨matrixLinearDef_662 ι n, matrix_linear_eq_lem_13848 fun _ => S⟩

theorem matrix_linear_eq_of_matrix_inj_lem_2 {t : Matrix κ ι ℚ} (ht : Function.Injective (arithmeticAction A.M.W t)) (S : A.M.Sub ι) :
    ConvexMeasureNs826.matrixLinearDef_900 (CoreArithmeticNs170.Sub.map t S : A.M.Sub κ) = ConvexMeasureNs826.matrixLinearDef_900 S := by
  have hk : S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t ⊥ = ⊥ := submodule_matrix_sum_eq_lem fun x => by
    rw [matrix_linear_iff_lem_16, matrix_linear_iff_of_matrix_lem, submodule_iff_lem_2, submodule_iff_lem_2, map_eq_zero_iff _ ht]
    exact and_iff_right_of_imp fun h => h ▸ S.1.zero_mem
  rw [ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 t S, hk, ConvexMeasureNs826.convex_measure_eq_zero_lem_754, add_zero]

theorem MatrixLinearNs62.matrix_linear_eq_lem_11716 {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : MatrixLinearNs62 S S') : ConvexMeasureNs826.matrixLinearDef_900 S = ConvexMeasureNs826.matrixLinearDef_900 S' := by
  obtain ⟨e, rfl⟩ := h
  refine (matrix_linear_eq_of_matrix_inj_lem_2 (fun x y h => ?_) S).symm
  rw [matrix_linear_ne_lem_76, matrix_linear_ne_lem_76] at h
  ext i
  simpa using congrFun h (e i)

theorem matrix_linear_eq_zero_lem_1028 [IsEmpty ι] (S : A.M.Sub ι) : ConvexMeasureNs826.matrixLinearDef_900 S = 0 := by
  have : S = ⊥ := submodule_matrix_sum_eq_lem fun x => by
    rw [Subsingleton.elim x 0]
    exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)
  rw [this, ConvexMeasureNs826.convex_measure_eq_zero_lem_754]

theorem sum_eq_lem_2628 {n : ℕ} (S : Fin n → A.M.Sub ι) :
    ConvexMeasureNs826.matrixLinearDef_900 (CoreArithmeticNs170.Sub.coreArithmeticDef_34 S : A.M.Sub (ι × Fin n)) = ∑ j, ConvexMeasureNs826.matrixLinearDef_900 (S j) := by
  induction n with
  | zero => simp [matrix_linear_eq_zero_lem_1028]
  | succ n ih => rw [← MatrixLinearNs62.matrix_linear_eq_lem_11716 ⟨_, matrix_linear_eq_lem_13848 S⟩, ConvexMeasureNs826.convex_measure_eq_lem_204, ih, Fin.sum_univ_succ]

theorem sum_eq_lem_2480 (n : ℕ) (S : A.M.Sub ι) : ConvexMeasureNs826.matrixLinearDef_900 (card_eq_lem_300 n S) = n * ConvexMeasureNs826.matrixLinearDef_900 S := by
  simp [sum_eq_lem_2628]

theorem sum_eq_lem_2432 (U : ι → A.M.Sub Unit) : ConvexMeasureNs826.matrixLinearDef_900 (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U) = ∑ j, ConvexMeasureNs826.matrixLinearDef_900 (U j) := by
  let e := (Fintype.equivFin ι).symm
  have : MatrixLinearNs62 (CoreArithmeticNs170.Sub.coreArithmeticDef_34 (fun j => U (e j)) : A.M.Sub (Unit × Fin _)) (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U) :=
    ⟨(Equiv.uniqueProd _ _).trans e, matrix_linear_eq_lem_12528 _ fun x => by
      rw [matrix_linear_iff_lem_6, matrix_linear_iff_lem_502, ← e.forall_congr_right]
      rfl⟩
  rw [← this.matrix_linear_eq_lem_11716, sum_eq_lem_2628, e.sum_comp fun j => ConvexMeasureNs826.matrixLinearDef_900 (U j)]

theorem matrix_linear_eq_lem_10212 (S : A.M.Sub (ι ⊕ κ)) : ConvexMeasureNs826.matrixLinearDef_900 (flat S) + ConvexMeasureNs826.matrixLinearDef_900 (core_arithmetic_eq_lem_20108 S) = ConvexMeasureNs826.matrixLinearDef_900 S := by
  have hk : S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ (matrixDef_212 ι κ)) ⊥ = IsAbsExistsPred156 (matrixDef_774 ι κ) (flat S) := submodule_matrix_sum_eq_lem fun x => by
    rw [matrix_linear_iff_lem_16, matrix_linear_iff_of_matrix_lem, submodule_iff_lem_2, polynomial_rings_iff_lem_6, matrix_linear_eq_lem_9434]
    constructor
    · rintro ⟨hx, h0⟩
      have e : Sum.elim (fun _ => 0) (fun k => x (.inr k)) = x := by
        ext (i | k)
        · exact (congrFun h0 i).symm
        · rfl
      exact ⟨fun k => x (.inr k), by rwa [matrix_linear_iff_lem_1040, e], by rwa [abs_lt_lem_460]⟩
    · rintro ⟨y, hy, rfl⟩
      rw [abs_lt_lem_460]
      exact ⟨(matrix_linear_iff_lem_1040 S y).1 hy, rfl⟩
  have hi : Function.Injective (arithmeticAction A.M.W (matrixMatrixDef_262 ℚ (matrixDef_774 ι κ))) := fun x y h => by
    rw [abs_lt_lem_460, abs_lt_lem_460] at h
    ext k
    exact congrFun h (.inr k)
  rw [ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (matrixMatrixDef_262 ℚ (matrixDef_212 ι κ)) S, hk, matrix_linear_eq_of_matrix_inj_lem_2 hi, add_comm]

omit [Fintype κ] in
theorem core_arithmetic_eq_lem_24950 (s : Matrix κ μ ℚ) (t : Matrix μ ι ℚ) (x : ι → A.M.W) :
    arithmeticAction A.M.W (s * t) x = arithmeticAction A.M.W s (arithmeticAction A.M.W t x) := by
  ext k
  simp only [matrix_sum_iff_lem_12, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem inj_prop_of_matrix_lem_4 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    Function.Injective (arithmeticAction A.M.W (matrixMatrixDef_262 ℚ g)) := by
  classical
  have hq : Function.Injective (matrixMatrixDef_262 ℚ g).mulVec := by
    rw [Matrix.mulVec_injective_iff] at hg ⊢
    have e : (matrixMatrixDef_262 ℚ g).col = fun i => algebraMap ℤ ℚ ∘ g.col i := by
      ext i k
      simp
    rw [e]
    exact linearIndependent_algebraMap_comp_iff.2 hg
  obtain ⟨s, hs⟩ := (Matrix.toLin' (matrixMatrixDef_262 ℚ g)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hq)
  have h1 : LinearMap.toMatrix' s * matrixMatrixDef_262 ℚ g = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', hs, Matrix.toLin'_one]
  have h2 (x : ι → A.M.W) : arithmeticAction A.M.W (LinearMap.toMatrix' s) (arithmeticAction A.M.W (matrixMatrixDef_262 ℚ g) x) = x := by
    rw [← core_arithmetic_eq_lem_24950, h1]
    ext i
    simp [matrix_sum_iff_lem_12, Matrix.one_apply]
  exact Function.LeftInverse.injective h2

theorem matrix_linear_eq_of_matrix_inj_lem {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) (S : A.M.Sub ι) :
    ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 g S) = ConvexMeasureNs826.matrixLinearDef_900 S := matrix_linear_eq_of_matrix_inj_lem_2 (inj_prop_of_matrix_lem_4 hg) S

theorem matrix_linear_le_lem_1648 (U : A.M.Sub Unit) : 0 ≤ Real.binEntropy (ConvexMeasureNs826.matrixLinearDef_900 U) :=
  Real.binEntropy_nonneg ENNReal.toReal_nonneg ((ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone le_top).trans A.mass.le)

end MatrixLinearNs1942
end MatrixLinearNs110
end PlacedTensorLiouville
