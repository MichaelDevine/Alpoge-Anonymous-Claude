module
public import Proofs.MatrixLinear.PlacedTensorLiouvilleSubmoduleMatrixSumPart3

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace MatrixLinearNs110
namespace MatrixLinearNs1942
variable {A : MatrixLinearNs110} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

def MatrixLinearNs62 (S : A.M.Sub ι) (S' : A.M.Sub κ) : Prop := ∃ e : ι ≃ κ, combinatoricsGraphDef_24 e S = S'

theorem matrix_linear_eq_lem_12528 {S : A.M.Sub ι} {S' : A.M.Sub κ} (e : ι ≃ κ)
    (h : ∀ x : κ → A.M.W, (fun i => x (e i)) ∈ S.1 ↔ x ∈ S'.1) : combinatoricsGraphDef_24 e S = S' := by
  refine submodule_matrix_sum_eq_lem fun x => ?_
  rw [matrix_linear_iff_lem_1054]
  exact h x

theorem matrix_linear_iff_lem_280 {S : A.M.Sub ι} {S' : A.M.Sub κ} {e : ι ≃ κ} (h : combinatoricsGraphDef_24 e S = S') (x : κ → A.M.W) :
    (fun i => x (e i)) ∈ S.1 ↔ x ∈ S'.1 := by
  subst h
  exact (matrix_linear_iff_lem_1054 e S x).symm

theorem MatrixLinearNs62.core_arithmetic_eq_lem_114 (S : A.M.Sub ι) : MatrixLinearNs62 S S := ⟨Equiv.refl ι, matrix_linear_eq_lem_12528 _ fun _ => Iff.rfl⟩

theorem MatrixLinearNs62.symm {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : MatrixLinearNs62 S S') : MatrixLinearNs62 S' S := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, matrix_linear_eq_lem_12528 _ fun x => ?_⟩
  have key := matrix_linear_iff_lem_280 he (fun k => x (e.symm k))
  simp only [Equiv.symm_apply_apply] at key
  exact key.symm

theorem MatrixLinearNs62.trans {S : A.M.Sub ι} {S' : A.M.Sub κ} {S'' : A.M.Sub μ} (h : MatrixLinearNs62 S S') (h' : MatrixLinearNs62 S' S'') :
    MatrixLinearNs62 S S'' := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := h'
  exact ⟨e.trans f, matrix_linear_eq_lem_12528 _ fun x => (matrix_linear_iff_lem_280 he fun k => x (f k)).trans (matrix_linear_iff_lem_280 hf x)⟩

theorem MatrixLinearNs62.matrix_linear_prop_lem_1388 {S : A.M.Sub ι} {S' : A.M.Sub κ} {T : A.M.Sub μ} {T' : A.M.Sub ν} (h : MatrixLinearNs62 S S') (h' : MatrixLinearNs62 T T') :
    MatrixLinearNs62 (matrix_linear_prop_lem_1388 S T) (matrix_linear_prop_lem_1388 S' T') := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := h'
  refine ⟨e.sumCongr f, matrix_linear_eq_lem_12528 _ fun x => ?_⟩
  simp only [matrix_linear_iff_lem_132, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr]
  exact and_congr (matrix_linear_iff_lem_280 he fun k => x (.inl k)) (matrix_linear_iff_lem_280 hf fun k => x (.inr k))

theorem MatrixLinearNs62.card_eq_lem_300 {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : MatrixLinearNs62 S S') (n : ℕ) : MatrixLinearNs62 (card_eq_lem_300 n S) (card_eq_lem_300 n S') := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.prodCongr (Equiv.refl _), matrix_linear_eq_lem_12528 _ fun x => ?_⟩
  simp only [matrix_linear_iff_lem_6, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply]
  exact forall_congr' fun j => matrix_linear_iff_lem_280 he fun k => x (k, j)

theorem matrix_linear_eq_lem_2712 (S : A.M.Sub ι) (T : A.M.Sub κ) : MatrixLinearNs62 (matrix_linear_prop_lem_1388 S T) (matrix_linear_prop_lem_1388 T S) := ⟨Equiv.sumComm ι κ, matrix_linear_eq_lem_12528 _ fun x => by simp [matrix_linear_iff_lem_132, and_comm]⟩

theorem matrix_linear_prop_lem_228 (S : A.M.Sub ι) (T : A.M.Sub κ) (V : A.M.Sub μ) :
    MatrixLinearNs62 (matrix_linear_prop_lem_1388 (matrix_linear_prop_lem_1388 S T) V) (matrix_linear_prop_lem_1388 S (matrix_linear_prop_lem_1388 T V)) := ⟨Equiv.sumAssoc ι κ μ, matrix_linear_eq_lem_12528 _ fun x => by simp [matrix_linear_iff_lem_132, and_assoc]⟩

theorem matrix_linear_eq_lem_5718 [IsEmpty κ] (S : A.M.Sub ι) (T : A.M.Sub κ) : MatrixLinearNs62 (matrix_linear_prop_lem_1388 S T) S := by
  refine ⟨Equiv.sumEmpty ι κ, matrix_linear_eq_lem_12528 _ fun x => ?_⟩
  have h0 : (fun k : κ => x (Equiv.sumEmpty ι κ (.inr k))) = 0 := funext fun k => isEmptyElim k
  rw [matrix_linear_iff_lem_132, h0]
  simp only [Equiv.sumEmpty_apply_inl]
  exact and_iff_left T.1.zero_mem

theorem matrix_linear_prop_lem_2134 (n : ℕ) (S : A.M.Sub ι) (T : A.M.Sub κ) :
    MatrixLinearNs62 (card_eq_lem_300 n (matrix_linear_prop_lem_1388 S T)) (matrix_linear_prop_lem_1388 (card_eq_lem_300 n S) (card_eq_lem_300 n T)) := ⟨Equiv.sumProdDistrib ι κ (Fin n), matrix_linear_eq_lem_12528 _ fun x => by
  simp [card_eq_lem_300, matrix_linear_iff_lem_6, matrix_linear_iff_lem_132, forall_and]⟩

theorem matrix_linear_eq_lem_3864 (n : ℕ) (U : ι → A.M.Sub Unit) :
    card_eq_lem_300 n (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U) = ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun p : ι × Fin n => U p.1 := by
  refine submodule_matrix_sum_eq_lem fun x => ?_
  simp only [card_eq_lem_300, matrix_linear_iff_lem_6, matrix_linear_iff_lem_502, Prod.forall]
  exact forall_comm

theorem matrix_linear_eq_lem_9310 (m n : ℕ) (S : A.M.Sub ι) : MatrixLinearNs62 (card_eq_lem_300 m (card_eq_lem_300 n S)) (card_eq_lem_300 (n * m) S) := by
  refine ⟨(Equiv.prodAssoc ι (Fin n) (Fin m)).trans ((Equiv.refl ι).prodCongr finProdFinEquiv),
    matrix_linear_eq_lem_12528 _ fun x => ?_⟩
  simp only [card_eq_lem_300, matrix_linear_iff_lem_6, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply, Prod.map,
    Equiv.refl_apply]
  constructor
  · intro hx k
    have hk := hx (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1
    simp only [Prod.mk.eta, Equiv.apply_symm_apply] at hk
    exact hk
  · intro hx j j'
    exact hx _

def matrixLinearDef_662 (ι : Type) (n : ℕ) : ι ⊕ ι × Fin n ≃ ι × Fin (n + 1) where
  toFun := Sum.elim (fun i => (i, 0)) fun p => (p.1, p.2.succ)
  invFun p := Fin.cases (.inl p.1) (fun j => .inr (p.1, j)) p.2
  left_inv := by rintro (i | ⟨i, j⟩) <;> simp
  right_inv := by
    rintro ⟨i, j⟩
    induction j using Fin.cases <;> simp

theorem matrix_linear_eq_lem_13848 {n : ℕ} (S : Fin (n + 1) → A.M.Sub ι) :
    combinatoricsGraphDef_24 (matrixLinearDef_662 ι n) (matrix_linear_prop_lem_1388 (S 0) (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun j : Fin n => S j.succ)) = CoreArithmeticNs170.Sub.coreArithmeticDef_34 S := by
  refine submodule_matrix_sum_eq_lem fun x => ?_
  simp only [matrix_linear_iff_lem_1054, matrix_linear_iff_lem_132, matrix_linear_iff_lem_6, Fin.forall_fin_succ (P := fun j => (fun i => x (i, j)) ∈ (S j).1)]
  rfl

theorem matrix_inj_eq_lem_36 (n : ℕ) (S : A.M.Sub ι) : MatrixLinearNs62 (matrix_linear_prop_lem_1388 S (card_eq_lem_300 n S)) (card_eq_lem_300 (n + 1) S) := ⟨matrixLinearDef_662 ι n, matrix_linear_eq_lem_13848 fun _ => S⟩

theorem matrix_linear_eq_of_matrix_inj_lem_2 {t : Matrix κ ι ℚ} (ht : Function.Injective (arithmeticAction A.M.W t)) (S : A.M.Sub ι) :
    ConvexMeasureNs826.matrixLinearDef_900 (CoreArithmeticNs170.Sub.map t S : A.M.Sub κ) = ConvexMeasureNs826.matrixLinearDef_900 S := by
  have hk : CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t (⊥ : A.M.Sub κ) = ⊥ := submodule_matrix_sum_eq_lem fun x => by
    rw [matrix_linear_iff_of_matrix_lem, submodule_iff_lem_2, submodule_iff_lem_2]
    exact ⟨fun hx => ht (hx.trans (map_zero _).symm), fun hx => hx ▸ map_zero _⟩
  rw [ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 t S, hk, inf_bot_eq, ConvexMeasureNs826.convex_measure_eq_zero_lem_754, add_zero]

theorem MatrixLinearNs62.matrix_linear_eq_lem_11716 {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : MatrixLinearNs62 S S') : ConvexMeasureNs826.matrixLinearDef_900 S = ConvexMeasureNs826.matrixLinearDef_900 S' := by
  obtain ⟨e, rfl⟩ := h
  refine (matrix_linear_eq_of_matrix_inj_lem_2 (fun x y hxy => ?_) S).symm
  rw [matrix_linear_ne_lem_76, matrix_linear_ne_lem_76] at hxy
  funext i
  simpa using congrFun hxy (e i)

theorem matrix_linear_eq_zero_lem_1028 [IsEmpty ι] (S : A.M.Sub ι) : ConvexMeasureNs826.matrixLinearDef_900 S = 0 := by
  have hS : S = ⊥ := submodule_matrix_sum_eq_lem fun x => by
    have hx : x = 0 := funext fun i => isEmptyElim i
    subst hx
    exact iff_of_true S.1.zero_mem (⊥ : A.M.Sub ι).1.zero_mem
  rw [hS, ConvexMeasureNs826.convex_measure_eq_zero_lem_754]

theorem sum_eq_lem_2628 {n : ℕ} (S : Fin n → A.M.Sub ι) :
    ConvexMeasureNs826.matrixLinearDef_900 (CoreArithmeticNs170.Sub.coreArithmeticDef_34 S : A.M.Sub (ι × Fin n)) = ∑ j, ConvexMeasureNs826.matrixLinearDef_900 (S j) := ConvexMeasureNs826.card_sum_eq_lem_26 S

theorem sum_eq_lem_2480 (n : ℕ) (S : A.M.Sub ι) : ConvexMeasureNs826.matrixLinearDef_900 (card_eq_lem_300 n S) = n * ConvexMeasureNs826.matrixLinearDef_900 S := by
  rw [card_eq_lem_300, ConvexMeasureNs826.card_sum_eq_lem_26]
  simp

theorem sum_eq_lem_2432 (U : ι → A.M.Sub Unit) : ConvexMeasureNs826.matrixLinearDef_900 (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U) = ∑ j, ConvexMeasureNs826.matrixLinearDef_900 (U j) := by
  rw [matrix_linear_eq_lem_4232, ← MatrixLinearNs62.matrix_linear_eq_lem_11716 ⟨Equiv.uniqueProd ι Unit, rfl⟩, ConvexMeasureNs826.card_sum_eq_lem_26]

theorem matrix_linear_eq_lem_10212 (S : A.M.Sub (ι ⊕ κ)) : ConvexMeasureNs826.matrixLinearDef_900 (flat S) + ConvexMeasureNs826.matrixLinearDef_900 (core_arithmetic_eq_lem_20108 S) = ConvexMeasureNs826.matrixLinearDef_900 S := by
  have det_exists_lem_30 : S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ (matrixDef_212 ι κ)) ⊥ = CoreArithmeticNs170.Sub.map (matrixMatrixDef_262 ℚ (matrixDef_774 ι κ)) (flat S) := by
    refine submodule_matrix_sum_eq_lem fun x => ?_
    rw [matrix_linear_iff_lem_16, matrix_linear_iff_of_matrix_lem, matrix_linear_eq_lem_9434, submodule_iff_lem_2, polynomial_rings_iff_lem_6]
    constructor
    · rintro ⟨hx, h0⟩
      have hx' : Sum.elim (fun _ => 0) (fun k => x (.inr k)) = x := by
        funext z
        cases z with
        | inl i => exact (congrFun h0 i).symm
        | inr k => rfl
      refine ⟨fun k => x (.inr k), ?_, ?_⟩
      · rw [matrix_linear_iff_lem_1040, hx']
        exact hx
      · rw [abs_lt_lem_460, hx']
    · rintro ⟨y, hy, rfl⟩
      rw [matrix_linear_iff_lem_1040] at hy
      rw [abs_lt_lem_460]
      exact ⟨hy, rfl⟩
  have hinj : Function.Injective (arithmeticAction A.M.W (matrixMatrixDef_262 ℚ (matrixDef_774 ι κ))) := fun y y' h_step_hyp_19990 => by
    rw [abs_lt_lem_460, abs_lt_lem_460] at h_step_hyp_19990
    funext k
    exact congrFun h_step_hyp_19990 (.inr k)
  rw [ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (matrixMatrixDef_262 ℚ (matrixDef_212 ι κ)) S, det_exists_lem_30, matrix_linear_eq_of_matrix_inj_lem_2 hinj, add_comm]

omit [Fintype κ] in
theorem core_arithmetic_eq_lem_24950 (s : Matrix κ μ ℚ) (t : Matrix μ ι ℚ) (x : ι → A.M.W) :
    arithmeticAction A.M.W (s * t) x = arithmeticAction A.M.W s (arithmeticAction A.M.W t x) := PlacedTensorLiouville.core_arithmetic_eq_lem_24950 s t x

theorem inj_prop_of_matrix_lem_4 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    Function.Injective (arithmeticAction A.M.W (matrixMatrixDef_262 ℚ g)) := by
  classical
  have hq : ∀ u : ι → ℚ, (matrixMatrixDef_262 ℚ g).mulVec u = 0 → u = 0 := by
    intro u hu
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ) Finset.univ u
    choose z hz using fun i => hb i (Finset.mem_univ i)
    have h_ne_zero_hyp_186 : g.mulVec z = 0 := by
      funext k
      have hk := congrFun hu k
      apply Int.cast_injective (α := ℚ)
      simp only [Matrix.mulVec, dotProduct, matrixMatrixDef_262, Matrix.map_apply, Pi.zero_apply] at hk ⊢
      push_cast
      simp only [algebraMap_int_eq, eq_intCast] at hz
      simp only [hz, zsmul_eq_mul]
      rw [← mul_zero ((b : ℤ) : ℚ), ← hk, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h_step_hyp_21172 : z = 0 := hg (h_ne_zero_hyp_186.trans (Matrix.mulVec_zero g).symm)
    funext i
    have hi := hz i
    rw [h_step_hyp_21172, Pi.zero_apply, map_zero, zsmul_eq_mul] at hi
    have polynomial_rings_eq_lem_496 : ((b : ℤ) : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.coe_ne_zero b
    exact (mul_eq_zero.mp hi.symm).resolve_left polynomial_rings_eq_lem_496
  have hinj : Function.Injective (Matrix.toLin' (matrixMatrixDef_262 ℚ g)) := fun v w hvw => by
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply] at hvw
    exact sub_eq_zero.mp (hq _ (by rw [Matrix.mulVec_sub, hvw, sub_self]))
  obtain ⟨h, hh⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr hinj)
  have hs : LinearMap.toMatrix' h * matrixMatrixDef_262 ℚ g = 1 := by
    rw [← LinearMap.toMatrix'_toLin' (matrixMatrixDef_262 ℚ g), ← LinearMap.toMatrix'_comp, hh, LinearMap.toMatrix'_id]
  intro x y hxy
  have key := congrArg (arithmeticAction A.M.W (LinearMap.toMatrix' h)) hxy
  rwa [← PlacedTensorLiouville.core_arithmetic_eq_lem_24950, ← PlacedTensorLiouville.core_arithmetic_eq_lem_24950, hs, PlacedTensorLiouville.core_arithmetic_eq_lem_248, PlacedTensorLiouville.core_arithmetic_eq_lem_248] at key

theorem matrix_linear_eq_of_matrix_inj_lem {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) (S : A.M.Sub ι) :
    ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 g S) = ConvexMeasureNs826.matrixLinearDef_900 S := matrix_linear_eq_of_matrix_inj_lem_2 (inj_prop_of_matrix_lem_4 hg) S

theorem matrix_linear_le_lem_1648 (U : A.M.Sub Unit) : 0 ≤ Real.binEntropy (ConvexMeasureNs826.matrixLinearDef_900 U) := by
  have h0 : 0 ≤ ConvexMeasureNs826.matrixLinearDef_900 U := ENNReal.toReal_nonneg
  refine Real.binEntropy_nonneg h0 ((ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone (le_top : U ≤ ⊤)).trans ?_)
  rw [ConvexMeasureNs826.card_eq_lem_38, A.mass]
  simp

end MatrixLinearNs1942
end MatrixLinearNs110
end PlacedTensorLiouville
