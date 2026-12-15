import Proofs.MatrixLinear.CoreArithmeticNs170AbelianHeightsNs314
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.CoreArithmeticNs170
open Matrix Finset Pointwise
variable {m a b : ℕ} {T : ℝ} {x y : M m ℝ}
section
variable (h : 2 ≤ T)
include h
end
theorem matrix_linear_exists_lem_526 (m : ℕ) : PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 m) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 3) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun c => ∀ (s : Set (M m ℝ)) (π : M m ℝ →ₐ[ℝ] M m ℝ) (T : ℝ), 2 ≤ T → 1 ∈ s → (∀ x, (π x).trace = x.trace) →
    (∀ x ∈ s, x ∈ matrixMatrixDef_34.range ∧ AbelianHeightsNs314 T 1 (π x)) → (∀ x ∈ Algebra.adjoin ℝ s, (∀ y ∈ Algebra.adjoin ℝ s, (x * y).trace = 0) → x = 0) →
    ∃ N w w' Δ, ArtinGaloisJoinNs (N := N) (Algebra.adjoin ℝ s) (Submodule.span ℤ s ^ (m * m + 1)) π T c w w' Δ := by
  obtain ⟨k, hk⟩ : ∃ k, k = (1 + m) * (m * m + 1) := ⟨_, rfl⟩
  try have h_eq_hyp_5898 := PureShimuraBounds.CoreArithmeticNs3752.ArtinGaloisNs1958.eq hk
  obtain ⟨l, hl⟩ : ∃ l, l = (m * m).factorial + (k + k + m + m) * (m * m) := ⟨_, rfl⟩
  try have h_eq_hyp_5898 := PureShimuraBounds.CoreArithmeticNs3752.ArtinGaloisNs1958.eq hl
  refine ⟨l + k + m * m, fun s π T h o tr b nd => ?_⟩
  have mvpolyPolyDef_182 : Monotone fun j => Submodule.span ℝ (s ^ j) := fun i j l => Submodule.span_mono (Set.pow_subset_pow_right o l)
  have fr : ∀ V : Submodule ℝ (M m ℝ), Module.finrank ℝ V ≤ m * m := fun V => V.finrank_le.trans_eq (by simp [Module.finrank_matrix])
  have wd : ∀ j, ∀ x ∈ s ^ j, x ∈ Algebra.adjoin ℝ s ∧ x ∈ matrixMatrixDef_34.range ∧ AbelianHeightsNs314 T ((1 + m) * j) (π x) := fun j => by
    induction j with
    | zero =>
      rintro _ rfl
      exact ⟨one_mem _, one_mem _, fun i j => by rw [map_one, one_apply]; split_ifs <;> simp⟩
    | succ j ih =>
      rintro _ ⟨x, u, y, v, rfl⟩
      exact ⟨mul_mem (ih x u).1 (Algebra.subset_adjoin v), mul_mem (ih x u).2.1 (b y v).1,
        map_mul π x y ▸ ((ih x u).2.2.mul h (b y v).2).mono h (by grind)⟩
  have top : ∀ x ∈ Algebra.adjoin ℝ s, x ∈ Submodule.span ℝ (s ^ (m * m + 1)) := by
    obtain ⟨j, l, e⟩ : ∃ j < m * m + 1, Submodule.span ℝ (s ^ j) = Submodule.span ℝ (s ^ (j + 1)) := by
      by_contra! n
      have : ∀ j ≤ m * m + 1, j ≤ Module.finrank ℝ (Submodule.span ℝ (s ^ j)) := fun j => j.rec (fun _ => Nat.zero_le _)
        fun j ih l => (ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt ((mvpolyPolyDef_182 j.le_succ).lt_of_ne (n j l)))
      exact absurd ((this _ le_rfl).trans (fr _)) (by omega)
    refine fun x u => mvpolyPolyDef_182 l.le ((Algebra.adjoin_eq_span ℝ s).le.trans (Submodule.span_le.2 fun x u => ?_) u)
    induction u using Submonoid.closure_induction_right with
    | one => exact mvpolyPolyDef_182 j.zero_le (Submodule.subset_span rfl)
    | mul_right x _ y v ih =>
      refine e.ge ?_
      rw [pow_succ, ← Submodule.span_mul_span]
      exact Submodule.mul_mem_mul ih (Submodule.subset_span v)
  obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (s ^ (m * m + 1))
  have WittSubspaceWeightNs10 := fr (Submodule.span ℝ (s ^ (m * m + 1)))
  rw [← complexAnalyticDef_38] at top
  clear complexAnalyticDef_38
  generalize Module.finrank ℝ (Submodule.span ℝ (s ^ (m * m + 1))) = N at w abelianHeightsDef_260 complexAnalyticDef_128 WittSubspaceWeightNs10 top
  choose W hW using fun i => (wd _ _ (abelianHeightsDef_260 i)).2.1
  obtain ⟨G, hG⟩ : ∃ G : M N ℤ, ∀ i j, (w i * w j).trace = matrixMatrixDef_34 G i j :=
    ⟨of fun i j => (W i * W j).trace, fun i j => by rw [← hW, ← hW, ← map_mul, card_abs_le_lem_106]; rfl⟩
  have IsMatrixSumEqPred2 : (matrixMatrixDef_34 G)ᵀ = matrixMatrixDef_34 G := Matrix.ext fun i j => by rw [transpose_apply, ← hG, ← hG, trace_mul_comm]
  have mvpoly_poly_eq_lem_1986 : ∀ i, AbelianHeightsNs314 T k (π (w i)) := fun i => hk ▸ (wd _ _ (abelianHeightsDef_260 i)).2.2
  have polynomial_rings_eq_lem_4406 : AbelianHeightsNs314 T (k + k + m + m) (matrixMatrixDef_34 G) := fun i j => by
    rw [← hG, ← tr, map_mul]
    exact sum_le_lem_220 h fun p => (mvpoly_poly_eq_lem_1986 i).mul h (mvpoly_poly_eq_lem_1986 j) p p
  have polynomial_rings_eq_lem_3516 : ∀ x : M N ℝ, AbelianHeightsNs314 T (k + k + m + m) x → |x.det| ≤ T ^ l := fun x u =>
    (u.det h).trans (computable_le_lem_16 h (hl ▸ add_le_add (Nat.factorial_le WittSubspaceWeightNs10) (Nat.mul_le_mul_left _ WittSubspaceWeightNs10)))
  have d : (G.det : ℝ) = (matrixMatrixDef_34 G).det := (Int.castRingHom ℝ).map_det G
  have ad : ∀ i j, (G.adjugate i j : ℝ) = (matrixMatrixDef_34 G).adjugate i j := congrFun₂ ((Int.castRingHom ℝ).map_adjugate G)
  have t1 : ∀ (c : Fin N → ℝ) j, ((∑ i, c i • w i) * w j).trace = (c ᵥ* matrixMatrixDef_34 G) j := fun c j => by
    simp [sum_mul, hG, vecMul, dotProduct]
  have t2 : ∀ (x : M m ℝ) i, (x * ∑ j, G.adjugate i j • w j).trace = ((matrixMatrixDef_34 G).adjugate *ᵥ fun j => (x * w j).trace) i := fun x i => by
    simp only [mul_sum, mul_smul_comm, trace_sum, trace_smul, zsmul_eq_mul (_ : ℝ), ad]
    rfl
  have submodule_eq_lem_196 : ∀ i, w i ∈ Submodule.span ℤ s ^ (m * m + 1) := fun i => Submodule.span_pow (R := ℤ) s _ ▸ Submodule.subset_span (abelianHeightsDef_260 i)
  refine ⟨N, w, fun i => ∑ j, G.adjugate i j • w j, G.det, ⟨by omega, fun z => ?_, d ▸ (polynomial_rings_eq_lem_3516 _ polynomial_rings_eq_lem_4406).trans (computable_le_lem_16 h (by omega))⟩,
    fun i => ⟨submodule_eq_lem_196 i, sum_mem fun j _ => Submodule.smul_mem _ _ (submodule_eq_lem_196 j), (mvpoly_poly_eq_lem_1986 i).mono h (by omega), ?_, ?_⟩, fun x u => ?_⟩
  · obtain ⟨c, c0, e⟩ := exists_vecMul_eq_zero_iff.2 (d.symm.trans (Int.cast_eq_zero.2 z))
    refine c0 (funext (Fintype.linearIndependent_iff.1 complexAnalyticDef_128 c (nd _ (sum_mem fun i _ => Subalgebra.smul_mem _ (wd _ _ (abelianHeightsDef_260 i)).1 _)
      fun y u => ?_)))
    obtain ⟨c', rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (top y u)
    simp [mul_sum, t1, e]
  · rw [map_sum]
    refine (AbelianHeightsNs314.core_arithmetic_prop_lem_8 (a := l + k) h fun j p q => ?_).mono h (by omega)
    rw [map_zsmul, Matrix.smul_apply, zsmul_eq_mul, ad, adjugate_apply]
    refine combinatorics_graph_ne_zero_lem_356 h (polynomial_rings_eq_lem_3516 _ fun u v => ?_) (mvpoly_poly_eq_lem_1986 j p q)
    rw [updateRow_apply, Pi.single_apply]
    split_ifs
    exacts [abs_one.trans_le (one_le_pow₀ (one_le_two.trans h)), abs_zero.trans_le (by positivity), polynomial_rings_eq_lem_4406 u v]
  · simp only [t2, hG, d]
    exact (congrFun₂ ((congrArg _ IsMatrixSumEqPred2).trans (adjugate_mul _)) i i).trans (by simp)
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (top x u)
  simp only [t2, t1]
  simp only [← Int.cast_smul_eq_zsmul ℝ, d, ad, smul_sum, smul_smul]
  refine ⟨sum_congr rfl fun i _ => ?_, Eq.trans (sum_congr rfl fun i _ => ?_) sum_comm⟩
  · rw [show (fun j => (c ᵥ* matrixMatrixDef_34 G) j) = matrixMatrixDef_34 G *ᵥ c by rw [← vecMul_transpose, IsMatrixSumEqPred2], mulVec_mulVec, adjugate_mul]
    simp [smul_mulVec]
  · rw [← sum_smul]
    exact congrArg (· • w i) ((congrFun (vecMul_vecMul c (matrixMatrixDef_34 G) (matrixMatrixDef_34 G).adjugate) i).trans (by simp [mul_adjugate, vecMul_smul])).symm
end PureShimura.MatrixLinearNs1676.CoreArithmeticNs170
