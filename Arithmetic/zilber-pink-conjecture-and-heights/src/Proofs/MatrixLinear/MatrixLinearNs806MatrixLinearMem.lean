import Proofs.MatrixLinear.MatrixLinearNs806MatrixLinear1608

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.MatrixLinearNs806
open Matrix Module PureShimura.L
variable {D : PolynomialRingsNs280} {U U' V W : MatrixLinearNs1520 D.n} {u u' : ℕ → CoreArithmeticNs1920 D.n ℤ}

theorem matrix_linear_mem_lem_1066 (h : ∀ x ∈ U, ∀ x' ∈ V, ad D.L ℚ x *ᵥ x' ∈ W) {y z : IsPolynomialRingsEqPred490 D.n MatrixLinearNs2008} (a : y ∈ matrixLinearDef_1608 U) (b : z ∈ matrixLinearDef_1608 V) :
    ad D.L MatrixLinearNs2008 y *ᵥ z ∈ matrixLinearDef_1608 W := by
  rw [matrix_eq_lem_1910]
  refine neg_mem (tensor_liouville_le_lem_8 (fun x c => ?_) y a)
  rw [matrix_eq_lem_1910, matrix_linear_eq_lem_6104]
  exact neg_mem (matrix_linear_eq_zero_lem_158 (h x c) b)
theorem matrix_linear_iff_lem_1126 {y : IsPolynomialRingsEqPred490 D.n MatrixLinearNs2008} : y ∈ matrixLinearDef_1608 (D.cen U) ↔ ∀ x ∈ matrixLinearDef_1608 U, ad D.L MatrixLinearNs2008 x *ᵥ y = 0 :=
  ⟨fun h _ a => matrix_linear_eq_zero_lem_1586 (matrix_linear_mem_lem_1066 (fun x b _ c => matrix_linear_iff_lem_1120.1 c x b) a h),
    fun h φ => matrix_linear_iff_lem_1120.2 fun x a => matrix_linear_exists_lem_384 (by rw [← matrix_linear_eq_lem_6104]; exact h _ (matrix_linear_iff_lem_934.2 a)) φ⟩
def core_arithmetic_eq_of_tendsto_lem (D : PolynomialRingsNs280) (U : MatrixLinearNs1520 D.n) : MatrixLinearNs1520 D.n :=
  ⨅ x ∈ U, LinearMap.ker (replicateRow (Fin 1) (matrix_linear_mem_lem_2370 D.L ℚ *ᵥ x)).mulVecLin
theorem submodule_iff_lem_112 {z : IsPolynomialRingsEqPred490 D.n ℚ} : z ∈ core_arithmetic_eq_of_tendsto_lem D U ↔ ∀ x ∈ U, matrixLinearDef_2 D z x = 0 := by
  simp only [core_arithmetic_eq_of_tendsto_lem, Submodule.mem_iInf, LinearMap.mem_ker, matrixLinearDef_2, dotProduct_comm z]
  exact forall₂_congr fun _ _ => ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
theorem matrix_linear_iff_lem_328 (φ : MatrixLinearNs2008 →ₗ[ℚ] ℚ) (y : IsPolynomialRingsEqPred490 D.n MatrixLinearNs2008) (x : IsPolynomialRingsEqPred490 D.n ℚ) : φ (matrixLinearDef_2 D y (matrix_linear_prop_lem_860 x)) = matrixLinearDef_2 D (φ ∘ y) x := by
  rw [matrixLinearDef_2, matrixLinearDef_2, matrix_eq_lem_1720, inj_eq_lem_20, dotProduct_comm, dotProduct_comm (φ ∘ y)]
  exact congrFun (sum_eq_lem_1640 φ (replicateRow (Fin 1) (matrix_linear_mem_lem_2370 D.L ℚ *ᵥ x)) y) 0
theorem matrix_linear_iff_lem_668 {y : IsPolynomialRingsEqPred490 D.n MatrixLinearNs2008} : y ∈ matrixLinearDef_1608 (core_arithmetic_eq_of_tendsto_lem D U) ↔ ∀ x ∈ matrixLinearDef_1608 U, matrixLinearDef_2 D y x = 0 := by
  refine ⟨fun h x a => ?_, fun h φ => submodule_iff_lem_112.2 fun x a => by rw [← matrix_linear_iff_lem_328, h _ (matrix_linear_iff_lem_934.2 a), map_zero]⟩
  have := tensor_liouville_le_lem_8 (g := replicateRow (Fin 1) y * matrix_linear_mem_lem_2370 D.L MatrixLinearNs2008) (W := ⊥) (fun z b => by
    rw [← mulVec_mulVec]
    exact funext fun _ => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ =>
      (matrix_linear_iff_lem_328 φ y z).trans (submodule_iff_lem_112.1 (h φ) z b)) x a
  rw [← mulVec_mulVec] at this
  exact congrFun this 0
theorem matrix_linear_iff_lem_776 {N : ℕ} {v : CoreArithmeticNs1920 D.n ℤ} :
    D.MatrixLinearNs80 U N v ↔ 0 < N ∧ ∀ x, matrixMatrixDef_106 v *ᵥ x ∈ U ∧ ((N : ℚ) • (1 : CoreArithmeticNs1920 D.n ℚ) - matrixMatrixDef_106 v) *ᵥ x ∈ core_arithmetic_eq_of_tendsto_lem D U := by
  have e : ∀ a, ((N : ℚ) • (1 : CoreArithmeticNs1920 D.n ℚ) - matrixMatrixDef_106 v) *ᵥ submoduleDef_248 a = (N : ℚ) • submoduleDef_248 a - submoduleDef_248 (v *ᵥ a) := fun a => by
    rw [sub_mulVec, smul_mulVec, one_mulVec, matrix_linear_eq_of_matrix_lem_974]
  refine and_congr_right fun _ => ⟨fun h x => combinatorics_graph_le_of_fin_place_lem_2 (U := ⊤) (W := U.comap (matrixMatrixDef_106 v).mulVecLin ⊓
    (core_arithmetic_eq_of_tendsto_lem D U).comap ((N : ℚ) • (1 : CoreArithmeticNs1920 D.n ℚ) - matrixMatrixDef_106 v).mulVecLin) (fun a _ => ⟨?_, ?_⟩) trivial, fun h a => ⟨?_, ?_⟩⟩
  · exact (congrArg (· ∈ U) (matrix_linear_eq_of_matrix_lem_974 v a)).mp (h a).1
  · exact (congrArg (· ∈ core_arithmetic_eq_of_tendsto_lem D U) (e a)).mpr (submodule_iff_lem_112.2 (h a).2)
  · exact (congrArg (· ∈ U) (matrix_linear_eq_of_matrix_lem_974 v a)).mpr (h _).1
  · exact submodule_iff_lem_112.1 (e a ▸ (h _).2)
theorem submodule_exists_lem_24 {N : ℕ} (h : D.SchemesCurvesNs30 U N) : ∃ v, D.MatrixLinearNs80 U N v := by
  choose b p q using fun j => h.2 (Pi.single j 1)
  refine ⟨of fun i j => b j i, matrix_linear_iff_lem_776.2 ⟨h.1, fun x => ?_⟩⟩
  rw [pi_eq_sum_univ' x, mulVec_sum, mulVec_sum]
  refine ⟨sum_mem fun j _ => ?_, sum_mem fun j _ => ?_⟩ <;> rw [mulVec_smul] <;> refine Submodule.smul_mem _ _ ?_
  · rw [mulVec_single_one]; exact p j
  · refine (congrArg (· ∈ core_arithmetic_eq_of_tendsto_lem D U) (funext fun i => ?_)).mp (submodule_iff_lem_112.2 (q j))
    by_cases e : i = j <;> simp [submoduleDef_248, e]
theorem matrix_linear_le_lem_2470 {N : ℕ} {v : CoreArithmeticNs1920 D.n ℤ} (h : D.MatrixLinearNs80 U N v) : U ⊓ core_arithmetic_eq_of_tendsto_lem D U ≤ ⊥ := fun z ⟨a, b⟩ =>
  eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_14 D.mem) (funext fun i => by
    have e := submodule_iff_lem_112.1 ((matrix_linear_iff_lem_776.1 h).2 (Pi.single i 1)).2 z a
    have e' := submodule_iff_lem_112.1 b _ ((matrix_linear_iff_lem_776.1 h).2 (Pi.single i 1)).1
    rw [matrixLinearDef_2, matrix_linear_eq_lem_2948] at e'
    rw [matrixLinearDef_2, sub_mulVec, sub_dotProduct, e', sub_zero, smul_mulVec, one_mulVec, smul_dotProduct, single_dotProduct, one_mul] at e
    exact (mul_eq_zero.1 e).resolve_left (Nat.cast_ne_zero.2 h.1.ne'))

theorem k : K := fun D u u' w U U' h => by
  have g := (matrix_linear_iff_lem_410 w.c).1 h
  refine ⟨mvpoly_poly_finrank_exists_lem w.i g, fun V V' h' => ?_, matrix_linear_prop_lem_396 w.c fun x a => ?_, (matrix_linear_iff_lem_410 w.symm.c).2 fun y a => matrix_linear_iff_lem_1126.2 fun x b => ?_,
    fun r => ?_⟩
  · have g' := (matrix_linear_iff_lem_410 w.c).1 h'
    refine ⟨(matrix_linear_iff_lem_410 w.c).2 fun y a => matrix_linear_mem_lem_2290 (g y (matrix_linear_le_lem_1728 inf_le_left a)) (g' y (matrix_linear_le_lem_1728 inf_le_right a)),
      matrix_linear_prop_lem_396 w.c fun x a => ?_⟩
    obtain ⟨b, p, c, q, rfl⟩ := Submodule.mem_sup.1 a
    rw [map_add, mulVec_add]
    exact add_mem (matrix_linear_le_lem_1728 le_sup_left (g _ (matrix_linear_iff_lem_934.2 p))) (matrix_linear_le_lem_1728 le_sup_right (g' _ (matrix_linear_iff_lem_934.2 q)))
  · refine (Submodule.span_le (p := (((matrixLinearDef_1608 (D.deriv_sum_eq_of_coeff_lem U')).comap (artinGaloisDef_8 u).mulVecLin).restrictScalars ℚ).comap matrix_linear_prop_lem_860)).2 ?_ a
    rintro _ ⟨b, p, c, q, rfl⟩
    show artinGaloisDef_8 u *ᵥ matrix_linear_prop_lem_860 _ ∈ matrixLinearDef_1608 _
    rw [← inj_eq_lem_20, ← matrix_linear_eq_lem_6104, w.h.matrix_linear_le_of_matrix_lem_2]
    refine matrix_linear_mem_lem_1066 (fun x a x' b => ?_) (g _ (matrix_linear_iff_lem_934.2 p)) (g _ (matrix_linear_iff_lem_934.2 q))
    exact Submodule.subset_span ⟨x, a, x', b, rfl⟩
  · rw [← w.symm.core_arithmetic_iff_lem_206 x, ← w.symm.h.matrix_linear_le_of_matrix_lem_2, matrix_linear_iff_lem_1126.1 a _ (g x b), mulVec_zero]
  have g' := (abs_le_of_sum_lem w.i g r).1
  refine ⟨(matrix_linear_iff_lem_410 w.symm.c).2 g', fun N v N' p d => ?_⟩
  obtain ⟨t, q⟩ := submodule_exists_lem_24 d
  obtain ⟨matrix_linear_eq_lem_1198, p⟩ := matrix_linear_iff_lem_776.1 p
  obtain ⟨h_dvd_hyp_218, q'⟩ := matrix_linear_iff_lem_776.1 q
  have z : (N' : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h_dvd_hyp_218.ne'
  have s : ∀ x, ((N / N' : ℚ) • matrixMatrixDef_106 t) *ᵥ x ∈ U' ∧ ((N : ℚ) • (1 : CoreArithmeticNs1920 D.n ℚ) - (N / N' : ℚ) • matrixMatrixDef_106 t) *ᵥ x ∈ core_arithmetic_eq_of_tendsto_lem D U' := fun x => by
    rw [show (N : ℚ) • (1 : CoreArithmeticNs1920 D.n ℚ) = (N / N' : ℚ) • (N' : ℚ) • 1 by rw [smul_smul, div_mul_cancel₀ _ z], ← smul_sub,
      smul_mulVec, smul_mulVec]
    exact ⟨U'.smul_mem _ (q' x).1, Submodule.smul_mem _ _ (q' x).2⟩
  have e : artinGaloisDef_8 (fun M => u M * v * u' M) = injDef_100 ((N / N' : ℚ) • matrixMatrixDef_106 t) := mulVec_injective (funext fun y => by
    rw [matrix_eq_lem_62, matrix_eq_lem_62, core_arithmetic_eq_of_matrix_lem_304, ← mulVec_mulVec, ← mulVec_mulVec, ← sub_eq_zero]
    refine matrix_linear_eq_zero_lem_1586 (matrix_linear_le_lem_1728 (matrix_linear_le_lem_2470 q) (matrix_linear_mem_lem_2290 (sub_mem (g _ (matrix_linear_eq_zero_lem_158 (fun x _ => (p x).1) (matrix_linear_eq_zero_lem_730 _)))
      (matrix_linear_eq_zero_lem_158 (fun x _ => (s x).1) (matrix_linear_eq_zero_lem_730 _))) ?_))
    have a := sub_mem (matrix_linear_eq_zero_lem_158 (fun x _ => (s x).2) (matrix_linear_eq_zero_lem_730 y)) (matrix_linear_iff_lem_668.2 fun x b => (congrArg _ (w.core_arithmetic_iff_lem_206 x).symm).trans
      ((w.k _ _).trans (matrix_linear_iff_lem_668.1 (matrix_linear_eq_zero_lem_158 (fun x _ => (p x).2) (matrix_linear_eq_zero_lem_730 (artinGaloisDef_8 u' *ᵥ y))) _ (g' x b))))
    rwa [map_sub, map_sub, map_smul, matrix_eq_lem_186, sub_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, one_mulVec,
      mulVec_sub, mulVec_smul, w.core_arithmetic_iff_lem_206, sub_sub_sub_cancel_left] at a)
  obtain ⟨v', ev⟩ := matrix_linear_exists_of_coprime_lem_2 ((w.c.mul (.const v)).mul w.symm.c) e
  refine ⟨v', matrix_linear_iff_lem_776.2 ⟨matrix_linear_eq_lem_1198, ev ▸ s⟩, (matrix_linear_iff_lem_904 w.c w.c).2 ?_⟩
  rw [← ev, ← e, matrix_eq_lem_62, matrix_eq_lem_62, core_arithmetic_eq_of_matrix_lem_304, mul_assoc, w.symm.i, mul_one]

end PureShimura.MatrixLinearNs806
