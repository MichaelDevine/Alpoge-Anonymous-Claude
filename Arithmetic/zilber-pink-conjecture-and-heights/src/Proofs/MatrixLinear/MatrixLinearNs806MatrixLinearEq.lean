import Proofs.MatrixLinear.MatrixLinearNs806MatrixLinearMem

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.MatrixLinearNs806
open Matrix Module PureShimura.L

theorem matrix_linear_eq_lem_4726 (D : PolynomialRingsNs280) (a b : IsPolynomialRingsEqPred490 D.n ℚ) : matrixLinearDef_2 D (matrix_linear_prop_lem_860 a) (matrix_linear_prop_lem_860 b) = algebraMap ℚ MatrixLinearNs2008 (matrixLinearDef_2 D a b) := by
  rw [matrixLinearDef_2, matrixLinearDef_2, matrix_eq_lem_1720, inj_eq_lem_20]; exact ((algebraMap ℚ MatrixLinearNs2008).map_dotProduct _ _).symm
theorem matrix_exists_lem_228 (D : PolynomialRingsNs280) (φ : MatrixLinearNs2008 →ₗ[ℚ] ℚ) (y : IsPolynomialRingsEqPred490 D.n MatrixLinearNs2008) : ad D.L ℚ (φ ∘ y) = (ad D.L MatrixLinearNs2008 y).map φ := by
  ext i j
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, map_sum, smul_eq_mul, mul_comm _ (Int.cast _), ← zsmul_eq_mul,
    map_zsmul, Function.comp]
theorem matrix_exists_lem_112 {m n : ℕ} {g : CombinatoricsGraphNs978 m n MatrixLinearNs2008} (h : ∀ x, ∃ b, g *ᵥ matrix_linear_prop_lem_860 x = matrix_linear_prop_lem_860 b) : ∃ β, g = injDef_100 β := by
  choose b e using fun j => h (submoduleDef_248 (Pi.single j 1))
  simp only [core_arithmetic_exists_lem_698, mulVec_single_one] at e
  exact ⟨of fun i j => b j i, Matrix.ext fun i j => congrFun (e j) i⟩

theorem abs_exists_lem_148 : PolynomialRingsNs1684 := fun D u u' w => by
  simp only [matrix_linear_iff_lem_1148 w.c, matrix_linear_iff_lem_1148 w.symm.c, matrix_iff_lem_62 w.c w.c]
  refine ⟨fun a a' h => ⟨by rw [← h, w.symm.core_arithmetic_iff_lem_206], fun c => by rw [map_smul, map_smul, mulVec_smul, h], fun b b' h' =>
    ⟨by rw [map_add, map_add, mulVec_add, h, h'], by rw [← inj_eq_lem_20, ← inj_eq_lem_20, ← matrix_linear_eq_lem_6104, ← matrix_linear_eq_lem_6104, w.h.matrix_linear_le_of_matrix_lem_2, h, h'],
      (algebraMap ℚ MatrixLinearNs2008).injective (by rw [← matrix_linear_eq_lem_4726, ← matrix_linear_eq_lem_4726, ← h, ← h', w.k]), fun e => core_arithmetic_eq_lem_23236 (by rw [← h, ← h', e])⟩,
    fun U U' c p => matrix_linear_iff_lem_934.1 (h ▸ (matrix_linear_iff_lem_410 w.c).1 c _ (matrix_linear_iff_lem_934.2 p)), by rw [← matrix_linear_eq_lem_6104, ← matrix_linear_eq_lem_6104, w.h, h], fun A e => ?_⟩,
    fun U U' h => matrix_linear_prop_lem_396 w.c fun x p => ?_, fun a B h => ?_, fun α β Q h => ?_⟩
  · subst e
    obtain ⟨B, rfl⟩ := core_arithmetic_exists_lem_38 w.c h
    exact ⟨B, rfl, (core_arithmetic_iff_lem_640 w.c).2 h⟩
  · obtain ⟨b, q, e⟩ := h x p
    exact e ▸ matrix_linear_iff_lem_934.2 q
  · obtain ⟨φ, p⟩ := tot_deg_le_lem_164
    have e : ad D.L MatrixLinearNs2008 (artinGaloisDef_8 u *ᵥ matrix_linear_prop_lem_860 a) = injDef_100 B := by rw [w.h.matrix_linear_eq_lem_11628 w.i, matrix_linear_eq_lem_6104, h, mul_assoc, w.i, mul_one]
    have e' : B = ad D.L ℚ (φ ∘ (artinGaloisDef_8 u *ᵥ matrix_linear_prop_lem_860 a)) := by rw [matrix_exists_lem_228, e]; exact Matrix.ext fun i j => (p _).symm
    exact ⟨_, sum_exists_lem_6 fun ψ => matrix_inj_exists_lem D.mem (by rw [matrix_exists_lem_228, matrix_exists_lem_228 D ψ, matrix_linear_eq_lem_6104, ← e', e]), e'⟩
  · induction Q using Polynomial.induction_on with
    | C c => simp only [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, map_smul, matrix_eq_lem_186, mul_smul_comm, smul_mul_assoc,
        mul_one, one_mul]
    | add p q a b => simp only [map_add, mul_add, add_mul, a, b]
    | monomial j c a =>
      rw [pow_succ, ← mul_assoc, map_mul, map_mul (Polynomial.aeval β), Polynomial.aeval_X, Polynomial.aeval_X, matrix_linear_eq_of_matrix_lem_1010, matrix_linear_eq_of_matrix_lem_1010,
        ← mul_assoc, a, mul_assoc, h, mul_assoc]

theorem matrix_linear_mem_lem_300 : IsMatrixLinearExistsPred630 := fun D D' u u' v v' α w w' => by
  simp only [matrix_linear_iff_lem_1148 w.c, matrix_linear_iff_lem_1148 w'.c, matrix_iff_lem_62 w.c w'.c, matrix_linear_iff_lem_916 w.c w'.c, matrix_linear_iff_lem_410 w.c, matrix_linear_iff_lem_410 w.symm.c]
  have t : ∀ U U' (β : CombinatoricsGraphNs978 D'.n D.n ℚ), (∀ y ∈ matrixLinearDef_1608 U, artinGaloisDef_8 v *ᵥ injDef_100 α *ᵥ y = injDef_100 β *ᵥ artinGaloisDef_8 u *ᵥ y) → (∀ y ∈ matrixLinearDef_1608 U, artinGaloisDef_8 u *ᵥ y ∈ matrixLinearDef_1608 U') →
      (∀ y ∈ matrixLinearDef_1608 U', artinGaloisDef_8 u' *ᵥ y ∈ matrixLinearDef_1608 U) → CombinatoricsGraphNs26 v (U.map α.mulVecLin) (U'.map β.mulVecLin) ∧
        CombinatoricsGraphNs26 v' (U'.map β.mulVecLin) (U.map α.mulVecLin) := fun U U' β h c c' => by
    refine ⟨matrix_linear_prop_lem_396 w'.c ?_, matrix_linear_prop_lem_396 w'.symm.c ?_⟩ <;> rintro _ ⟨x, p, rfl⟩ <;> rw [mulVecLin_apply, ← inj_eq_lem_20]
    · rw [h _ (matrix_linear_iff_lem_934.2 p)]; exact matrix_linear_eq_zero_lem_158 (fun z q => Submodule.mem_map_of_mem (f := β.mulVecLin) q) (c _ (matrix_linear_iff_lem_934.2 p))
    · rw [← w.core_arithmetic_iff_lem_206 (matrix_linear_prop_lem_860 x), ← h _ (c' _ (matrix_linear_iff_lem_934.2 p)), w'.symm.core_arithmetic_iff_lem_206]
      exact matrix_linear_eq_zero_lem_158 (fun z q => Submodule.mem_map_of_mem (f := α.mulVecLin) q) (c' _ (matrix_linear_iff_lem_934.2 p))
  refine ⟨fun β h => ⟨?_, fun l x => inj_tot_deg_eq_lem ?_⟩, fun U U' β h c => ⟨t U U' β h c, fun V i i' s => ?_⟩⟩
  · obtain ⟨a, b⟩ := t ⊤ ⊤ β (fun y _ => by rw [mulVec_mulVec, h, mulVec_mulVec]) (fun _ _ => matrix_linear_eq_zero_lem_730 _) fun _ _ => matrix_linear_eq_zero_lem_730 _
    rw [Submodule.map_top, Submodule.map_top] at a b
    exact le_antisymm (k D' v' v w'.symm _ _ b).1 (k D' v v' w' _ _ a).1
  · have e : injDef_100 β = artinGaloisDef_8 v * (injDef_100 α * artinGaloisDef_8 u') := by rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, w.i, Matrix.mul_one]
    have l' := polynomial_rings_prop_lem_102 (L := D.L) (L' := D'.L) (g :=                 injDef_100 α) fun a => by rw [inj_eq_lem_20, matrix_linear_eq_lem_6104, matrix_linear_eq_lem_6104, ← matrix_linear_eq_of_matrix_lem_1010, ← matrix_linear_eq_of_matrix_lem_1010, l]
    rw [matrix_linear_eq_of_matrix_lem_1010, matrix_linear_eq_of_matrix_lem_1010, ← matrix_linear_eq_lem_6104, ← matrix_linear_eq_lem_6104, ← inj_eq_lem_20,           e, ← mulVec_mulVec, ← mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      w.symm.h, ← Matrix.mul_assoc (injDef_100 α), l', Matrix.mul_assoc, ← Matrix.mul_assoc (artinGaloisDef_8 v), w'.h, Matrix.mul_assoc]
  · have c' := (abs_le_of_sum_lem w.i c (Nat.add_right_cancel ((Submodule.finrank_add_eq_of_isCompl i').trans
      (Submodule.finrank_add_eq_of_isCompl i).symm)).le).1
    have e : ∀ a ∈ U', (artinGaloisDef_8 v * injDef_100 α * artinGaloisDef_8 u') *ᵥ matrix_linear_prop_lem_860 a = matrix_linear_prop_lem_860 (β *ᵥ a) := fun a p => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, h _ (c' _ (matrix_linear_iff_lem_934.2 p)), w.core_arithmetic_iff_lem_206, inj_eq_lem_20]
    obtain ⟨β₁, f⟩ := matrix_exists_lem_112 (g := artinGaloisDef_8 v * injDef_100 α * artinGaloisDef_8 u') fun x => by
      obtain ⟨a, p, b, q, rfl⟩ := Submodule.mem_sup.1 (i'.sup_eq_top.ge (Submodule.mem_top (x := x)))
      obtain ⟨r, z, r'⟩ := s b q
      refine ⟨β *ᵥ a + z, ?_⟩
      rw [map_add, map_add, mulVec_add, e a p, ← r, ← mulVec_mulVec, w.symm.core_arithmetic_iff_lem_206, ← mulVec_mulVec, inj_eq_lem_20, r']
    exact ⟨β₁, by rw [← f, Matrix.mul_assoc, w.symm.i, Matrix.mul_one], fun a p => core_arithmetic_eq_lem_23236 (by rw [← inj_eq_lem_20, ← f, e a p])⟩

end PureShimura.MatrixLinearNs806
