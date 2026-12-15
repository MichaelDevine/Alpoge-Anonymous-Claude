module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleRingConvexMeasure370Part2
import Proofs.MatrixLinear.MatrixLinearOneNsOneSurjMatrixCardPart2
import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart6

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

section Ring
variable {A : Type} [CommRing A] {B : Type} [CommRing B]
theorem polynomial_rings_eq_of_matrix_lem_174 (φ : A →+* B) (g : Matrix (Fin 2) (Fin 2) A) (e : ℕ) :
    (matrixDef_736 g e).map φ = matrixDef_736 (g.map φ) e := MatrixLinearOneNs.polynomial_rings_eq_of_matrix_lem_174 φ g e
theorem matrix_linear_eq_lem_11462 (φ : A →+* B) (p : A × A) (e : ℕ) : (matrixDef_770 p e).map φ = matrixDef_770 (φ p.1, φ p.2) e := by
  ext; simp [matrixDef_770]
theorem poly_matrix_coeff_eq_lem (φ : A →+* B) (q : A[X]) (e e' : ℕ) : (matrixCoeffDef_6 q e e').map φ = matrixCoeffDef_6 (q.map φ) e e' := by
  ext; simp only [Matrix.map_apply, matrixCoeffDef_6, coeff_mul_X_pow', coeff_map]; split_ifs <;> simp
theorem matrix_linear_eq_lem_4606 (φ : A →+* B) (α β : A) (e : ℕ) : (matrixDef_328 α β e).map φ = matrixDef_328 (φ α) (φ β) e := by
  ext; simp only [Matrix.map_apply, matrixDef_328]; split_ifs <;> simp
theorem matrix_coeff_eq_lem_4 (α β : A) (e : ℕ) : matrixDef_328 α β e = matrixCoeffDef_6 (C α * X + C β) e (e + 1) := by
  ext i j; simp [matrixDef_328, matrixCoeffDef_6, add_mul, mul_assoc, ← pow_succ', coeff_C_mul, coeff_X_pow]
theorem matrix_det_coeff_ne_zero_lem (e : ℕ) : matrixDef_736 (1 : Matrix (Fin 2) (Fin 2) A) e = 1 := MatrixLinearOneNs.matrix_det_coeff_ne_zero_lem e
theorem polynomial_rings_eq_of_matrix_lem_104 (g γ : Matrix (Fin 2) (Fin 2) A) (e : ℕ) :
    matrixDef_736 (g * γ) e = matrixDef_736 γ e * matrixDef_736 g e := MatrixLinearOneNs.polynomial_rings_eq_of_matrix_lem_104 g γ e
theorem polynomial_rings_eq_of_matrix_lem_176 (γ : Matrix (Fin 2) (Fin 2) A) (p : A × A) (e : ℕ) : matrixDef_770 p e * matrixDef_736 γ e =
    matrixDef_770 (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) e := MatrixLinearOneNs.polynomial_rings_eq_of_matrix_lem_176 γ p e
end Ring
theorem det_ne_zero_of_matrix_lem_50 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (e : ℕ) : (matrixDef_736 g e).det ≠ 0 :=
  MatrixLinearOneNs.det_ne_zero_of_matrix_lem_50 hg e
theorem det_ne_zero_lem_108 (s : OnePoint K) : (matrixDef_26 s).det = 1 := by
  cases s <;> simp [matrixDef_26, Matrix.det_fin_two]
theorem convex_measure_ne_zero_lem_80 (s : OnePoint K) : IsConvexMeasureExistsPred2 s ≠ 0 := by
  cases s <;> simp [IsConvexMeasureExistsPred2, Prod.ext_iff]
theorem matrix_linear_iff_lem_802 (s : OnePoint K) : matrixMatrixDef_62 (matrixDef_26 s) = IsConvexMeasureExistsPred2 s ∨ matrixMatrixDef_62 (matrixDef_26 s) = -IsConvexMeasureExistsPred2 s := by
  cases s <;> simp [matrixMatrixDef_62, matrixDef_26, IsConvexMeasureExistsPred2]
theorem matrix_linear_iff_lem_114 (v s : OnePoint K) :
    matrixDef_26 v 0 0 * (IsConvexMeasureExistsPred2 s).1 + matrixDef_26 v 0 1 * (IsConvexMeasureExistsPred2 s).2 = 0 ↔ v = s := by
  cases v <;> cases s <;> simp [matrixDef_26, IsConvexMeasureExistsPred2, add_neg_eq_zero, eq_comm]
theorem convex_measure_eq_zero_lem_962 {p : K × K} (hp : p ≠ 0) : ∃ (s : OnePoint K) (c : K), c ≠ 0 ∧ p = c • IsConvexMeasureExistsPred2 s := by
  by_cases h : p.2 = 0
  · refine ⟨OnePoint.infty, p.1, fun h1 => hp (Prod.ext h1 h),
      Prod.ext (by simp [IsConvexMeasureExistsPred2]) (by simp [IsConvexMeasureExistsPred2, h])⟩
  · exact ⟨(p.1 / p.2 : K), p.2, h, Prod.ext (by simp [IsConvexMeasureExistsPred2, mul_div_cancel₀ _ h]) (by simp [IsConvexMeasureExistsPred2])⟩
theorem convex_measure_eq_lem_1706 [DecidableEq K] (γ : GL (Fin 2) K) (s : OnePoint K) : ∃ c : K, c ≠ 0 ∧
    (γ 0 0 * (IsConvexMeasureExistsPred2 s).1 + γ 0 1 * (IsConvexMeasureExistsPred2 s).2, γ 1 0 * (IsConvexMeasureExistsPred2 s).1 + γ 1 1 * (IsConvexMeasureExistsPred2 s).2) = c • IsConvexMeasureExistsPred2 (γ • s) := by
  have hd := γ.det_ne_zero
  rw [Matrix.det_fin_two] at hd
  cases s with
  | infty =>
    rw [OnePoint.smul_infty_eq_ite]
    by_cases h : γ 1 0 = 0
    · exact ⟨γ 0 0, fun h0 => hd (by simp [h, h0]), by simp [h, IsConvexMeasureExistsPred2]⟩
    · exact ⟨γ 1 0, h, by simp [h, IsConvexMeasureExistsPred2, mul_div_cancel₀ _ h]⟩
  | coe a =>
    rw [OnePoint.smul_some_eq_ite]
    by_cases h : γ 1 0 * a + γ 1 1 = 0
    · refine ⟨γ 0 0 * a + γ 0 1, fun h0 => hd ?_, by simp [h, IsConvexMeasureExistsPred2]⟩
      linear_combination γ 0 0 * h - γ 1 0 * h0
    · exact ⟨γ 1 0 * a + γ 1 1, h, by simp [h, IsConvexMeasureExistsPred2, mul_div_cancel₀ _ h]⟩
private theorem matrix_linear_eq_zero_of_nat_deg_lem {q : K[X]} (hq : q ≠ 0) {e m : ℕ} (hm : q.natDegree ≤ m) (x : Fin e → K)
    (hx : (matrixCoeffDef_6 q e (e + m)).mulVec x = 0) : x = 0 := by
  obtain ⟨f, hf, rfl⟩ := MatrixLinearOneNs.deg_sum_lt_lem_4 x
  rw [MatrixLinearOneNs.polynomial_rings_eq_of_deg_lem_8 q hf] at hx
  have h0 : q * f = 0 := MatrixLinearOneNs.polynomial_rings_eq_of_deg_lem_2 (MatrixLinearOneNs.deg_lt_of_nat_deg_lem_4 hm hf)
    (by simp) (hx.trans (funext fun _ => by simp [MatrixLinearOneNs.coeff_eq_lem_6]))
  rw [(mul_eq_zero.1 h0).resolve_left hq]; funext; simp [MatrixLinearOneNs.coeff_eq_lem_6]
theorem matrix_linear_prop_of_nat_deg_lem_2 {q : K[X]} (hq : q ≠ 0) (e m : ℕ) (hm : q.natDegree ≤ m) :
    CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (M := M.toCoreArithmeticNs170) (matrixCoeffDef_6 q e (e + m)) ⊥ = ⊥ :=
  CoreArithmeticNs170.Sub.core_arithmetic_eq_of_matrix_lem_2 (matrix_linear_eq_zero_of_nat_deg_lem hq hm)
theorem matrix_linear_prop_lem_1500 {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (M := M.toCoreArithmeticNs170) (matrixDef_770 p (e + 1)) ⊥ = CoreArithmeticNs170.Sub.map (matrixDef_328 p.2 (-p.1) e) ⊤ := by
  have hl : C p.2 * X + C (-p.1) ≠ 0 := fun h => hp (Prod.ext (by simpa using congrArg (coeff · 0) h)
    (by simpa using congrArg (coeff · 1) h))
  have h0 : matrixDef_770 p (e + 1) * matrixDef_328 p.2 (-p.1) e = 0 := by
    ext u j
    have e1 : ∀ i : Fin (e + 1), ((i : ℕ) = j + 1 ↔ i = j.succ) := fun i => by simp [Fin.ext_iff]
    have e2 : ∀ i : Fin (e + 1), ((i : ℕ) = j ↔ i = j.castSucc) := fun i => by simp [Fin.ext_iff]
    simp only [Matrix.mul_apply, matrixDef_770, matrixDef_328, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, e1, e2,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fin.val_succ, Fin.val_castSucc, Matrix.zero_apply]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt j.2
    have a1 : e + 1 - 1 - (j + 1) = k := by omega
    have a2 : e + 1 - 1 - j = k + 1 := by omega
    rw [a1, a2]; ring
  have ht : Function.Surjective (matrixDef_770 p (e + 1)).mulVec := by
    intro c
    by_cases h2 : p.2 = 0
    · have h1 : p.1 ≠ 0 := fun h1 => hp (Prod.ext h1 h2)
      exact ⟨Pi.single (Fin.last e) (c () / p.1 ^ e), funext fun ⟨⟩ => by simp [matrixDef_770]; field_simp⟩
    · exact ⟨Pi.single 0 (c () / p.2 ^ e), funext fun ⟨⟩ => by simp [matrixDef_770]; field_simp⟩
  have hs : ∀ y, (matrixDef_328 p.2 (-p.1) e).mulVec y = 0 → y = 0 := fun y hy =>
    matrix_linear_eq_zero_of_nat_deg_lem hl natDegree_linear_le y (by rwa [matrix_coeff_eq_lem_4] at hy)
  exact CoreArithmeticNs170.Sub.core_arithmetic_eq_of_matrix_lem_742 h0 (MatrixLinearOneNs.matrix_linear_exists_of_matrix_surj_lem h0 hs ht (by simp))
theorem matrix_sum_prop_of_det_lem {k : ℕ} (g : Fin k → Matrix (Fin 2) (Fin 2) K) (hg : ∀ v, (g v).det ≠ 0)
    (IsMatrixLePred24 : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0) (q : Fin k → ℕ) (e : ℕ) :
    let J : Matrix (Σ v, Fin (q v)) (Fin (e + ∑ v, q v)) K := fun i j => matrixMatrixDef_86 (g i.1) (q i.1) _ i.2 j
    CoreArithmeticNs170.Sub.map (M := M.toCoreArithmeticNs170) J ⊤ = ⊤ ∧
      CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (M := M.toCoreArithmeticNs170) J ⊥ = CoreArithmeticNs170.Sub.map (matrixCoeffDef_6 (∏ v, matrixMatrixDef_274 (g v) 0 ^ q v) e _) ⊤ := by
  intro J
  have matrix_eq_zero_lem_168 : ∀ x, J.mulVec x = 0 ↔ ∀ v, (matrixMatrixDef_86 (g v) (q v) (e + ∑ w, q w)).mulVec x = 0 := fun x =>
    ⟨fun h v => funext fun i => congrFun h ⟨v, i⟩, fun h => funext fun ⟨v, i⟩ => congrFun (h v) i⟩
  have hex : ∀ x, J.mulVec x = 0 → ∃ y, (matrixCoeffDef_6 (∏ v, matrixMatrixDef_274 (g v) 0 ^ q v) e (e + ∑ w, q w)).mulVec y = x := by
    intro x hx
    obtain ⟨f, hf, rfl⟩ := MatrixLinearOneNs.deg_sum_lt_lem_4 x
    obtain ⟨u, hu, rfl⟩ := MatrixLinearOneNs.diff_on_diff_prod_mem_lem_8 hg q IsMatrixLePred24 hf ((matrix_eq_zero_lem_168 _).1 hx)
    exact ⟨_, MatrixLinearOneNs.polynomial_rings_eq_of_deg_lem_8 _ hu _⟩
  have h0 : J * matrixCoeffDef_6 (∏ v, matrixMatrixDef_274 (g v) 0 ^ q v) e (e + ∑ w, q w) = 0 := by
    ext r c
    obtain ⟨u, hu, hc⟩ := MatrixLinearOneNs.deg_sum_lt_lem_4 (Pi.single c (1 : K))
    have := congrFun ((matrix_eq_zero_lem_168 ((matrixCoeffDef_6 (∏ v, matrixMatrixDef_274 (g v) 0 ^ q v) e _).mulVec (Pi.single c 1))).2 fun v => by
      rw [hc, MatrixLinearOneNs.polynomial_rings_eq_of_deg_lem_8 _ hu]; exact MatrixLinearOneNs.sum_prod_eq_zero_of_deg_lem hg q hu v) r
    rw [Matrix.mulVec_mulVec] at this
    simpa [Matrix.mulVec_single] using this
  exact ⟨CoreArithmeticNs170.Sub.core_arithmetic_eq_of_matrix_surj_lem (MatrixLinearOneNs.surj_prop_of_matrix_card_lem hex (by simp)),
    CoreArithmeticNs170.Sub.core_arithmetic_eq_of_matrix_lem_742 h0 hex⟩

namespace ConvexMeasureNs412
variable (Λ : ConvexMeasureNs412 K)
theorem abs_eq_lem_736 (f : ℕ) (s : OnePoint K) : Λ.up f (Λ.matrix_linear_exists_of_poly_lem f s) = s := by
  cases s <;> simp [up, matrix_linear_exists_of_poly_lem, (Function.LeftInverse.iterate Λ.φ.apply_symm_apply f) _]
theorem abs_eq_lem_716 (f : ℕ) (s : OnePoint K) : Λ.matrix_linear_exists_of_poly_lem f (Λ.up f s) = s := by
  cases s <;> simp [up, matrix_linear_exists_of_poly_lem, (Function.LeftInverse.iterate Λ.φ.symm_apply_apply f) _]
@[simp] theorem matrix_linear_lt_lem_8 (s : OnePoint K) : Λ.matrix_linear_exists_of_poly_lem 0 s = s := by
  cases s <;> simp [matrix_linear_exists_of_poly_lem]
@[simp] theorem abs_eq_lem_814 (f : ℕ) (s : OnePoint K) : (mvpoly_poly_eq_lem K).matrix_linear_exists_of_poly_lem f s = s := by
  cases s <;> simp [matrix_linear_exists_of_poly_lem, mvpoly_poly_eq_lem]
theorem abs_eq_lem_1388 (f : ℕ) (s : OnePoint K) : Λ.up 1 (Λ.matrix_linear_exists_of_poly_lem (f + 1) s) = Λ.matrix_linear_exists_of_poly_lem f s := by
  have h : ∀ x, Λ.φ (Λ.φ.symm^[f] (Λ.φ.symm x)) = Λ.φ.symm^[f] x := fun x => by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', RingEquiv.apply_symm_apply]
  cases s <;> simp [up, matrix_linear_exists_of_poly_lem, h]
theorem abs_eq_lem_1236 (f e : ℕ) (s : OnePoint K) : Λ.matrix_linear_exists_of_poly_lem f (Λ.up e s) = Λ.up e (Λ.matrix_linear_exists_of_poly_lem f s) := by
  have hc : Function.Commute Λ.φ.symm Λ.φ := fun x => by simp
  cases s <;> simp [up, matrix_linear_exists_of_poly_lem, (hc.iterate_iterate f e).eq]
theorem matrix_linear_lt_lem_428 (s : OnePoint K) : IsConvexMeasureExistsPred2 (Λ.up 1 s) = (Λ.φ (IsConvexMeasureExistsPred2 s).1, Λ.φ (IsConvexMeasureExistsPred2 s).2) := by
  cases s <;> simp [up, IsConvexMeasureExistsPred2]
end ConvexMeasureNs412
end ConvexMeasureNs2026
end PlacedTensorLiouville
