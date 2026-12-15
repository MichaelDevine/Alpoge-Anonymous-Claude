import Proofs.MatrixLinear.CoreArithmeticNs2522ExpNormLe

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Complex Arithmetic2.AbelianHeights

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : MatrixStruct36 g}

theorem CoreArithmeticNs3920.mvpoly_poly_eq_lem : CoreArithmeticNs3920 1 (1 : Matrix (PolynomialRingsStruct196 g) (PolynomialRingsStruct196 g) ℂ) := by
  exact ⟨0, 1, 0, 1, by rw [fromBlocks_one, fromBlocks_one], by simp, by simp⟩

theorem CoreArithmeticNs3920.mul {c d : ℂ} {A B : Matrix (PolynomialRingsStruct196 g) (PolynomialRingsStruct196 g) ℂ} (hA : CoreArithmeticNs3920 c A)
    (hB : CoreArithmeticNs3920 d B) : CoreArithmeticNs3920 (c * d) (A * B) := by
  obtain ⟨X, A, Y, Z, rfl, hA, IsConvexMeasureExistsPred82⟩ := hA
  obtain ⟨X', A', Y', Z', rfl, hA', hZ'⟩ := hB
  refine ⟨X' + X * A', A * A', fromBlocks 1 X 0 A * Y' + Y * Z', Z * Z', ?_, ?_, ?_⟩
  · rw [fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul]
    rfl
  · rw [det_mul, mul_pow, mul_pow, hA, hA']
  · rw [det_mul, mul_pow, mul_pow, IsConvexMeasureExistsPred82, hZ']

private theorem sum_eq_of_matrix_lem_50 (h : MatrixLinearNs1282 Ω) (e : Bool) (z : Fin g → ℂ) (b : V (Fin g))
    (B : Matrix (PolynomialRingsStruct196 g) (PolynomialRingsStruct196 g) ℂ) (t : PolynomialRingsStruct196 g) : (matrixDef_430 e Ω z b ᵥ* B) t =
      ∑' l, (matrixAbsDef_4 e (IsIdealCardAbsExistsPred b l) ᵥ* B) t * (ex (2 * (IsIdealCardAbsExistsPred b l ⬝ᵥ z)) * term Ω b l) := by
  rw [vecMul, dotProduct]
  simp only [matrixDef_430, ← tsum_mul_right]
  rw [← Summable.tsum_finsetSum fun s _ => (norm_eq_lem_302 h.2 e z b s).of_norm.mul_right _]
  refine tsum_congr fun l => ?_
  change _ = (∑ s, matrixAbsDef_4 e (IsIdealCardAbsExistsPred b l) s * B s t) * _
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => mul_right_comm _ _ _

theorem matrix_exists_lem_140 (h : MatrixLinearNs1282 Ω) (z : Fin g → ℂ) (a : V (Fin g)) : ∃ (d : ℂ) (B : Matrix _ _ ℂ), d ≠ 0 ∧
    CoreArithmeticNs3920 1 B ∧ ∀ b, matrixDef_430 false Ω 0 b = matrixDef_430 false Ω 0 b ᵥ* B ∧
      matrixDef_430 true Ω (z + convex_measure_exists_lem_240 Ω a) b = (d * ex (sym b a)) • matrixDef_430 true Ω z (a + b) ᵥ* B := by
  let α := artinGaloisDef_132 a.1
  let B : Matrix (PolynomialRingsStruct196 g) (PolynomialRingsStruct196 g) ℂ := fromBlocks
    (fromBlocks 1 (of fun e j => if e then -α j else 0) 0 1)
    (of fun r p => r.elim (fun e => if e then α p.1.1 * α p.1.2 else 0) fun j =>
      -(if j = p.1.1 then α p.1.2 else 0) - if j = p.1.2 then α p.1.1 else 0) 0 1
  have h₁ : ∀ x, matrixAbsDef_4 false x ᵥ* B = matrixAbsDef_4 false x := fun x => by
    funext t
    rcases t with (_ | _) | j | p <;> simp [B, vecMul, dotProduct, matrixAbsDef_4, one_apply]
  have h₂ : ∀ x, matrixAbsDef_4 true (α + x) ᵥ* B = matrixAbsDef_4 true x := fun x => by
    funext t
    rcases t with (e | j) | p
    · cases e <;> simp [B, vecMul, dotProduct, matrixAbsDef_4]
    · simp [B, vecMul, dotProduct, matrixAbsDef_4, one_apply]
    · simp [B, vecMul, dotProduct, matrixAbsDef_4, one_apply, mul_sub]
      ring
  refine ⟨ex (-(α ⬝ᵥ convex_measure_exists_lem_240 Ω a) - 2 * (α ⬝ᵥ z)), B, matrix_linear_ne_zero_lem_362 _, ⟨_, _, _, _, rfl, by simp, by simp⟩,
    fun b => ⟨funext fun t => ?_, funext fun t => ?_⟩⟩
  · simp only [sum_eq_of_matrix_lem_50 h, h₁, matrixDef_430]
  · rw [Pi.smul_apply, sum_eq_of_matrix_lem_50 h, smul_eq_mul, ← tsum_mul_left]
    refine tsum_congr fun l => ?_
    have e₁ : IsIdealCardAbsExistsPred (a + b) l = α + IsIdealCardAbsExistsPred b l := funext fun i => by simp [IsIdealCardAbsExistsPred, artinGaloisDef_132, α]; ring
    have e₂ : ex (2 * (IsIdealCardAbsExistsPred b l ⬝ᵥ (z + convex_measure_exists_lem_240 Ω a))) = ex (-(α ⬝ᵥ convex_measure_exists_lem_240 Ω a) - 2 * (α ⬝ᵥ z)) *
        ex (2 * ((α + IsIdealCardAbsExistsPred b l) ⬝ᵥ z)) * (ex (α ⬝ᵥ convex_measure_exists_lem_240 Ω a) * ex (2 * (IsIdealCardAbsExistsPred b l ⬝ᵥ convex_measure_exists_lem_240 Ω a))) := by
      simp only [← matrix_linear_eq_lem_4958, add_dotProduct, dotProduct_add]
      congr 1
      ring
    rw [e₁, h₂, e₂]
    linear_combination (-(matrixAbsDef_4 true (IsIdealCardAbsExistsPred b l) t * ex (-(α ⬝ᵥ convex_measure_exists_lem_240 Ω a) - 2 * (α ⬝ᵥ z)) *
      ex (2 * ((α + IsIdealCardAbsExistsPred b l) ⬝ᵥ z)))) * matrix_linear_eq_lem_12612 h.1 b a l

theorem CoreArithmeticNs194.MatrixLinearNs1850.core_arithmetic_exists_of_matrix_lem_10 {W : Matrix (Fin g) (Fin g) ℂ} {T : CoreArithmeticNs194 (Fin g)} {κ : ℂ}
    (h : T.MatrixLinearNs1850 Ω W κ) (h_step_hyp_61992 : MatrixLinearNs1282 Ω) (hW : MatrixLinearNs1282 W) : ∃ B, CoreArithmeticNs3920 κ B ∧ ∀ e c, matrixDef_430 e Ω 0 c =
      (κ * ex (sym (core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) (T.map c))) • matrixDef_430 e W 0 (T.map c + core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) ᵥ* B := by
  obtain ⟨A, hA, hper⟩ := h.2.1
  obtain ⟨Z, IsConvexMeasureExistsPred82, hq⟩ := combinatorics_graph_prop_of_matrix_det_lem_4 A
  choose δ hδ using h.sum_exists_lem_174 h_step_hyp_61992 hW hper
  refine ⟨_, ⟨0, A, of fun r p => r.elim (fun _ => δ p.1.1 p.1.2) fun _ => 0, Z, rfl, hA, ?_⟩,
    fun e c => funext fun t => ?_⟩
  · rw [IsConvexMeasureExistsPred82, pow_right_comm, hA, pow_mul]
  have null : ∀ {U : Matrix (Fin g) (Fin g) ℂ}, MatrixLinearNs1282 U → ∀ b, ∑' l, term U b l = CoreArithmeticNs1748 U b := fun hU b => by
    simp [← matrix_linear_eq_lem_10374 hU.1, exp_norm_sum_eq_lem]
  rw [Pi.smul_apply, smul_eq_mul]
  rcases t with (e' | j) | p
  · cases e <;> cases e' <;>
      simp [vecMul, dotProduct, matrixDef_430, matrixAbsDef_4, matrix_linear_ne_zero_lem_322, null h_step_hyp_61992, null hW, h.2.2 c, mvpoly_poly_eq_lem_4, mul_assoc]
  · cases e
    · simp [vecMul, dotProduct, matrixDef_430, matrixAbsDef_4]
    · simpa [vecMul, dotProduct, matrixDef_430, matrixAbsDef_4, matrix_linear_ne_zero_lem_322, exp_norm_sum_eq_lem] using h.sum_eq_lem_1662 h_step_hyp_61992 hW hper c j
  · have s₁ := (norm_eq_lem_406 hW.2 (T.map c + core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) []).of_norm.mul_left (δ p.1.1 p.1.2)
    have s₂ := summable_sum (s := Finset.univ) fun (q : matrixDef_580 g) _ =>
      (norm_eq_lem_406 hW.2 (T.map c + core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) [q.1.1, q.1.2]).of_norm.mul_left (Z q p)
    have e₁ := hδ p.1.1 p.1.2 c _ rfl
    rw [← null hW, mul_comm _ (δ _ _), ← tsum_mul_left, ← Summable.tsum_add (by simpa using s₁)
      (s₂.congr fun l => by
        rw [hq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun q _ => by simp only [List.map, List.prod_cons, List.prod_nil]; ring)] at e₁
    rw [sum_eq_of_matrix_lem_50 hW]
    simp only [matrixDef_430, matrixAbsDef_4, dotProduct_zero, mul_zero, matrix_linear_ne_zero_lem_322, one_mul, e₁, ← add_mul, hq]
    congr 1
    refine tsum_congr fun l => ?_
    cases e <;> simp [vecMul, dotProduct, matrixAbsDef_4]

end CoreArithmeticNs2522
