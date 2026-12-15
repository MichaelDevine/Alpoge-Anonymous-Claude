import Proofs.MatrixLinear.CoreArithmeticNs2522CardEq178
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs334MonoPart2

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix

open CombinatoricsGraphNs334

variable {g N M : ℕ} {a : V (Fin g)} {χ : MatrixLinearNs1568 (Fin g) 2 → MatrixLinearNs1568 (Fin g) M} {γ : CombinatoricsGraphNs704 (Fin g)}

private theorem abs_eq_lem_360 (hP : IsMatrixEqPred60) (hE : IsAbsEqPred42) (hM : M ≠ 0) (h₂ : Even M)
    (ha : CoreArithmeticNs22 M a 0) (j : Option (Fin g)) : CombinatoricsGraphNs868 {ξ | MatrixLinearNs1282 (matrixSumDef M ξ)} (2 * g + 2)
      fun ξ => j.elim 1 (fun _ => (M : ℂ)) * γ.absProdMatrixDef (matrixSumDef M ξ) a j := by
  obtain ⟨b, η, h₁, h₃⟩ := γ.matrix_linear_exists_lem_158 hP hM h₂ ha
  refine ((hE g M b j).combinatorics_graph_eq_lem_8 (isOfFinOrder_iff_pow_eq_one.2 ⟨4 * M, by omega, h₁⟩)).congr fun ξ hξ => ?_
  rw [h₃ _ hξ, mul_left_comm]

private theorem combinatorics_graph_prop_lem_1286 (hM : M ≠ 0) {a' : V (Fin g)} (ha : CoreArithmeticNs22 M a 0) (ha' : CoreArithmeticNs22 M a' 0) :
    IsOfFinOrder (ex (sym a' a)) := by
  obtain ⟨l, rfl⟩ := core_arithmetic_iff_lem_168.1 ha
  obtain ⟨l', rfl⟩ := core_arithmetic_iff_lem_168.1 ha'
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨2 * M ^ 2, by positivity, ?_⟩
  rw [ex, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  refine ⟨l'.1 ⬝ᵥ l.2 - l'.2 ⬝ᵥ l.1, ?_⟩
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  simp only [sym, core_arithmetic_eq_lem_118, polynomial_rings_ne_zero_of_matrix_abs_lem, dotProduct, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
    mul_mul_mul_comm _ _ (M : ℝ)⁻¹, ← Finset.mul_sum]
  push_cast
  field_simp

theorem abs_eq_lem_1094 (hP : IsMatrixEqPred60) (hE : IsAbsEqPred42) (hM : M ≠ 0) (h₂ : Even M) (hN : N ∣ M)
    (ha : CoreArithmeticNs22 M a 0) (i : MatrixStruct38 g N M) : CombinatoricsGraphNs868 {ξ | MatrixLinearNs1282 (matrixSumDef M ξ)} (coreArithmeticDef_2902 g)
      fun ξ => mvpolyPolyAbsDef N M a χ (γ.absProdMatrixDef (matrixSumDef M ξ)) i := by
  have hn : Fintype.card (Sym2 (Fin g)) ≤ (g + 1) ^ 2 := by
    rw [Sym2.card, Fintype.card_fin]
    exact Nat.choose_le_pow _ _
  have hp : ∀ {n} (b : MatrixLinearNs1568 (Fin g) n), n ∣ M → CoreArithmeticNs22 M (IsConvexMeasureExistsPred2 b) 0 := fun b hn => by
    simpa using (core_arithmetic_iff_lem_706 0 b).polynomial_rings_eq_lem_88 hM hn
  have h₀ : ∀ b : MatrixLinearNs1568 (Fin g) M, CombinatoricsGraphNs868 {ξ | MatrixLinearNs1282 (matrixSumDef M ξ)} (2 * g + 2) fun ξ => γ.absProdMatrixDef (matrixSumDef M ξ) (IsConvexMeasureExistsPred2 b) none :=
    fun b => by simpa using abs_eq_lem_360 hP hE hM h₂ (hp b dvd_rfl) none
  obtain ⟨e, he⟩ : ∃ e, e = (g + 2) ^ 3 := ⟨_, rfl⟩
  obtain ⟨n, hn'⟩ : ∃ n, n = Fintype.card (Sym2 (Fin g)) := ⟨_, rfl⟩
  have e₁ : (g + 1) * (2 * g + 2 + n) ≤ e := by
    rw [he, hn']
    nlinarith [Nat.mul_le_mul_left (g + 1) hn, Nat.zero_le (g ^ 2)]
  have e₂ : 2 * g + 2 + n ≤ e := le_trans (Nat.le_mul_of_pos_left _ g.succ_pos) e₁
  have e₃ : 1 ≤ 4 ^ g := Nat.one_le_pow _ _ (by norm_num)
  rcases i with b | b | ⟨I, b⟩
  · refine ((h₀ b).pow _).mono (Nat.mul_le_mul_left _ ?_)
    omega
  · refine (((CombinatoricsGraphNs868.sum_prod_mem_of_mvpoly_poly_lem fun c _ => h₀ (χ c)).pow 4).mul ((h₀ b).pow _)).mono ?_
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow, ← hn',
      coreArithmeticDef_2902, coreArithmeticDef_1726, coreArithmeticDef_640, ← he, Nat.reduceMul]
    generalize 4 ^ g = k at e₃
    nlinarith [Nat.mul_le_mul_left k e₂, Nat.mul_le_mul_left (g * k) e₂, Nat.zero_le (g * k * e), Nat.zero_le (k * e),
      Nat.zero_le (((g + 3) * (4 * k) + 1) * (g + 1).factorial)]
  · have hd := CombinatoricsGraphNs868.det (F := fun ξ => of fun i j => ex (sym (IsConvexMeasureExistsPred2 (I i)) a) *
      (j.elim 1 (fun _ => (M : ℂ)) * γ.absProdMatrixDef (matrixSumDef M ξ) (a + IsConvexMeasureExistsPred2 (I i)) j)) fun i j =>
        (abs_eq_lem_360 hP hE hM h₂ (((core_arithmetic_iff_lem_706 a (I i)).polynomial_rings_eq_lem_88 hM hN).trans ha) j).combinatorics_graph_eq_lem_8
          (combinatorics_graph_prop_lem_1286 hM ha (hp _ hN))
    refine (((hd.pow (coreArithmeticDef_640 g)).mul (h₀ b)).congr fun ξ _ => ?_).mono ?_
    · simp only [mvpolyPolyAbsDef, mul_left_comm (ex _)]
      congr 2
      refine (det_mul_row (fun j : Option (Fin g) => j.elim 1 fun _ => (M : ℂ))
        (of fun i j => ex (sym (IsConvexMeasureExistsPred2 (I i)) a) * γ.absProdMatrixDef (matrixSumDef M ξ) (a + IsConvexMeasureExistsPred2 (I i)) j)).trans ?_
      simp [Fintype.prod_option]
    · simp only [Fintype.card_option, Fintype.card_fin, ← hn', coreArithmeticDef_2902, coreArithmeticDef_1726, ← he]
      generalize coreArithmeticDef_640 g = k
      generalize (g + 1).factorial = q
      nlinarith [Nat.mul_le_mul_left k e₁, Nat.mul_le_mul_left k e₂, Nat.zero_le (g * k * e), Nat.zero_le (k * e),
        Nat.zero_le (g * k * q), Nat.zero_le (k * q), Nat.zero_le (k * g)]

end CoreArithmeticNs2522
