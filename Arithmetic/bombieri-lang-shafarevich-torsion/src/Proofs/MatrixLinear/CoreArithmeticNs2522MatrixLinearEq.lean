import Proofs.PolynomialRings.CombinatoricsGraphNs334MvpolyPolyEq
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs334ProdExists28Part2
import Proofs.CombinatoricsGraph.CoreArithmeticNs2522CoreArithmeticEq
import Proofs.ConvexMeasure.CoreArithmeticNs2522ConvexMeasureEq
import Proofs.CoreArithmetic.CoreArithmeticUnitPart2

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Arithmetic2.AbelianHeights MvPolynomial

open CombinatoricsGraphNs334

section
variable {ι : Type} {w : ι → ℕ × ℕ} {G : MvPolynomial ι ℂ} {j l : ℕ} (h : G.IsWeightedHomogeneous w (j, l))
include h

theorem matrix_linear_eq_lem_2512 (s t : ℂ) (x : ι → ℂ) :
    eval (fun i => s ^ (w i).1 * t ^ (w i).2 * x i) G = s ^ j * t ^ l * eval x G := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have e := h (mem_support_iff.1 hd)
  rw [Finsupp.weight_apply, Finsupp.sum, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum] at e
  simp only [mul_pow, ← pow_mul', Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [show j = _ from e.1.symm, show l = _ from e.2.symm, mul_left_comm]
  rfl

theorem matrix_linear_eq_lem_9890 (one : ∀ i, (w i).1 + (w i).2 = 1) : G.IsHomogeneous (j + l) := fun d hd => by
  have e := h hd
  rw [Finsupp.weight_apply, Finsupp.sum, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum] at e
  rw [show j = _ from e.1.symm, show l = _ from e.2.symm, ← Finset.sum_add_distrib, Finsupp.weight_apply]
  exact Finset.sum_congr rfl fun i _ => by simp [← mul_add, one]

end

theorem matrix_linear_eq_lem_4052 (g M : ℕ) : ∃ N, 2 * coreArithmeticDef_1530 g ≤ N ∧ Even N ∧ N ≠ 0 ∧
    ∃ ρ : CoreArithmeticNs3768 g M → CoreArithmeticNs3768 g N, ∀ τ z c, matrixDef_362 N τ z (ρ c) = matrixDef_362 M τ z c := by
  have pos : 0 < 2 * coreArithmeticDef_1530 g := by
    unfold coreArithmeticDef_1530
    positivity
  generalize hk : 2 * coreArithmeticDef_1530 g = k at pos
  have lt (i : Fin M) : i * k < max M 1 * k := Nat.mul_lt_mul_of_pos_right (lt_max_of_lt_left i.2) pos
  have e (i : Fin M) : ((i * k : ℕ) : ℂ) / (max M 1 * k : ℕ) = (i : ℕ) / M := by
    rw [max_eq_left i.pos, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ (Nat.cast_ne_zero.2 pos.ne')]
  exact ⟨max M 1 * k, Nat.le_mul_of_pos_left _ (by omega), (hk ▸ even_two_mul _ : Even k).mul_left _, by positivity,
    fun c => (fun i => ⟨_, lt (c.1 i)⟩, fun i => ⟨_, lt (c.2 i)⟩), fun τ z c => by simp only [matrixDef_362, e]⟩

theorem matrix_linear_eq_lem_11532 : IsMvpolyPolyWeightedHomogExistsPred6 := by
  intro g M
  obtain ⟨N, hN, even, N₀, ρ, hρ⟩ := matrix_linear_eq_lem_4052 g M
  obtain ⟨S, _, X, -, -, size, -, -, -, s₀, _, combinatorics_graph_eq_lem_462⟩ := combinatorics_graph_exists_lem_464 hN even
  obtain ⟨Y, dom, -, val⟩ := X.combinatorics_graph_eq_lem_1180 (χ := Empty.elim) (e := 0) (n := 0) size (by simp)
  generalize coreArithmeticDef_1312 _ _ _ _ = B at Y dom val
  have ne {τ} (h : MatrixLinearNs1282 τ) (z) : ∃ b, matrixDef_362 (g := g) N τ z b ≠ 0 := by
    obtain ⟨P, hP⟩ := h.polynomial_rings_prop_lem_1754
    obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨d, d₀, hd⟩ := convex_measure_eq_lem_4886 (M := N) h a
    exact (Function.ne_iff.1 (abs_ne_zero_lem_314 h even N₀ a)).imp fun b o => by
      rw [hP, hd]
      exact mul_ne_zero (mul_ne_zero d₀ (matrix_linear_ne_zero_lem_362 _)) o
  refine ⟨(Fintype.card ((MatrixLinearNs1568 (Fin g) N × MatrixLinearNs1568 (Fin g) N) × S) * (B ^ 2) ^ (g * (g + 1) / 2 + g) : ℕ), fun j l s hs hi => ?_⟩
  let r (u : MatrixLinearNs1568 (Fin g) N × MatrixLinearNs1568 (Fin g) N) := rename (R := ℂ) (Sum.elim (fun c => (.inl false, ρ c, u.2))
    fun c => ((.inl false, u.1, ρ c) : (Bool ⊕ (Option (Fin g) → MatrixLinearNs1568 (Fin g) N)) × _))
  have li : LinearIndependent ℂ fun (G : s) (x : (_ × S) × (Sym2 (Fin g) ⊕ Fin g → Fin (B ^ 2 * (j + l) + 1))) =>
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun i => (x.2 i : ℕ)) (aeval (Y.core_arithmetic_eq_lem_24118 x.1.2) (r x.1.1 G)) := by
    rw [Fintype.linearIndependent_iff] at hi ⊢
    refine fun c hc => hi c (funext fun p => ?_)
    have bi : (∑ G : s, c G • G.1).IsWeightedHomogeneous (matrixDef_230 g M) (j, l) :=
      (weightedHomogeneousSubmodule ℂ _ _).sum_mem fun G _ => Submodule.smul_mem _ _ (hs G G.2)
    obtain ⟨ξ, hξ, base, fibre, -⟩ := combinatorics_graph_eq_lem_462 (p.1.1, p.2) p.1.2
    obtain ⟨a, ha⟩ := ne p.1.2 0
    obtain ⟨b, hb⟩ := ne p.1.2 p.2
    have E₀ : sumDef_510 X.denominator ξ ≠ 0 := Complex.exp_ne_zero _
    have zero := Y.artin_galois_eq_zero_of_mvpoly_poly_lem_94 (P := r (a, b) _)
      (matrix_linear_eq_lem_9890 bi (by rintro (_ | _) <;> rfl)).rename_isHomogeneous (fun t d hd => by
        simpa [map_sum] using congrFun hc (((a, b), t), fun i => ⟨d i, Nat.lt_succ_of_le ((d.le_degree i).trans hd)⟩))
      _ ⟨s₀, ξ, dom ▸ hξ, 1, one_ne_zero, rfl⟩
    rw [eval_rename, show _ ∘ _ = fun i => (sumDef_510 X.denominator ξ * matrixDef_362 N p.1.1 p.2 b) ^
        (matrixDef_230 g M i).1 * (sumDef_510 X.denominator ξ * matrixDef_362 N p.1.1 0 a) ^ (matrixDef_230 g M i).2 *
          matrixDef_696 M p.1.1 p.2 i from funext (by
        rintro (i | i) <;>
          simp [val, CombinatoricsGraphNs98.coreArithmeticDef_2934, base, fibre, matrixDef_230, matrixDef_696, matrixDef_484, matrixDef_668, hρ] <;>
            ring), matrix_linear_eq_lem_2512 bi, mul_eq_zero_iff_left (mul_ne_zero (pow_ne_zero _ (mul_ne_zero E₀ hb))
      (pow_ne_zero _ (mul_ne_zero E₀ ha)))] at zero
    simpa [map_sum, aeval_eq_eval] using zero
  have := li.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fun, Fintype.card_sum, Sym2.card,
    Fintype.card_coe, Fintype.card_fin, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (g + 1)]
    at this
  rw [← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_le, mul_assoc, ← mul_pow]
  exact this.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.one_le_pow _ _ Y.pos) _) _))

end CoreArithmeticNs2522
