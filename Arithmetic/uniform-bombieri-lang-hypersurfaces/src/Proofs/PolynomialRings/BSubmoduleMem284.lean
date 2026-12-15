import Proofs.CoreArithmetic.Grp
import Proofs.PolynomialRings.BMvpolyPolyEqPart3
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace PolynomialRingsNs1172.B
open MvPolynomial MatrixLinearNs360.EffectiveForm MatrixLinearNs360.PolynomialRingsNs86 Z Set
open Fintype (card)
variable {L τ κ : Type} [Field L] [CharZero L] [Fintype τ] [Fintype κ] {g k : ℕ} {y : τ → L} {w : κ → L}
theorem Z.submodule_mem_lem_284 (h : 3 * g + 5 ≤ k) : matrixLinearDef_702 (3 * g) (k + 2) + k + 1 ≤ k ^ (8 * (3 * g + 2) ^ 3 + 1) := by
  have a : matrixLinearDef_702 (3 * g) (k + 2) ≤ k ^ (8 * (3 * g + 2) ^ 3) :=
    (Nat.pow_le_pow_left (show _ ≤ k ^ 2 by nlinarith) _).trans_eq (by rw [← pow_mul]; congr 1; ring)
  have b := Nat.le_self_pow (show 8 * (3 * g + 2) ^ 3 ≠ 0 by positivity) k
  rw [pow_succ]
  nlinarith
theorem ConvexMeasureNs1988.matrix_linear_prop_of_mvpoly_poly_lem_14 (F : ConvexMeasureNs1988 g y w) {σ : Type} [Fintype σ] (p : Option σ → MvPolynomial κ ℤ) (c : card (Option σ) ≤ g) (h : 3 * g + 5 ≤ k)
    (b : ∀ i, Bounded2 k (p i) ∧ constantCoeff (p i) = 0) (f : CoreArithmeticNs2236 fun i => aeval w (p i))
    (i : AlgebraicIndependent ℤ fun i => aeval w (p (some i))) :
    ∃ R : MvPolynomial κ ℤ, Bounded2 (T 8 (k ^ (8 * (3 * g + 2) ^ 3 + 1))) R ∧ aeval w R = 0 ∧ constantCoeff R ≠ 0 := by
  obtain ⟨n, l⟩ := f.matrix_linear_prop_of_mvpoly_poly_lem_14 i
  obtain ⟨P, o, s, e⟩ := F.matrix_linear_eq_of_finrank_lem (u := fun i => aeval w (p i)) (fun i => ⟨p i, 1, (b i).1, mvpoly_poly_eq_lem_1986, by simp, by simp⟩) (by omega) c n
  obtain ⟨W, d, z, a⟩ := l P o e
  have t := submodule_mem_lem_284 h
  generalize k ^ (8 * (3 * g + 2) ^ 3 + 1) = K at t ⊢
  replace s : Bounded2 K P := mvpoly_poly_eq_lem_672 s
  have combinatoricsGraphDef_180 : Bounded2 (3 * (K + 1) ^ Nat.card (Option σ) + K) W := ⟨((totalDegree_le_of_dvd_of_isDomain d o).trans s.1).trans (Nat.le_add_left _ _),
    (IsMatrixMatrixLePred2 o d s.1).trans (by rw [pow_add 2]; exact Nat.mul_le_mul_left _ s.2)⟩
  refine ⟨aeval p W, mvpoly_poly_eq_lem_672 ((matrixLinearDef_486 _ κ _ k W 0).2.2.2.2.2.2.2.2.2.2.2.1 combinatoricsGraphDef_180 p fun i => (b i).1) ?_, (mvpoly_poly_supp_le_lem_98 (aeval w : _ →ₐ[ℤ] L).toRingHom p W).trans z,
    a p fun i => (b i).2⟩
  have := core_arithmetic_le_lem_3080 0 K
  have : k ≤ T 0 K := core_arithmetic_le_lem_5026 0
  have : Nat.card (Option σ) ≤ T 0 K := core_arithmetic_le_lem_5026 0 (by rw [Nat.card_eq_fintype_card]; omega)
  refine tensorLiouvilleDef_134 8 0 ?_
  repeat' first | exact Le.coreArithmeticDef_56 (by with_reducible assumption) | (apply Le.core_arithmetic_eq_lem_126; decide) | apply Le.add | apply Le.mul | apply Le.pow
theorem ConvexMeasureNs1988.matrix_linear_prop_of_matrix_lem (F : ConvexMeasureNs1988 g y w) (n : ℕ) : ∀ (k : ℕ) (σ : Type) [Fintype σ] (p : σ → MvPolynomial κ ℤ), card σ = n → n ≤ g → 3 * g + 5 ≤ k →
    (∀ i, Bounded2 k (p i) ∧ constantCoeff (p i) = 0) → (CoreArithmeticNs2236 fun i => aeval w (p i)) →
    ∃ R : MvPolynomial κ ℤ, Bounded2 (T 8 (k ^ (8 * (3 * g + 2) ^ 3 + 1) ^ n)) R ∧ aeval w R = 0 ∧ constantCoeff R ≠ 0 := by
  classical
  induction n with
  | zero => exact fun k σ _ p c _ _ _ f => (Fintype.card_eq_zero_iff.1 c).elim (f ⊤ fun _ => ValuationSubring.mem_top _).choose
  | succ n ih =>
    intro k σ _ p c l h b f
    obtain ⟨j, -⟩ := f ⊤ fun _ => ValuationSubring.mem_top _
    have cd : ∀ j : σ, card {i // i ≠ j} = n := fun j => by
      have := Fintype.card_congr (Equiv.optionSubtypeNe j)
      rw [Fintype.card_option] at this
      omega
    have t := submodule_mem_lem_284 h
    by_cases i : AlgebraicIndependent ℤ fun i : {i // i ≠ j} => aeval w (p i) / aeval w (p j)
    · obtain ⟨j', i'⟩ := polynomial_rings_ne_lem_6 (u := fun i => aeval w (p i)) j i
      obtain ⟨R, r, s⟩ := F.matrix_linear_prop_of_mvpoly_poly_lem_14 (p ∘ Equiv.optionSubtypeNe j') (by rw [Fintype.card_option, cd]; exact l) h (fun _ => b _)
        (fun O q => let ⟨l, m⟩ := f O q; ⟨(Equiv.optionSubtypeNe j').symm l, by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using m⟩) i'
      exact ⟨R, mvpoly_poly_eq_lem_672 r (core_arithmetic_le_lem_3260 le_rfl (Nat.pow_le_pow_right (by omega) (Nat.le_self_pow n.succ_ne_zero _))), s⟩
    · obtain ⟨μ, o, s, e⟩ := F.matrix_linear_eq_of_finrank_lem (k := k) (u := fun i : {i // i ≠ j} => aeval w (p i) / aeval w (p j))
        (fun i => if z : aeval w (p j) = 0 then ⟨0, 1, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, by simp, by simp [z]⟩ else
        ⟨p i, p j, (b _).1, (b _).1, z, mul_div_cancel₀ _ z⟩) (by omega) (by rw [cd]; omega) i
      obtain ⟨v, m, z⟩ := IsConvexMeasureExistsPred2 o
      rw [pow_succ' _ n, pow_mul]
      refine ih _ _ (fun i : {i // i ≠ j} => p i - C (v i) * p j) (cd j) (by omega) (by omega) (fun i => ⟨mvpoly_poly_eq_lem_672 (polynomial_rings_eq_lem_468 (mvpoly_poly_eq_lem_672 (b i).1)
        (deriv_eq_lem_116 (coreArithmeticDef_2754 (((m i).trans s.1).trans Nat.lt_two_pow_self.le)) (b j).1)) t, by simp [(b _).2]⟩) ?_
      simpa using f.proj j e z

theorem polynomial_rings_eq_lem_776 : MvpolyPolyCoeffStruct26 := by
  intro L τ κ _ _ _ _ g y w F f
  have := F.2.1
  obtain ⟨R, b, r⟩ := F.matrix_linear_prop_of_matrix_lem _ (3 * g + 5) κ X rfl (by omega) le_rfl (fun i => ⟨mvpoly_poly_eq_lem_672 (mvpoly_poly_eq_lem_126 i), by simp⟩) (by simp only [aeval_X]; exact f)
  refine ⟨R, mvpoly_poly_eq_lem_672 b (core_arithmetic_le_lem_1264 (core_arithmetic_le_lem_6424 (k := 10) (x := g) ?_)), r⟩
  have x : ∀ {j}, Le j (T 0 g) g := .coreArithmeticDef_56 (core_arithmetic_le_lem_3080 0 g)
  exact tensorLiouvilleDef_134 10 0 (.pow (.add (.mul .abelian_heights_le_lem_14 x) .abelian_heights_le_lem_14) (.pow (.add (.mul .abelian_heights_le_lem_14 (.pow (.add (.mul .abelian_heights_le_lem_14 x) .abelian_heights_le_lem_14) .abelian_heights_le_lem_14)) .abelian_heights_le_lem_14) (.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 0))))

end PolynomialRingsNs1172.B
