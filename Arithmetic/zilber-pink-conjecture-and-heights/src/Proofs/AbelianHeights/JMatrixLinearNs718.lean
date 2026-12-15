import Proofs.ArtinGalois.MixedShimuraBoundsFinrankSumLe
import Proofs.CoreArithmetic.MixedShimuraBoundsAbsLe1170
import Proofs.CoreArithmetic.JMatrixLinearNs718
import Proofs.ArtinGalois.PComplexAnalytic2

set_option autoImplicit false
namespace MixedShimuraBounds.J
open PureShimura MixedShimura
open PureShimuraBounds (PolynomialRingsNs712 ArtinGaloisStruct594 IsCombinatoricsGraphLePred60)
open PureShimuraBounds.J (CoreArithmeticNs206 B)
abbrev MatrixLinearNs718 := PureShimuraBounds.J.MatrixLinearNs718
variable {m i : ℕ} {S : WittSubspaceNs1120} {X Y : (ℕ → ℕ) → Prop}
theorem up (h : MatrixLinearNs718 m i X) (m' i' : ℕ) (a : m ≤ m' := by decide) (b : i ≤ i' := by decide) : MatrixLinearNs718 m' i' X := fun _ g l => PureShimuraBounds.J.MatrixLinearNs718.at h g l i' a b
theorem matrix_linear_eq_lem_6810 (h : MatrixLinearNs718 m i X) (h' : MatrixLinearNs718 m i Y) : MatrixLinearNs718 m i fun F => X F ∧ Y F := fun F g l => ⟨h F g l, h' F g l⟩
theorem matrix_linear_le_lem_32 (j : ∀ F, PolynomialRingsNs712 F → X F → Y (IsCombinatoricsGraphLePred60 F)) (h : MatrixLinearNs718 m i X) : MatrixLinearNs718 m (1 + i) Y := PureShimuraBounds.J.MatrixLinearNs718.idealDef_4 fun F g l => j _ (PureShimuraBounds.J.abs_le_lem_2042 g i) (h F g l)
theorem tendstoDef_18 {X Y : (ℕ → ℕ) → WittSubspaceNs1120 → Prop} (j : CoreArithmeticNs3820 X Y) (p : MatrixLinearNs718 m i (MvpolyPolyStruct20 · S)) (h : MatrixLinearNs718 m i (X · S)) : MatrixLinearNs718 m (1 + i) (Y · S) :=
  PureShimuraBounds.J.MatrixLinearNs718.idealDef_4 fun F g l => j _ S (p F g l) (h F g l)
theorem lo (M : CoreArithmeticNs206 Y) (k n : ℕ) (j : ∀ F, PolynomialRingsNs712 F → X F → Y (IsCombinatoricsGraphLePred60^[k] (PureShimuraBounds.artinGaloisDef (IsCombinatoricsGraphLePred60^[n] F)))) (h : MatrixLinearNs718 m i X) (a : 6 ≤ m := by decide)
    (b : n + i ≤ 999 := by decide) : MatrixLinearNs718 (m + 1) k Y :=
  PureShimuraBounds.J.MatrixLinearNs718.artinGaloisDef M k (i := n + i) (fun g => by rw [Function.iterate_add_apply]; exact j _ (PureShimuraBounds.J.abs_le_lem_2042 g i) (h _ g le_rfl)) a b
theorem polynomial_rings_eq_of_mvpoly_poly_lem_118 : CoreArithmeticNs206 (IsAbelianHeightsEqPred618 · S) := fun F G l h D R s y k _ ξ t p w => by
  have := h D R s y k ξ t p w
  have z : 0 ≤ OptimalSubvarieties.MatrixLinearNs1842.ht ξ := div_nonneg (Finset.sum_nonneg fun i _ => Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have t0 : 0 ≤ t := nonneg_of_mul_nonneg_left (by simpa using w ∅ (by simp)) (Nat.cast_pos.2 (Module.finrank_pos (R := ℚ) (M := k)))
  have abelianHeightsDef_526 : 0 ≤ OptimalSubvarieties.MatrixLinearNs1842.discrFinrankLogDef_6 k := div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero k))) (Nat.cast_nonneg _)
  exact this.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (l R)) (by positivity))
theorem abelian_heights_eq_lem_154 : CoreArithmeticNs206 (IsFinrankLePred74 · S) := fun F G l h D R s A a y y' k₀ k _ _ b c d => (h D R s A a y y' k₀ k b c d).imp
  (fun ⟨U, N, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4, h_lt_hyp_1872⟩ => ⟨U, N, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4.trans (pow_le_pow_right₀ (by linarith) (l R)), h_lt_hyp_1872⟩) fun w T t =>
    (w T t).trans (mul_le_mul_of_nonneg_right (add_le_add_right (pow_le_pow_right₀
      (by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)]) (l R)) _) (Nat.cast_nonneg _))
theorem abelian_heights_eq_lem_802 : CoreArithmeticNs206 (IsWittSubspaceExistsPred94 · S) := fun F G l h D R s A a y y' k _ ξ b c => (h D R s A a y y' k ξ b c).imp
  (fun ⟨U, N, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4, h_lt_hyp_1872⟩ => ⟨U, N, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4, h_lt_hyp_1872.trans (pow_le_pow_right₀ (by linarith) (l R))⟩) fun w T t =>
    (w T t).trans (mul_le_mul_of_nonneg_right (add_le_add_right (pow_le_pow_right₀ (by linarith) (l R)) _) (Nat.cast_nonneg _))
theorem abelian_heights_eq_lem_1156 (h0 : OptimalSubvarieties.MatrixLinearNs1842.CardStruct) : CoreArithmeticNs206 (IsWittSubspaceEqPred242 · S) := fun F G l h g M lv a f R scheme_eq_lem_284 μ b 𝒢 c x d H e =>
  let ⟨ω, u, v⟩ := h g M lv a f R scheme_eq_lem_284 μ b 𝒢 c x d H e
  ⟨ω, u.trans (pow_le_pow_right₀ (by linarith [(ArtinGaloisNs298.P.artin_galois_le_lem_1020 h0 e).2.2, Nat.cast_nonneg (α := ℝ) d]) (l R)), v⟩
theorem abelian_heights_eq_lem_3216 : CoreArithmeticNs206 (IsCoreArithmeticEqPred692 · S) := fun F G l h g r M R b lv scheme_eq_lem_284 s δ V c =>
  let ⟨u, v, w⟩ := h g r M R b lv scheme_eq_lem_284 s δ V c
  ⟨u, v.trans (l _), fun W o i => let ⟨P, p1, ⟨⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩, p2⟩, core_arithmetic_ne_zero_lem_70⟩ := w W o i; ⟨P, p1, ⟨⟨k, linear_recurrence_eq_lem_486.trans (l _), linear_recurrence_eq_lem_500⟩, p2⟩, core_arithmetic_ne_zero_lem_70⟩⟩
end MixedShimuraBounds.J
