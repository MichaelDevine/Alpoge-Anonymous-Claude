import Proofs.AbelianHeights.ExplicitInequalitiesCombinatoricsGraphLe
import Proofs.AbelianHeights.ExplicitInequalitiesCombinatoricsGraphLePart2
import Proofs.PolynomialRings.CoreArithmeticNs3310PolynomialRingsLe
import Proofs.WittSubspace.CoreArithmeticNs3310InfPlaceFinPart2
import Proofs.CoreArithmetic.PointBoundsCoreArithmeticEqPart3
import Proofs.WittSubspace.PolynomialRingsNs106WeightedHomogEq

set_option autoImplicit false

namespace MatrixLinearNs1754
open NumberField Module Arithmetic2 Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs612
open AbcStatement (tower)

theorem mvpoly_poly_abs_le_lem_28 {G : ℕ → ℕ} (h : CoreArithmeticNs3170 G) (b : ℕ) : G b ≤ G^[99] b :=
  (Function.id_le_iterate_of_id_le (f := G) (fun a => ((Nat.le_add_right a 2).trans
    (Nat.le_self_pow (by omega) _)).trans (h.2 a)) 98 (G b)).trans_eq (Function.iterate_succ_apply G 98 b).symm

theorem core_arithmetic_le_lem_6428 {G : ℕ → ℕ} (h : CoreArithmeticNs3170 G) : CoreArithmeticNs3170 G^[99] := ⟨h.1.iterate 99, fun b => (h.2 b).trans (mvpoly_poly_abs_le_lem_28 h b)⟩

theorem core_arithmetic_le_lem_5596 {E G : ℕ → ℕ} (h : PointBounds.MatrixLinearQuotientsNs E) (le : ∀ g, E g ≤ G g) : ExplicitInequalities.IsMvpolyPolyLePred30 G :=
  fun g σ ν κ _ _ _ _ _ ρ p q h1 h2 h3 F _ _ x v u v' h4 h5 core_arithmetic_eq_lem_23628 =>
    have k : g ≤ 2 ^ 2 ^ g := Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le
    (h g σ ν κ ρ p q h1 (fun i => ⟨(h2 i).1.trans k, (h2 i).2.trans (Nat.pow_le_pow_right two_pos k)⟩) h3 F x v u v'
      h4 h5 core_arithmetic_eq_lem_23628).imp
      (fun ⟨H, a, b, c⟩ => ⟨H, a, ⟨b.1.trans (le g), b.2.trans (Nat.pow_le_pow_right two_pos (le g))⟩, c⟩)
      fun e a b ha hb => (e a b ha hb).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left ((core_arithmetic_eq_lem_22296 F).2.1 _ _ (le g)) (Nat.cast_nonneg _)))

theorem witt_subspace_prop_lem_326 {E G : ℕ → ℕ} (h : PointBounds.MatrixLinearQuotientsNs E) (hG : CoreArithmeticNs3170 G) (le : ∀ g, E g ≤ G g) :
    ExplicitInequalities.PolynomialRingsNs780 ((G^[99] : ℕ → ℕ)^[99] : ℕ → ℕ)^[99] :=
  ExplicitInequalities.abelian_heights_eq_lem_2538 core_arithmetic_eq_lem_22296 _ _ ⟨core_arithmetic_le_lem_6428 (core_arithmetic_le_lem_6428 hG), fun _ => le_rfl⟩
    (ExplicitInequalities.abelian_heights_le_lem_1126 core_arithmetic_eq_lem_22296 PolynomialRingsNs106.witt_subspace_eq_lem_1648 _ _ ⟨core_arithmetic_le_lem_6428 hG, fun _ => le_rfl⟩
      (core_arithmetic_le_lem_5596 h fun g => (le g).trans (mvpoly_poly_abs_le_lem_28 hG g)) (CoreArithmeticNs3310.witt_subspace_eq_lem_1618 _ _ ⟨hG, fun _ => le_rfl⟩)
      (CoreArithmeticNs3310.polynomial_rings_eq_lem_416 _ _ ⟨hG, fun _ => le_rfl⟩))

def ArtinGaloisStruct12 (g : ℕ) : ℕ := tower 3 (10 ^ 15 * ((g + 1) ^ 3 + 1) ^ 5) + 1 + (g + 2) ^ (g + 2)

def size : ℕ → ℕ := ((ArtinGaloisStruct12^[99] : ℕ → ℕ)^[99] : ℕ → ℕ)^[99]

theorem core_arithmetic_le_lem_5722 (k : ℕ) {a b : ℕ} (h : a ≤ b) : tower k a ≤ tower k b := by
  induction k with
  | zero => exact h
  | succ k ih => exact Nat.pow_le_pow_right two_pos ih

theorem core_arithmetic_eq_lem_2276 : CoreArithmeticNs3170 ArtinGaloisStruct12 :=
  ⟨fun a b h => Nat.add_le_add (Nat.add_le_add_right (core_arithmetic_le_lem_5722 3 (by gcongr)) 1)
    ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))),
    fun _ => Nat.le_add_left _ _⟩

theorem discr_finrank_log_le_lem_14 : ExplicitInequalities.PolynomialRingsNs780 size :=
  witt_subspace_prop_lem_326 (PointBounds.abelian_heights_eq_lem_3092 core_arithmetic_eq_lem_16780 _ PointBounds.core_arithmetic_eq_lem_7970) core_arithmetic_eq_lem_2276 fun _ => Nat.le_add_right _ _

theorem witt_subspace_le_lem_258 (B : ℕ) (F : Type) [Field F] [NumberField F] : finrank ℚ F * artinGaloisDef_10 B F ≤
    ((B * finrank ℚ F ^ (B + 1) : ℕ) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
  have d1 : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  have d0 : (0 : ℝ) < finrank ℚ F := by linarith
  have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg d1))
    (show 1 + Real.log (finrank ℚ F : ℝ) ≤ finrank ℚ F by linarith [Real.log_le_sub_one_of_pos d0]) B) d0.le
  have h2 := le_mul_of_one_le_left (Real.log_nonneg (show (1 : ℝ) ≤ |(discr F : ℝ)| by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))) (one_le_pow₀ (n := B + 1) d1)
  have h3 : finrank ℚ F * discrFinrankLogDef_4 F = Real.log |(discr F : ℝ)| := mul_div_cancel₀ _ d0.ne'
  rw [artinGaloisDef_10, mul_left_comm, Nat.cast_mul, Nat.cast_pow, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [pow_succ] at h2 ⊢
  linarith

theorem core_arithmetic_eq_lem_18176 {G : ℕ → ℕ} (h : ExplicitInequalities.PolynomialRingsNs780 G) : WittSubspaceNs424.PolynomialRingsNs780 G fun n d => G n * d ^ (G n + 1) :=
  fun n σ ν B _ _ _ _ _ _ β ρ h1 h2 F _ _ x v linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844 => (h n σ ν B β ρ h1 h2 F x v ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩).imp_right
    fun e => e.trans (add_le_add le_rfl (witt_subspace_le_lem_258 _ F))

theorem core_arithmetic_eq_lem_6056 : WittSubspaceNs424.PolynomialRingsNs780 size fun n d => size n * d ^ (size n + 1) := core_arithmetic_eq_lem_18176 discr_finrank_log_le_lem_14

end MatrixLinearNs1754
