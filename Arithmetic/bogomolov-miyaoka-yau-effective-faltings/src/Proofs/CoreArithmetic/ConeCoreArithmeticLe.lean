import Proofs.CoreArithmetic.ConeCoreArithmetic132
import Proofs.CoreArithmetic.PolynomialRingsNs966CoreArithmeticLePart3
import Proofs.WittSubspace.SharpFormContradictionPlaquetteAnd

namespace Arithmetic2.MilnorWood.Cone
open Arithmetic2.V Arithmetic2.V.EffectiveForm PolynomialRingsNs966

theorem core_arithmetic_le_lem_6160 (g : ℕ) : SharpForm.wittSubspaceDef_714 g ≤ (ack 4)^[5] g := by
  refine (abs_le_lem_2360 5 _).trans ?_
  have zmod_exists_lem_60 : ∀ f : ℕ → ℕ, Monotone f → (∀ x, 4 * 2 ^ x ≤ f x) → f (5 + 10 ^ 8 * (g + 1) ^ 3) ≤ f^[5] g := by
    intro f hf h
    have lt : ∀ x, 4 * (x + 1) ≤ f x := fun x => (Nat.mul_le_mul_left 4 Nat.lt_two_pow_self).trans (h x)
    refine hf (show _ ≤ f (f (f (f g))) from le_trans ?_ (h _))
    have h₁ := lt g
    have h₂ := lt (f g)
    have h₃ := lt (f (f g))
    have a : (g + 1) ^ 3 ≤ (2 ^ g) ^ 3 := Nat.pow_le_pow_left Nat.lt_two_pow_self 3
    have b : 2 ^ (g * 3 + 27) ≤ 2 ^ f (f (f g)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have c : 1 ≤ (g + 1) ^ 3 := Nat.one_le_pow _ _ g.succ_pos
    rw [pow_add, pow_mul] at b
    nlinarith
  exact zmod_exists_lem_60 _ (ack_mono_right 4) core_arithmetic_le_lem_6018

theorem core_arithmetic_eq_lem_1520 (e : PolynomialRingsNs966.WittSubspaceNs1034) (p : Cone.WittSubspaceNs1034) (frames : SharpForm.IsWittSubspaceEqPred1382) :
    IsArtinGaloisEqPred2244 fun s => ack 18 (s + 5) :=
  core_arithmetic_prop_lem_2514 e p core_arithmetic_eq_lem_2276 core_arithmetic_le_lem_6160 frames.1 _ fun g =>
    ((core_arithmetic_eq_lem_2276.core_arithmetic_le_lem_2706 10 1 g).trans (core_arithmetic_le_lem_3912 g)).trans (ack_mono_left _ (by norm_num))

end Arithmetic2.MilnorWood.Cone
