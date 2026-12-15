import Proofs.CoreArithmetic.PolynomialRingsNs1842CoreArithmeticLePart3
import Proofs.CoreArithmetic.CoreArithmeticNs288LogAbsLe

noncomputable section
namespace Arithmetic2.PolynomialRingsNs1842
open AbcStatement NumberField Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.SharpForm Arithmetic2.PolynomialRingsNs264 Arithmetic2.DivisorialModels CoreArithmeticNs350

namespace CoreArithmeticNs2750
variable {S C N E E' : ℕ → ℕ} {T : ℕ → ℕ → ℕ}

theorem core_arithmetic_le_lem_6254 {T S C l A E d : ℕ} {L ℓ : ℝ} (hT : 1 ≤ T) (hA : S ≤ A) (hE : S * (C + l + 3) * T ≤ E)
    (hd : 1 ≤ d) (hL : 0 ≤ L) (hℓ : ℓ ≤ l + 1) : (S : ℝ) * ((L + T) / d + ℓ + 1) ≤ A * (L / d) + E := by
  have h₁ : S * (T + l + 2) ≤ E := by
    have : T + l + 2 ≤ (C + l + 3) * T := by nlinarith
    exact ((Nat.mul_le_mul_left S this).trans_eq (mul_assoc _ _ _).symm).trans hE
  have h₂ : (S : ℝ) * (T + l + 2) ≤ E := by exact_mod_cast h₁
  have h₃ : (T : ℝ) / d ≤ T := div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hd)
  have h₄ : (S : ℝ) * (L / d) ≤ A * (L / d) := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hA) (by positivity)
  have h₅ : (S : ℝ) * (T / d + ℓ + 1) ≤ S * (T + l + 2) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  rw [add_div]
  linarith

theorem abelian_heights_eq_lem_20 (hT : ∀ g d, 1 ≤ T g d) (hS : ∀ g, 4 * g + 2 ≤ S g)
    (hE : ∀ g d, S g * (C g + Nat.log 2 (N g) + 3) * T g d ≤ E (g + d))
    (h : IsWittSubspacePropPred18 (fun _ P m f => ∀ i, IsValExistsPred36 P m 0 (f i)) S (fun g d => T g d + C g) fun g d L =>
      S g * ((L + T g d) / d + Real.log (N g) + 1)) : DivisorialModels.IsWittSubspaceEqPred1030 E := by
  intro g P T' m f hF hQ hI F _ _ y hy
  have hA : S g ≤ E g := core_arithmetic_le_lem_4474 (hT g 0) (hE g 0)
  refine (h g P T' m f hF hQ hI F y hy).imp (Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs390.abelian_heights_prop_lem_178
    (core_arithmetic_le_lem_1908 (hT g _) (by have := hS g; omega) (hE g _))) fun hH => hH.trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hA) (AbelianHeightsNs32.abelian_heights_le_lem_446 P y)
  · exact core_arithmetic_le_lem_6254 (hT g _) hA (hE g _) Module.finrank_pos (AbelianHeightsNs32.discr_log_abs_le_lem_36 F)
      (log_abs_le_lem_180 _)

theorem core_arithmetic_eq_of_mono_lem_4 (mono : Monotone E) (hE : ∀ g, E ((g + 2) ^ 2) ≤ E' g)
    (h : IsArtinGaloisEqPred1506 (fun g => wittSubspaceDef_390 E ((g + 2) ^ 2)) fun g d L =>
      E ((g + 2) ^ 2) * (L / d) + E ((g + 2) ^ 2 + d)) :
    IsArtinGaloisEqPred1506 (wittSubspaceDef_390 E') fun g d L => E' g * (L / d) + E' (g + d) := by
  have le : ∀ g d, E ((g + 2) ^ 2 + d) ≤ E' (g + d) := fun g d =>
    (mono (by nlinarith [Nat.zero_le (g * d), Nat.zero_le (d * d)])).trans (hE (g + d))
  intro g k _ _ θ V b hb n m T f w t h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628 F _ _ _ x hx hxb
  exact (h g k θ V b hb n m T f h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628 F x hx hxb).imp (Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs390.abelian_heights_prop_lem_178 (le g _))
    fun hH => hH.trans (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hE g))
      (div_nonneg (AbelianHeightsNs32.discr_log_abs_le_lem_36 F) (Nat.cast_nonneg _))) (Nat.cast_le.2 (le g _)))

end CoreArithmeticNs2750

theorem core_arithmetic_le_lem_1922 : PolynomialRingsNs1842.CoreArithmeticNs2750 := by
  intro hT
  have hB : ∀ a β, 1 ≤ wittSubspaceDef_220 a β := fun a β => by unfold wittSubspaceDef_220; exact core_arithmetic_le_lem_3732 _ (by norm_num)
  have mono : Monotone artinGaloisDef_874 := fun a b hab => by
    unfold artinGaloisDef_874
    exact CoreArithmeticNs288.abs_eq_lem_236 _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hab) 2))
  unfold IsArtinGaloisEqPred1706 IsArtinGaloisEqPred1298 IsArtinGaloisEqPred174
  dsimp only
  exact ⟨core_arithmetic_eq_lem_20108 (S := fun g => size (depth g)) (C := fun g => size (count_2 g + 1)) (N := fun g => polynomialRingsDef_502 g)
      (T := fun g d => wittSubspaceDef_220 (g + 1 + d) (polynomialRingsDef_732 g)) (fun _ _ => hB _ _) (fun g => (hT g 0).2.2.1)
      fun g d => (hT g d).2.1,
    CoreArithmeticNs2750.abelian_heights_eq_lem_20 (S := fun g => size (depth g)) (C := fun g => size (count_2 g + 1)) (N := fun g => polynomialRingsDef_502 g)
      (T := fun g d => wittSubspaceDef_220 (g + 1 + d) (polynomialRingsDef_732 g)) (fun _ _ => hB _ _) (fun g => (hT g 0).2.2.1)
      fun g d => (hT g d).2.1,
    CoreArithmeticNs2750.core_arithmetic_eq_of_mono_lem_4 mono fun g => (hT g 0).2.2.2⟩

end Arithmetic2.PolynomialRingsNs1842
