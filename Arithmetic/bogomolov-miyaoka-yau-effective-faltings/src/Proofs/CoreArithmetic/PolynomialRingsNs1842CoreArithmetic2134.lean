import Proofs.ArtinGalois.PolynomialRingsNs1842ArtinGalois874
import Proofs.CoreArithmetic.PolynomialRingsNs264CoreArithmeticEq
import Proofs.AbelianHeights.AbelianHeightsNs390BoundsWittSubspaceMvpoly
import Proofs.SchemesCurves.SchemeSettingPolynomialRingsMvpoly

namespace Arithmetic2.PolynomialRingsNs1842
open AbcStatement NumberField Module Arithmetic2.V Arithmetic2.DivisorialModels Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs390

theorem core_arithmetic_prop_lem_2134 {P : Pair} {m k t N : ℕ} {u : Fin t → P.K} {f : Fin N → P.K}
    (h : PolynomialRingsNs264.IsMatrixLinearEqPred736 P m k u f) (i : Fin N) : IsValExistsPred36 P m k (f i) := fun O b hO hx =>
  have ⟨I, h₁, h₂, h₃⟩ := h O b (fun q => hO.1 q) hx
  ⟨u ∘ I, h₁, h₂ i, h₃⟩

theorem core_arithmetic_prop_lem_2724 {P : Pair} {m k : ℕ} {f : P.K} (h : P.IsSumProdExistsPred2 m k f) :
    IsValExistsPred36 P m k f :=
  have ⟨_, _, _, _, _, _, _, hu⟩ := PolynomialRingsNs264.core_arithmetic_eq_lem_2054 P m k 1 (fun _ => f) fun _ => h
  core_arithmetic_prop_lem_2134 hu 0

theorem core_arithmetic_prop_lem_1768 {B : ℕ → ℕ}
    (h : IsArtinGaloisEqPred1506 (fun g _ => B g) fun g d L => logDef_40 (B g) d L) : SchemeSetting.BombieriLang := by
  refine SchemeSetting.schemes_curves_eq_lem_2902 (fun b => ∑ g ∈ Finset.range (b + 1), B g * (b + 1) ^ B g) ?_
  have le : ∀ g b, g ≤ b → B g * (b + 1) ^ B g ≤ ∑ g ∈ Finset.range (b + 1), B g * (b + 1) ^ B g := fun g b hg =>
    Finset.single_le_sum (f := fun g => B g * (b + 1) ^ B g) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hg))
  intro g k _ _ θ V b hb n m T f w t hθ hg ht hw hf h_eq_hyp_6070 F _ _ _ x hx hxb
  refine (h g k θ V b hb n m T f hθ hg ht hw hf h_eq_hyp_6070 F x hx hxb).imp
    (abelian_heights_prop_lem_178 ((Nat.le_mul_of_pos_right _ (by positivity)).trans (le g g le_rfl))) fun h => h.trans ?_
  have hL := discr_abs_le_lem_22 F
  have hd : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le g _ (Nat.le_add_right g _))) (by positivity))
  generalize finrank ℚ F = d at hd ⊢
  generalize Real.log |(discr F : ℝ)| = L at hL ⊢
  have hg₀ : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h₁ : (1 + Real.log d) ^ B g ≤ (g + d + 1 : ℝ) ^ B g :=
    pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg hd))
      (by have := Real.log_le_self (zero_le_one.trans hd); linarith) _
  have h₂ : L / d ≤ (g + d + 1 : ℝ) ^ B g * L :=
    (div_le_self hL hd).trans (le_mul_of_one_le_left hL (one_le_pow₀ (by linarith)))
  simp only [logDef_40]
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

end Arithmetic2.PolynomialRingsNs1842
