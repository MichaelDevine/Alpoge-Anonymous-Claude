import Proofs.CoreArithmetic.PolynomialRingsNs1366MatrixIff8
import Proofs.AbelianHeights.AbelianHeightsNs4AbelianHeightsEqPart2

namespace CoreArithmeticNs2522.AbelianHeightsNs4

open CoreArithmeticNs1168.K PolynomialRingsNs1366

variable {e C : ℕ → ℕ → ℕ} {d G : ℕ} {Γ : Subgroup (RingAut ℂ)}

private theorem core_arithmetic_le_lem_262 (j : ℕ) (x : ℕ × ℕ × ℕ) : x.2.2 ≤ ((witt_subspace_prop_lem_522 e C d G)^[j] x).2.2 := by
  induction j generalizing x with
  | zero => exact le_rfl
  | succ j ih => exact le_trans (by simp only [witt_subspace_prop_lem_522]; omega) (ih (witt_subspace_prop_lem_522 e C d G x))

private theorem ArtinGaloisNs2078.mono {g k} {X : PolynomialRingsNs1366 g k Γ} {D D' H H'} (h : X.ArtinGaloisNs2078 D H) (hD : D ≤ D') (hH : H ≤ H') :
    X.ArtinGaloisNs2078 D' H' := by
  obtain ⟨⟨L, _, _, i, y, a, b, c⟩, S, s, t⟩ := h
  exact ⟨⟨L, _, ‹_›, i, y, a, b.trans hD, c.trans hH⟩, S, s, t.trans hH⟩

theorem core_arithmetic_eq_lem_11024 : AbelianHeightsNs248 → ConvexMeasureNs1498 → CoreArithmeticNs2474 → CoreArithmeticNs3444 → CoreArithmeticNs500 → IsSubmoduleMatrixNeZeroPred := by
  intro rules abelian_heights_exists_lem_2 zero restrict low e C core_arithmetic_eq_lem_20108 G Γ X d a η i₀ hd fixed height
  have h_eq_hyp_66 := height.1
  suffices key : ∀ j g k (Y : PolynomialRingsNs1366 g k Γ) (φ : Hom Y X) b ν B, g < j → g ≤ G → φ.CoreArithmeticNs222 → 0 < ν →
      ν • a - φ.real b ∈ X.matrixMatrixDef_12 → X.PolynomialRingsNs84 a ((witt_subspace_prop_lem_522 e C d G)^[j] (k, ν, B)).2.2 η from
    key _ G 1 X (.polynomial_rings_eq_lem_6 X) a 1 1 G.lt_succ_self le_rfl Hom.core_arithmetic_eq_lem_14248 one_pos (by simp [Hom.polynomial_rings_eq_lem_6])
  intro j
  induction j with
  | zero => exact fun _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ j ih =>
    intro g k Y φ b ν B hj hG hφ h_step_hyp_23374 hb
    have up := core_arithmetic_le_lem_262 (e := e) (C := C) (d := d) (G := G) j (witt_subspace_prop_lem_522 e C d G (k, ν, B))
    rw [Function.iterate_succ_apply]
    change B + k + ν + ν ^ 2 * sumDef_154 e C d (G + k) ≤ _ at up
    obtain ⟨f₁, h₁⟩ := (rules _ _ _ X a η fixed).2 ν _ h_step_hyp_23374.ne' hb
    obtain ⟨p₁, p₂⟩ := abelian_heights_exists_lem_2 _ _ _ X _ _ Y φ b hφ
    have f₂ := p₁.1 f₁
    rcases eq_or_ne g 0 with rfl | g₀
    · exact ⟨ν, h_step_hyp_23374, by omega, .inl (by rwa [Subsingleton.elim b 0, map_zero, sub_zero] at hb)⟩
    by_cases test : Y.IsAbelianHeightsEqZeroPred4 (sumDef_592 e C d (G + k)) b
    · have one : 1 ≤ ν ^ 2 := Nat.one_le_pow _ _ h_step_hyp_23374
      refine ⟨ν, h_step_hyp_23374, by omega, .inr ⟨g, hG, k, by omega, Y, φ, b, hφ, hb, ArtinGaloisNs2078.mono
        (low e C core_arithmetic_eq_lem_20108 _ _ _ Y d _ b _ g₀ (by omega) i₀ hd f₂ ((p₂ i₀ f₂ _).1 (h₁ height)) test) (by nlinarith) ?_⟩⟩
      rw [← mul_assoc, mul_comm _ (_ ^ 2)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_add_self.trans up) h_eq_hyp_66
    obtain ⟨p, q, hp, hq, x, hx⟩ := zero _ _ _ Y (sumDef_592 e C d (G + k)) (G + k + sumDef_592 e C d (G + k)) b (by omega)
      (mul_ne_zero two_ne_zero (Nat.factorial_ne_zero _)) (even_two_mul _) f₂ test
    obtain ⟨g', hg', Y', φ', hφ', range⟩ := restrict _ _ _ Y _ p q (Nat.factorial_ne_zero _) hp hq
    obtain ⟨b', hb'⟩ := range x
    refine ih g' _ Y' (φ.comp φ') b' _ _ (by omega) (by omega) (hφ.comp hφ') (mul_pos h_step_hyp_23374 (Nat.factorial_pos _)) ?_
    have := add_mem (nsmul_mem hb (coreArithmeticDef_1506 (G + k + sumDef_592 e C d (G + k))).factorial) (φ.core_arithmetic_mem_lem_1064 hx)
    rw [map_sub, map_nsmul, ← hb', smul_sub, sub_add_sub_cancel, ← mul_smul, mul_comm] at this
    exact this

end CoreArithmeticNs2522.AbelianHeightsNs4
