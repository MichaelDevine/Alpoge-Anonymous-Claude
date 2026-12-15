import Proofs.CoreArithmetic.CombinatoricsGraphNs342Approx
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342

open Module
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_18894 : IsArtinGaloisEqPred584 := by
  intro G K W L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ
  have hC := G.polynomial_rings_mem_of_has_deriv_deriv_lem
  have hV := hM.toCoreArithmeticNs1792
  have matrix_linear_le_lem_2040 := S.other β (S.inj_iff_lem_34.mp hβ)
  refine ⟨fun hg => ?_, fun s s' hs hs' => ?_⟩
  · obtain ⟨y, hy⟩ := approx hC S S.convexMeasureDef_14 (fun δ => δ.2.polynomial_rings_exists_lem_18) fun _ => 2
    have core_arithmetic_le_lem_1694 : ∀ δ ∈ S.convexMeasureDef_14, δ.2.nat_deg_exists_lem (y δ.1) = 1 := fun δ hδ => by
      have p := δ.2.matrix_linear_exists_lem_1188 hC.val_fld_3306
      rcases hy δ hδ with h | h
      · rwa [sub_eq_zero.mp h]
      · rw [← add_sub_cancel δ.2.polynomial_rings_exists_lem_18 (y δ.1), δ.2.core_arithmetic_eq_lem_19856 hC (δ.2.matrix_linear_ne_zero_lem_230 hC.val_fld_3306) (by omega), p]
    let y' : ∀ i, S.K i := fun i => if i = (S.matrix_linear_eq_lem_3368 β).1 then 0 else y i
    have y2 : ∀ δ ∈ S.convexMeasureDef_14, δ.2.suppSumProdDef 0 (y' δ.1) ∧ δ.2.val (y' δ.1) = 0 := fun δ hδ => core_arithmetic_eq_lem_22078 hC _ (by
      simp only [y', map_zero, sub_zero]
      split_ifs
      exacts [.inl rfl, .inr (core_arithmetic_le_lem_1694 δ hδ).ge])
    have IsPolynomialRingsExistsPred102 : ∀ δ, M.IsPolynomialRingsExistsPred102 (fun _ => (1 : Ω)) (fun _ => 1) δ = 1 := fun δ => by
      rw [ComplexAnalyticNs64.IsPolynomialRingsExistsPred102, inv_one, one_smul, hV.ideal_iff_lem_106]
    obtain ⟨a, a1, a2, a3⟩ := W.twist L Ω F t hB X b S M hM (fun _ => 1) (fun _ => 1) {(S.matrix_linear_eq_lem_3368 β).1} ∅ y'
      (fun _ => one_ne_zero) (fun _ _ => ⟨rfl, by simp⟩)
      (fun γ hγ h1 h2 => S.other γ (S.inj_iff_lem_34.mp hγ) (h2.trans h1.symm))
      (by
        rintro _ rfl
        rw [hg, Finset.sum_eq_zero fun δ _ => by rw [IsPolynomialRingsExistsPred102, δ.2.artin_galois_eq_zero_lem_10 hC.val_eq_lem_308]]
        norm_num)
      (fun δ hδ => by
        rw [IsPolynomialRingsExistsPred102, IsPolynomialRingsExistsPred102, mul_one, mul_one, (y2 δ hδ).2, (y2 _ (S.artin_galois_ne_zero_lem_92.mpr hδ)).2]
        exact ⟨(y2 δ hδ).1, rfl⟩)
      fun δ _ h => .inl (if_pos (h.resolve_right (Finset.notMem_empty δ)))
    simp only [one_smul, mul_one] at a1 a2
    have polynomial_rings_le_lem_1128 : β.2.nat_deg_exists_lem (M.red β.1 a) = 1 := by rw [(a1 _).2, show y' β.1 = y β.1 from if_neg matrix_linear_le_lem_2040.symm, core_arithmetic_le_lem_1694 β hβ]
    refine ⟨a, fun x ⟨γ, h1, h2⟩ => ?_, (hV.core_arithmetic_iff_lem_1046 (a1 _).1).mpr fun h => ?_, polynomial_rings_le_lem_1128⟩
    · by_cases hγ : γ ∈ S.convexMeasureDef_14
      exacts [a2 γ hγ x h2, a3 γ hγ (.inl h1) x h2]
    · rw [h, Place.artin_galois_eq_zero_lem_4] at polynomial_rings_le_lem_1128
      exact zero_ne_one polynomial_rings_le_lem_1128
  have small : ∀ r : Ω, r ≠ 0 → b.1 r < 1 → ∃ g : F, M.v β.1 g = 1 ∧ M.v (S.matrix_linear_eq_lem_3368 β).1 g = b.1 r := by
    intro r abelianHeightsDef_526 r1
    obtain ⟨-, -, x1, core_arithmetic_le_lem_5742⟩ := K.coord L Ω F t hB X b S M hM β
    have core_arithmetic_le_lem_5916 := (log_iff_lem_10 ((map_ne_zero (M.v (S.matrix_linear_eq_lem_3368 β).1)).mpr fun h => by simp [h] at x1)).mp (core_arithmetic_le_lem_5742 hβ).1
    obtain ⟨k, hk⟩ := NNReal.exists_pow_lt_of_lt_one (pos_iff_ne_zero.mpr ((map_ne_zero b.1).mpr abelianHeightsDef_526)) core_arithmetic_le_lem_5916
    have linear_recurrence_eq_lem_476 : k ≠ 0 := by
      rintro rfl
      exact r1.not_gt (by simpa using hk)
    obtain ⟨ξ, rfl⟩ := hB.polynomial_rings_ne_zero_lem_2 r (Nat.pos_of_ne_zero linear_recurrence_eq_lem_476)
    rw [map_pow] at hk r1
    obtain ⟨d1, -, d3⟩ := (K.clear L Ω F t hB X b S M hM β).1 ξ
      ⟨(pow_lt_one_iff linear_recurrence_eq_lem_476).mp r1, fun _ => lt_of_pow_lt_pow_left₀ k zero_le hk⟩
    exact ⟨_ ^ k, by rw [map_pow, d1, one_pow], by rw [map_pow, map_pow, d3 hβ]⟩
  obtain ⟨g, g1, g2⟩ : ∃ g : F, M.v β.1 g = 1 ∧ M.v (S.matrix_linear_eq_lem_3368 β).1 g = b.1 (s' / s) := by
    rcases lt_trichotomy (b.1 (s' / s)) 1 with h | h | h
    · exact small _ (div_ne_zero hs' hs) h
    · exact ⟨1, map_one _, (map_one _).trans h.symm⟩
    · obtain ⟨g, g1, g2⟩ := small (s' / s)⁻¹ (inv_ne_zero (div_ne_zero hs' hs))
        (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h)
      exact ⟨g⁻¹, by rw [map_inv₀, g1, inv_one], by rw [map_inv₀, g2, map_inv₀, inv_inv]⟩
  exact ⟨s • g, by rw [hV.core_arithmetic_le_lem_834, g1, mul_one], by rw [hV.core_arithmetic_le_lem_834, g2, ← map_mul, mul_div_cancel₀ _ hs]⟩

end Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342
