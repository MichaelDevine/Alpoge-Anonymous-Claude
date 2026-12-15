module
public import Proofs.AbelianHeights.AbelianHeightsNs156CoeffNatDeg

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs156

open NumberField IsDedekindDomain Polynomial AbcStatement Arithmetic2.V.EffectiveForm

variable {F : Type} [Field F] [NumberField F]

private theorem prime_spectrum_val_abs_exists_lem_4 (R : Finset F) {x : F} (hx : x ∉ R) :
    {v : HeightOneSpectrum (𝓞 F) |
      1 < v.valuation F x ∨ ∃ ρ ∈ R, v.valuation F (x - ρ) < 1}.Finite := by
  have hρ : ∀ ρ ∈ (R : Set F),
      {v : HeightOneSpectrum (𝓞 F) | v.valuation F (x - ρ) < 1}.Finite := by
    intro ρ hρ
    have coeff_ne_zero_of_val_lem : x - ρ ≠ 0 := sub_ne_zero.mpr fun h => hx (h ▸ hρ)
    refine (HeightOneSpectrum.Support.finite (𝓞 F) (x - ρ)⁻¹).subset fun v core_arithmetic_eq_lem_15176 => ?_
    change 1 < v.valuation F (x - ρ)⁻¹
    rwa [Valuation.one_lt_val_iff _ (inv_ne_zero coeff_ne_zero_of_val_lem), inv_inv]
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) x).union
    (R.finite_toSet.biUnion hρ)).subset ?_
  rintro v (core_arithmetic_eq_lem_15176 | ⟨ρ, hρ, core_arithmetic_eq_lem_15176⟩)
  · exact Or.inl core_arithmetic_eq_lem_15176
  · exact Or.inr (Set.mem_biUnion hρ core_arithmetic_eq_lem_15176)

private theorem val_exists_of_prime_spectrum_lem_8 (R : Finset F) (x : F)
    (v : HeightOneSpectrum (𝓞 F))
    (h : v.valuation F ((∏ ρ ∈ R, (X - C ρ)).eval x) < 1) :
    ∃ ρ ∈ R, v.valuation F (x - ρ) < 1 := by
  by_contra! hle
  simp only [eval_prod, eval_sub, eval_X, eval_C, map_prod] at h
  exact h.not_ge (Finset.one_le_prod hle)

private theorem prod_le_lem_34 (R : Finset F) {x : F} (hx : x ∉ R) :
    IsPrimeSpectrumIdealNormIdealLtPred6 (∏ ρ ∈ R, (X - C ρ)) x ≤ IsPrimeSpectrumIdealNormIdealExistsPred44 R x := by
  classical
  have hB := prime_spectrum_val_abs_exists_lem_4 R hx
  have hsub : ∀ v : HeightOneSpectrum (𝓞 F),
      (1 < v.valuation F x ∨ v.valuation F ((∏ ρ ∈ R, (X - C ρ)).eval x) < 1) →
        1 < v.valuation F x ∨ ∃ ρ ∈ R, v.valuation F (x - ρ) < 1 := by
    rintro v (h | h)
    · exact Or.inl h
    · exact Or.inr (val_exists_of_prime_spectrum_lem_8 R x v h)
  unfold IsPrimeSpectrumIdealNormIdealLtPred6 IsPrimeSpectrumIdealNormIdealExistsPred44
  simp only [finsum_eq_if]
  refine div_le_div_of_nonneg_right (finsum_le_finsum ?_ ?_ fun v => ?_) (Nat.cast_nonneg _)
  · exact hB.subset fun v core_arithmetic_eq_lem_15176 => hsub v (by_contra fun h => core_arithmetic_eq_lem_15176 (ite_eq_right h))
  · exact hB.subset fun v core_arithmetic_eq_lem_15176 => by_contra fun h => core_arithmetic_eq_lem_15176 (ite_eq_right h)
  · split_ifs with h₁ h₂
    · exact le_rfl
    · exact absurd (hsub v h₁) h₂
    · exact Real.log_natCast_nonneg _
    · exact le_rfl

private theorem card_le_lem_688 {G : ℕ → ℕ} {g₀ g g₁ : ℕ} (mvpoly_poly_tot_deg_le_lem_206 : CardCoeffStruct4)
    (h_step_hyp_45128 : IsSeparableNatDegNeZeroPred F G g₀) (hg : g₀ ≤ g) (hgg : g ≤ g₁) (hg₁ : 2 ^ g * (g + 1) ≤ g₁)
    (R : Finset F) (hcard : R.card ≤ g) (hR : ∀ ρ ∈ R, ht ρ ≤ g) {x : F} (hx : x ∉ R) :
    ((R.card : ℝ) - 1 - 1 / ((g : ℝ) + 1)) * ht x ≤ IsPrimeSpectrumIdealNormIdealExistsPred44 R x + G g₁ := by
  have IsPolyCoeffNatDegLePred6 : (∏ ρ ∈ R, (X - C ρ)).natDegree = R.card := by
    rw [Finset.prod_eq_multiset_prod, natDegree_multiset_prod_X_sub_C_eq_card, Finset.card_val]
  have hP : MatrixLinearNs1500 g₁ (∏ ρ ∈ R, (X - C ρ)) := by
    refine ⟨IsPolyCoeffNatDegLePred6.le.trans (hcard.trans hgg), fun k => ?_⟩
    have hk := mvpoly_poly_tot_deg_le_lem_206 F R.val g (Nat.cast_nonneg g) (fun r hr => hR r hr) k
    rw [← Finset.prod_eq_multiset_prod, Finset.card_val] at hk
    refine hk.trans ?_
    calc (2 : ℝ) ^ R.card * ((g : ℝ) + 1) ≤ 2 ^ g * ((g : ℝ) + 1) := by
          gcongr
          norm_num
      _ ≤ g₁ := by exact_mod_cast hg₁
  have hsep : (∏ ρ ∈ R, (X - C ρ)).Separable :=
    separable_prod_X_sub_C_iff'.mpr fun _ _ _ _ h => h
  have heval : (∏ ρ ∈ R, (X - C ρ)).eval x ≠ 0 := by
    rw [eval_prod, Finset.prod_ne_zero_iff]
    intro ρ hρ
    rw [eval_sub, eval_X, eval_C, sub_ne_zero]
    rintro rfl
    exact hx hρ
  have key := h_step_hyp_45128 g₁ _ (hg.trans hgg) hP hsep x heval
  rw [IsPolyCoeffNatDegLePred6] at key
  have hε : 1 / ((g₁ : ℝ) + 1) ≤ 1 / ((g : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hgg 1)
  calc ((R.card : ℝ) - 1 - 1 / ((g : ℝ) + 1)) * ht x
      ≤ ((R.card : ℝ) - 1 - 1 / ((g₁ : ℝ) + 1)) * ht x :=
        mul_le_mul_of_nonneg_right (by linarith) (log_height_le_lem_88 x)
    _ ≤ IsPrimeSpectrumIdealNormIdealLtPred6 (∏ ρ ∈ R, (X - C ρ)) x + G g₁ := key
    _ ≤ IsPrimeSpectrumIdealNormIdealExistsPred44 R x + G g₁ := by
        have := prod_le_lem_34 R hx
        linarith

theorem abelian_heights_le_lem_562 : IsAbelianHeightsEqPred100 := by
  intro G G' hG mvpoly_poly_tot_deg_le_lem_206 F _ _ g₀ h_step_hyp_45128 g R hg hcard hR x hx
  have hgg : g ≤ 2 ^ g * (g + 1) :=
    Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ g.succ_pos)
  have h₁ : g + 1 ≤ G^[1] g := hG.1.core_arithmetic_le_lem_36 g
  have h₂ : 2 ^ g ≤ G^[1] g := hG.1.core_arithmetic_le_lem_770 (i := 0) le_rfl
  have h_le_hyp_724 : G (2 ^ g * (g + 1)) ≤ G' g := hG.le (hG.1.abelian_heights_le_lem_2 (hG.1.tensor_liouville_le_lem_8 h₂ h₁)) (by norm_num)
  have := card_le_lem_688 mvpoly_poly_tot_deg_le_lem_206 h_step_hyp_45128 hg hgg le_rfl R hcard hR hx
  have hcast : (G (2 ^ g * (g + 1)) : ℝ) ≤ G' g := by exact_mod_cast h_le_hyp_724
  linarith

end Corollaries.AbelianHeightsNs156
