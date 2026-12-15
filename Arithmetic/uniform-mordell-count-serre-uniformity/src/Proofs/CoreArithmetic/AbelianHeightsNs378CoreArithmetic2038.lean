module
public import Proofs.TensorLiouville.AbelianHeightsNs378NcardExistsPred30

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs378

private def coreArithmeticDef_2038 (O z : ℂ) : ℂ := (z - O)⁻¹

private lemma inj_eq_zero_lem_24 (O : ℂ) : coreArithmeticDef_2038 O O = 0 := by
  simp [coreArithmeticDef_2038]

private lemma inj_norm_ne_lem (O : ℂ) : Function.Injective (coreArithmeticDef_2038 O) := by
  intro z w h
  simpa [coreArithmeticDef_2038] using h

private lemma norm_eq_lem_80 {O z w : ℂ} (hz : z ≠ O) (hw : w ≠ O) :
    ‖coreArithmeticDef_2038 O z - coreArithmeticDef_2038 O w‖ = ‖z - w‖ / (‖z - O‖ * ‖w - O‖) := by
  rw [coreArithmeticDef_2038, coreArithmeticDef_2038, inv_sub_inv (sub_ne_zero.mpr hz) (sub_ne_zero.mpr hw),
    norm_div, norm_mul, sub_sub_sub_cancel_right, norm_sub_rev w z]

private lemma core_arithmetic_prop_of_norm_lem_4 {O : ℂ} {S : Set ℂ}
    (hS : IsNormExistsPred32 S) (hO : O ∈ S) :
    IsNormExistsPred32 (coreArithmeticDef_2038 O '' S) := by
  rintro _ ⟨z, h_step_hyp_3496, rfl⟩ _ ⟨w, h_step_hyp_60128, rfl⟩
  obtain ⟨q, hq⟩ := hS z h_step_hyp_3496 w h_step_hyp_60128
  obtain ⟨q₁, hq₁⟩ := hS z h_step_hyp_3496 O hO
  obtain ⟨q₂, hq₂⟩ := hS w h_step_hyp_60128 O hO
  rcases eq_or_ne z O with rfl | h_mem_hyp_2126
  · refine ⟨q₂⁻¹, ?_⟩
    rw [inj_eq_zero_lem_24, zero_sub, norm_neg, coreArithmeticDef_2038, norm_inv, hq₂, Rat.cast_inv]
  rcases eq_or_ne w O with rfl | h_ideal_mem_hyp_32
  · refine ⟨q₁⁻¹, ?_⟩
    rw [inj_eq_zero_lem_24, sub_zero, coreArithmeticDef_2038, norm_inv, hq₁, Rat.cast_inv]
  refine ⟨q / (q₁ * q₂), ?_⟩
  rw [norm_eq_lem_80 h_mem_hyp_2126 h_ideal_mem_hyp_32, hq, hq₁, hq₂, Rat.cast_div, Rat.cast_mul]

private lemma norm_iff_lem_22 {w d : ℂ} (hw : w ≠ 0) :
    ‖w - d‖ = ‖d‖ ↔ (d * w⁻¹).re = 1 / 2 := by
  have hn : w.re * w.re + w.im * w.im ≠ 0 := by
    have h := Complex.normSq_eq_zero.not.mpr hw
    rwa [Complex.normSq_apply] at h
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply, Complex.mul_re, Complex.inv_re, Complex.inv_im,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    show d.re * (w.re / (w.re * w.re + w.im * w.im)) - d.im * (-w.im / (w.re * w.re + w.im * w.im))
      = (d.re * w.re + d.im * w.im) / (w.re * w.re + w.im * w.im) by ring, div_eq_iff hn]
  constructor <;> intro h <;> linarith

private lemma core_arithmetic_prop_lem_2526 {d : ℂ} {A : Set ℂ} (hd : d ≠ 0)
    (hA : ∀ u ∈ A, (d * u).re = 1 / 2) : Collinear ℝ A := by
  have hn : d.re * d.re + d.im * d.im ≠ 0 := by
    have h := Complex.normSq_eq_zero.not.mpr hd
    rwa [Complex.normSq_apply] at h
  have hn' : d.re ^ 2 + d.im ^ 2 ≠ 0 := by rwa [sq, sq]
  refine (collinear_iff_exists_forall_eq_smul_vadd A).2
    ⟨⟨d.re / (2 * (d.re * d.re + d.im * d.im)), -d.im / (2 * (d.re * d.re + d.im * d.im))⟩,
      ⟨d.im, d.re⟩, fun u hu => ⟨(d.re * u.im + d.im * u.re) / (d.re * d.re + d.im * d.im), ?_⟩⟩
  have h := hA u hu
  rw [Complex.mul_re] at h
  rw [vadd_eq_add, Complex.real_smul]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    field_simp
    linear_combination (2 * d.re) * h
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    field_simp
    linear_combination (-(2 * d.im)) * h

private lemma core_arithmetic_mem_lem_712 {d u₁ tensorLiouvilleDef_56 : ℂ} {A : Set ℂ} (hA : Collinear ℝ A)
    (h₁ : u₁ ∈ A) (h₂ : tensorLiouvilleDef_56 ∈ A) (coeff_ne_zero_of_val_lem : u₁ ≠ tensorLiouvilleDef_56) (hu₁ : (d * u₁).re = 1 / 2)
    (hu₂ : (d * tensorLiouvilleDef_56).re = 1 / 2) : ∀ u ∈ A, (d * u).re = 1 / 2 := by
  intro u hu
  obtain ⟨r, rfl⟩ :=
    mem_affineSpan_pair_iff_exists_lineMap_eq.1 (hA.mem_affineSpan_of_mem_of_ne h₁ h₂ hu coeff_ne_zero_of_val_lem)
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Complex.real_smul, mul_add,
    mul_left_comm, Complex.add_re, Complex.re_ofReal_mul, mul_sub, Complex.sub_re, hu₁, hu₂]
  ring

theorem core_arithmetic_eq_lem_8732 : IsTensorLiouvilleEqPred20 := by
  intro B hL S T hS hTS hB ⟨c, ρ, hc⟩
  obtain ⟨O, h_prod_mem_hyp_44⟩ := Set.nonempty_of_encard_ne_zero (pos_of_gt hB).ne'
  have h_step_hyp_34482 := hTS h_prod_mem_hyp_44
  have hρ : ρ = ‖O - c‖ := by rw [← hc O h_prod_mem_hyp_44, dist_eq_norm]
  have hd : c - O ≠ 0 := by
    intro h
    have hsub : T ⊆ {O} := fun z hz => by
      have h' := hc z hz
      rw [hρ, sub_eq_zero.mp h, sub_self, norm_zero, dist_eq_zero] at h'
      exact h'
    have h' := hB.trans_le ((Set.encard_le_encard hsub).trans_eq (Set.encard_singleton O))
    exact absurd (Nat.cast_lt.mp (h'.trans_eq Nat.cast_one.symm)) (by omega)
  have h_step_hyp_41202 : ∀ z ∈ T, z ≠ O → ((c - O) * coreArithmeticDef_2038 O z).re = 1 / 2 := fun z hz h_mem_hyp_2126 => by
    refine (norm_iff_lem_22 (sub_ne_zero.mpr h_mem_hyp_2126)).1 ?_
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm, hc z hz, hρ, norm_sub_rev]
  have hcard : ((B + 6 : ℕ) : ℕ∞) < (coreArithmeticDef_2038 O '' (T \ {O})).encard := by
    rw [(inj_norm_ne_lem O).encard_image]
    refine lt_of_not_ge fun h => hB.not_ge ?_
    rw [← Set.encard_sdiff_singleton_add_one h_prod_mem_hyp_44]
    calc (T \ {O}).encard + 1 ≤ ((B + 6 : ℕ) : ℕ∞) + 1 := by gcongr
      _ = ((B + 7 : ℕ) : ℕ∞) := by push_cast; ring
  obtain ⟨T'', h_step_hyp_53280, h_step_hyp_50298, hT''⟩ := hL _ _ (core_arithmetic_prop_of_norm_lem_4 hS h_step_hyp_34482)
    (Set.image_mono fun z hz => hTS hz.1) (lt_of_le_of_lt (by gcongr; omega) hcard)
    (core_arithmetic_prop_lem_2526 hd (by rintro _ ⟨z, ⟨h_eq_hyp_6356, h_mem_hyp_2126⟩, rfl⟩; exact h_step_hyp_41202 z h_eq_hyp_6356 h_mem_hyp_2126))
  have h_step_hyp_35970 : 1 < (coreArithmeticDef_2038 O '' (T \ {O}) ∩ T'').encard := by
    refine lt_of_not_ge fun h => hcard.not_ge ?_
    calc (coreArithmeticDef_2038 O '' (T \ {O})).encard
        ≤ (coreArithmeticDef_2038 O '' (T \ {O}) ∩ T'' ∪ (coreArithmeticDef_2038 O '' S \ T'')).encard := by
          refine Set.encard_le_encard fun u hu => ?_
          by_cases h_step_hyp_4510 : u ∈ T''
          · exact Or.inl ⟨hu, h_step_hyp_4510⟩
          · exact Or.inr ⟨Set.image_mono (fun z hz => hTS hz.1) hu, h_step_hyp_4510⟩
      _ ≤ 1 + 4 := (Set.encard_union_le _ _).trans (add_le_add h h_step_hyp_50298)
      _ ≤ ((B + 6 : ℕ) : ℕ∞) := by norm_cast; omega
  obtain ⟨u₁, tensorLiouvilleDef_56, ⟨⟨z₁, ⟨h_step_hyp_60418, h_step_hyp_21202⟩, rfl⟩, hu₁⟩, ⟨⟨z₂, ⟨h_step_hyp_41824, h_step_hyp_18648⟩, rfl⟩, hu₂⟩, coeff_ne_zero_of_val_lem⟩ :=
    Set.one_lt_encard_iff.1 h_step_hyp_35970
  have h_step_hyp_45128 := core_arithmetic_mem_lem_712 hT'' hu₁ hu₂ coeff_ne_zero_of_val_lem (h_step_hyp_41202 z₁ h_step_hyp_60418 h_step_hyp_21202) (h_step_hyp_41202 z₂ h_step_hyp_41824 h_step_hyp_18648)
  have witt_subspace_eq_zero_lem_174 : (0 : ℂ) ∉ T'' := fun h => by simpa using h_step_hyp_45128 0 h
  refine ⟨{z ∈ S | dist z c = ρ}, fun z hz => hz.1, ?_, ⟨c, ρ, fun z hz => hz.2⟩⟩
  have hsub : insert 0 (coreArithmeticDef_2038 O '' (S \ {z ∈ S | dist z c = ρ})) ⊆
      coreArithmeticDef_2038 O '' S \ T'' := by
    rintro _ (rfl | ⟨z, ⟨h_step_hyp_3496, hz⟩, rfl⟩)
    · exact ⟨⟨O, h_step_hyp_34482, inj_eq_zero_lem_24 O⟩, witt_subspace_eq_zero_lem_174⟩
    refine ⟨⟨z, h_step_hyp_3496, rfl⟩, fun h => hz ⟨h_step_hyp_3496, ?_⟩⟩
    have h_mem_hyp_2126 : z ≠ O := by
      rintro rfl
      exact witt_subspace_eq_zero_lem_174 (inj_eq_zero_lem_24 z ▸ h)
    have h' := (norm_iff_lem_22 (sub_ne_zero.mpr h_mem_hyp_2126)).2 (h_step_hyp_45128 _ h)
    rw [sub_sub_sub_cancel_right] at h'
    rw [dist_eq_norm, h', hρ, norm_sub_rev]
  have hnot : (0 : ℂ) ∉ coreArithmeticDef_2038 O '' (S \ {z ∈ S | dist z c = ρ}) := by
    rintro ⟨z, ⟨h_step_hyp_3496, hz⟩, h⟩
    rw [← inj_eq_zero_lem_24 O] at h
    exact hz ⟨h_step_hyp_3496, inj_norm_ne_lem O h ▸ hc O h_prod_mem_hyp_44⟩
  have h := (Set.encard_le_encard hsub).trans h_step_hyp_50298
  rw [Set.encard_insert_of_notMem hnot, (inj_norm_ne_lem O).encard_image] at h
  exact (ENat.add_le_add_iff_right ENat.one_ne_top).1 (h.trans_eq (by norm_num))

end Corollaries.AbelianHeightsNs378
