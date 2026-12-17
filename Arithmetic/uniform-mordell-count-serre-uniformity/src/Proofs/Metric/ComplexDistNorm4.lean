module
public import Proofs.Euclidean.ComplexEuclidean

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs4487

private def complexDef_443 (O z : ℂ) : ℂ := (z - O)⁻¹

private lemma eq_zero_of_complex_lem_106 (O : ℂ) : complexDef_443 O O = 0 := by
  simp [complexDef_443]

private lemma injective_of_complex_lem_3 (O : ℂ) : Function.Injective (complexDef_443 O) := by
  intro z w h
  simpa [complexDef_443] using h

private lemma norm_eq_of_complex_lem_12 {O z w : ℂ} (hz : z ≠ O) (hw : w ≠ O) :
    ‖complexDef_443 O z - complexDef_443 O w‖ = ‖z - w‖ / (‖z - O‖ * ‖w - O‖) := by
  rw [complexDef_443, complexDef_443, inv_sub_inv (sub_ne_zero.mpr hz) (sub_ne_zero.mpr hw),
    norm_div, norm_mul, sub_sub_sub_cancel_right, norm_sub_rev w z]

private lemma of_complex_lem_73 {O : ℂ} {S : Set ℂ}
    (hS : complexNormDef_10 S) (hO : O ∈ S) :
    complexNormDef_10 (complexDef_443 O '' S) := by
  rintro _ ⟨z, h_step_3067, rfl⟩ _ ⟨w, h_step_53232, rfl⟩
  obtain ⟨q, hq⟩ := hS z h_step_3067 w h_step_53232
  obtain ⟨q₁, hq₁⟩ := hS z h_step_3067 O hO
  obtain ⟨q₂, hq₂⟩ := hS w h_step_53232 O hO
  rcases eq_or_ne z O with rfl | h_step_27609
  · refine ⟨q₂⁻¹, ?_⟩
    rw [eq_zero_of_complex_lem_106, zero_sub, norm_neg, complexDef_443, norm_inv, hq₂, Rat.cast_inv]
  rcases eq_or_ne w O with rfl | h_step_18087
  · refine ⟨q₁⁻¹, ?_⟩
    rw [eq_zero_of_complex_lem_106, sub_zero, complexDef_443, norm_inv, hq₁, Rat.cast_inv]
  refine ⟨q / (q₁ * q₂), ?_⟩
  rw [norm_eq_of_complex_lem_12 h_step_27609 h_step_18087, hq, hq₁, hq₂, Rat.cast_div, Rat.cast_mul]

private lemma norm_iff_of_complex_lem_2 {w d : ℂ} (hw : w ≠ 0) :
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

private lemma of_complex_lem_597 {d : ℂ} {A : Set ℂ} (hd : d ≠ 0)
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

private lemma eq_of_complex_lem_592 {d u₁ aux_sym_2424 : ℂ} {A : Set ℂ} (hA : Collinear ℝ A)
    (h₁ : u₁ ∈ A) (h₂ : aux_sym_2424 ∈ A) (aux_sym_8036 : u₁ ≠ aux_sym_2424) (hu₁ : (d * u₁).re = 1 / 2)
    (hu₂ : (d * aux_sym_2424).re = 1 / 2) : ∀ u ∈ A, (d * u).re = 1 / 2 := by
  intro u hu
  obtain ⟨r, rfl⟩ :=
    mem_affineSpan_pair_iff_exists_lineMap_eq.1 (hA.mem_affineSpan_of_mem_of_ne h₁ h₂ hu aux_sym_8036)
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Complex.real_smul, mul_add,
    mul_left_comm, Complex.add_re, Complex.re_ofReal_mul, mul_sub, Complex.sub_re, hu₁, hu₂]
  ring

theorem aux_lem_11338 : auxDef_1648 := by
  intro B hL S T hS hTS hB ⟨c, ρ, hc⟩
  obtain ⟨O, h_step_50906⟩ := Set.nonempty_of_encard_ne_zero (pos_of_gt hB).ne'
  have h_step_30401 := hTS h_step_50906
  have hρ : ρ = ‖O - c‖ := by rw [← hc O h_step_50906, dist_eq_norm]
  have hd : c - O ≠ 0 := by
    intro h
    have hsub : T ⊆ {O} := fun z hz => by
      have h' := hc z hz
      rw [hρ, sub_eq_zero.mp h, sub_self, norm_zero, dist_eq_zero] at h'
      exact h'
    have h' := hB.trans_le ((Set.encard_le_encard hsub).trans_eq (Set.encard_singleton O))
    exact absurd (Nat.cast_lt.mp (h'.trans_eq Nat.cast_one.symm)) (by omega)
  have h_step_36366 : ∀ z ∈ T, z ≠ O → ((c - O) * complexDef_443 O z).re = 1 / 2 := fun z hz h_step_27609 => by
    refine (norm_iff_of_complex_lem_2 (sub_ne_zero.mpr h_step_27609)).1 ?_
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm, hc z hz, hρ, norm_sub_rev]
  have hcard : ((B + 6 : ℕ) : ℕ∞) < (complexDef_443 O '' (T \ {O})).encard := by
    rw [(injective_of_complex_lem_3 O).encard_image]
    refine lt_of_not_ge fun h => hB.not_ge ?_
    rw [← Set.encard_sdiff_singleton_add_one h_step_50906]
    calc (T \ {O}).encard + 1 ≤ ((B + 6 : ℕ) : ℕ∞) + 1 := by gcongr
      _ = ((B + 7 : ℕ) : ℕ∞) := by push_cast; ring
  obtain ⟨T'', h_step_47178, h_step_44526, hT''⟩ := hL _ _ (of_complex_lem_73 hS h_step_30401)
    (Set.image_mono fun z hz => hTS hz.1) (lt_of_le_of_lt (by gcongr; omega) hcard)
    (of_complex_lem_597 hd (by rintro _ ⟨z, ⟨h_step_36618, h_step_27609⟩, rfl⟩; exact h_step_36366 z h_step_36618 h_step_27609))
  have h_step_31735 : 1 < (complexDef_443 O '' (T \ {O}) ∩ T'').encard := by
    refine lt_of_not_ge fun h => hcard.not_ge ?_
    calc (complexDef_443 O '' (T \ {O})).encard
        ≤ (complexDef_443 O '' (T \ {O}) ∩ T'' ∪ (complexDef_443 O '' S \ T'')).encard := by
          refine Set.encard_le_encard fun u hu => ?_
          by_cases h_step_3958 : u ∈ T''
          · exact Or.inl ⟨hu, h_step_3958⟩
          · exact Or.inr ⟨Set.image_mono (fun z hz => hTS hz.1) hu, h_step_3958⟩
      _ ≤ 1 + 4 := (Set.encard_union_le _ _).trans (add_le_add h h_step_44526)
      _ ≤ ((B + 6 : ℕ) : ℕ∞) := by norm_cast; omega
  obtain ⟨u₁, aux_sym_2424, ⟨⟨z₁, ⟨h_step_53472, h_step_18749⟩, rfl⟩, hu₁⟩, ⟨⟨z₂, ⟨h_step_36908, h_step_16475⟩, rfl⟩, hu₂⟩, aux_sym_8036⟩ :=
    Set.one_lt_encard_iff.1 h_step_31735
  have h_step_39849 := eq_of_complex_lem_592 hT'' hu₁ hu₂ aux_sym_8036 (h_step_36366 z₁ h_step_53472 h_step_18749) (h_step_36366 z₂ h_step_36908 h_step_16475)
  have aux_sym_6647 : (0 : ℂ) ∉ T'' := fun h => by simpa using h_step_39849 0 h
  refine ⟨{z ∈ S | dist z c = ρ}, fun z hz => hz.1, ?_, ⟨c, ρ, fun z hz => hz.2⟩⟩
  have hsub : insert 0 (complexDef_443 O '' (S \ {z ∈ S | dist z c = ρ})) ⊆
      complexDef_443 O '' S \ T'' := by
    rintro _ (rfl | ⟨z, ⟨h_step_3067, hz⟩, rfl⟩)
    · exact ⟨⟨O, h_step_30401, eq_zero_of_complex_lem_106 O⟩, aux_sym_6647⟩
    refine ⟨⟨z, h_step_3067, rfl⟩, fun h => hz ⟨h_step_3067, ?_⟩⟩
    have h_step_27609 : z ≠ O := by
      rintro rfl
      exact aux_sym_6647 (eq_zero_of_complex_lem_106 z ▸ h)
    have h' := (norm_iff_of_complex_lem_2 (sub_ne_zero.mpr h_step_27609)).2 (h_step_39849 _ h)
    rw [sub_sub_sub_cancel_right] at h'
    rw [dist_eq_norm, h', hρ, norm_sub_rev]
  have hnot : (0 : ℂ) ∉ complexDef_443 O '' (S \ {z ∈ S | dist z c = ρ}) := by
    rintro ⟨z, ⟨h_step_3067, hz⟩, h⟩
    rw [← eq_zero_of_complex_lem_106 O] at h
    exact hz ⟨h_step_3067, injective_of_complex_lem_3 O h ▸ hc O h_step_50906⟩
  have h := (Set.encard_le_encard hsub).trans h_step_44526
  rw [Set.encard_insert_of_notMem hnot, (injective_of_complex_lem_3 O).encard_image] at h
  exact (ENat.add_le_add_iff_right ENat.one_ne_top).1 (h.trans_eq (by norm_num))

end AuxNs3019.AuxNs4487
