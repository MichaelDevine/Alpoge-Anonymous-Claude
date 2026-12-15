module
public import Proofs.AbelianHeights.AbelianHeightsNs156CoreArithmeticNs3112

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs156

open ComplexConjugate Corollaries.MatrixLinearNs1572 Arithmetic2.V.EffectiveForm

private def coreArithmeticDef_498 (O z : ℂ) : ℂ := O + (conj (z - O))⁻¹

private lemma inj_eq_lem_250 (O z : ℂ) : coreArithmeticDef_498 O (coreArithmeticDef_498 O z) = z := by
  simp [coreArithmeticDef_498]

private lemma inj_eq_lem_224 (O : ℂ) : Function.Injective (coreArithmeticDef_498 O) :=
  Function.LeftInverse.injective (inj_eq_lem_250 O)

private lemma core_arithmetic_eq_lem_11556 {O z w : ℂ} (hz : z ≠ O) (hw : w ≠ O) :
    dist (coreArithmeticDef_498 O z) (coreArithmeticDef_498 O w) = dist z w / (dist z O * dist w O) := by
  have hz' : conj (z - O) ≠ 0 := (map_ne_zero _).mpr (sub_ne_zero.mpr hz)
  have hw' : conj (w - O) ≠ 0 := (map_ne_zero _).mpr (sub_ne_zero.mpr hw)
  simp only [Complex.dist_eq]
  rw [coreArithmeticDef_498, coreArithmeticDef_498, add_sub_add_left_eq_sub, inv_sub_inv hz' hw', ← map_sub, ← map_mul,
    norm_div, Complex.norm_conj, Complex.norm_conj, norm_mul, sub_sub_sub_cancel_right,
    norm_sub_rev w z]

private lemma core_arithmetic_eq_lem_13324 (O z : ℂ) :
    dist (coreArithmeticDef_498 O z) O = (dist z O)⁻¹ := by
  rw [Complex.dist_eq, Complex.dist_eq, coreArithmeticDef_498, add_sub_cancel_left, norm_inv,
    Complex.norm_conj]

private lemma norm_iff_lem_32 {O c z : ℂ} (hz : z ≠ O) :
    z ∈ Metric.sphere c ‖O - c‖ ↔ coreArithmeticDef_498 O z ∈ absDef_524 (2 * (c - O).re)
      (2 * (c - O).im) (1 + 2 * ((c - O).re * O.re + (c - O).im * O.im)) := by
  have hn : (z.re - O.re) ^ 2 + (z.im - O.im) ^ 2 ≠ 0 := by
    have := Complex.normSq_pos.mpr (sub_ne_zero.mpr hz)
    rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at this
    nlinarith
  rw [Metric.mem_sphere, Complex.dist_eq, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    Complex.sq_norm, Complex.sq_norm]
  simp only [absDef_524, Set.mem_ofPred_eq, coreArithmeticDef_498, Complex.add_re, Complex.add_im,
    Complex.inv_re, Complex.inv_im, Complex.normSq_conj, Complex.conj_re, Complex.conj_im]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  constructor
  · intro h
    field_simp
    linear_combination -h
  · intro h
    field_simp at h
    linear_combination -h

private lemma core_arithmetic_prop_lem_1592 {a b c : ℕ} {O z w : ℂ} (hzw : AbelianHeightsFieldNs a z w)
    (hz : AbelianHeightsFieldNs b z O) (hw : AbelianHeightsFieldNs c w O) (h_mem_hyp_2126 : z ≠ O) (h_ideal_mem_hyp_32 : w ≠ O) :
    AbelianHeightsFieldNs (a * (b * c)) (coreArithmeticDef_498 O z) (coreArithmeticDef_498 O w) := by
  obtain ⟨t, ht, hzw⟩ := hzw
  obtain ⟨s, hs, hz⟩ := hz
  obtain ⟨s', hs', hw⟩ := hw
  refine ⟨t / (s * s'), ht.core_arithmetic_eq_lem_300 (hs.mul hs'), ?_⟩
  rw [core_arithmetic_eq_lem_11556 h_mem_hyp_2126 h_ideal_mem_hyp_32, hzw, hz, hw]
  push_cast
  rfl

private lemma core_arithmetic_prop_lem_3520 {a b c : ℕ} {O z w : ℂ}
    (hzw : AbelianHeightsFieldNs a (coreArithmeticDef_498 O z) (coreArithmeticDef_498 O w)) (hz : AbelianHeightsFieldNs b z O)
    (hw : AbelianHeightsFieldNs c w O) (h_mem_hyp_2126 : z ≠ O) (h_ideal_mem_hyp_32 : w ≠ O) : AbelianHeightsFieldNs (a * b * c) z w := by
  obtain ⟨t, ht, hzw⟩ := hzw
  obtain ⟨s, hs, hz⟩ := hz
  obtain ⟨s', hs', hw⟩ := hw
  refine ⟨t * s * s', (ht.mul hs).mul hs', ?_⟩
  have hz₀ : dist z O ≠ 0 := dist_ne_zero.mpr h_mem_hyp_2126
  have hw₀ : dist w O ≠ 0 := dist_ne_zero.mpr h_ideal_mem_hyp_32
  rw [core_arithmetic_eq_lem_11556 h_mem_hyp_2126 h_ideal_mem_hyp_32] at hzw
  push_cast
  rw [← hzw, ← hz, ← hw]
  field_simp

private lemma core_arithmetic_prop_lem_262 {a : ℕ} {O z : ℂ} (h : AbelianHeightsFieldNs a z O) :
    AbelianHeightsFieldNs a (coreArithmeticDef_498 O z) O := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨t⁻¹, ht.core_arithmetic_eq_lem_90, by rw [core_arithmetic_eq_lem_13324, h, Rat.cast_inv]⟩

theorem core_arithmetic_eq_lem_7660 : IsAbelianHeightsEqPred242 := by
  intro G G' hGG' hT hL g S hS c r hr u w hu hw h_step_hyp_60128 hwu z ⟨h_step_hyp_3496, deriv_card_coeff_prop_lem⟩ i
  have hG := hGG'.1
  set O := u 2
  have h_step_hyp_34482 : O ∈ S := (hu.2.1 2).1
  have h_step_hyp_61662 : O ∈ Metric.sphere c r := (hu.2.1 2).2
  obtain rfl : r = ‖O - c‖ := by rw [Metric.mem_sphere, Complex.dist_eq] at h_step_hyp_61662; exact h_step_hyp_61662.symm
  have h_le_hyp_13138 : g ≤ G' g := hGG'.le (hG.core_arithmetic_le_lem_262 0 g) (by norm_num)
  by_cases h_mem_hyp_2126 : z = O
  · rw [h_mem_hyp_2126]
    exact (hu.2.2 2 i).mono h_le_hyp_13138
  have core_arithmetic_eq_lem_15176 : c - O ≠ 0 := fun h => by
    rw [sub_eq_zero] at h
    rw [h, sub_self, norm_zero] at hr
    exact lt_irrefl 0 hr
  have hab : 2 * (c - O).re ≠ 0 ∨ 2 * (c - O).im ≠ 0 := by
    by_contra h
    push Not at h
    exact core_arithmetic_eq_lem_15176 (Complex.ext (by simpa using h.1) (by simpa using h.2))
  have hS' : IsNormExistsPred32 (coreArithmeticDef_498 O '' (S \ {O})) := by
    rintro _ ⟨z, ⟨h_step_hyp_3496, h_mem_hyp_2126⟩, rfl⟩ _ ⟨w, ⟨h_step_hyp_60128, h_ideal_mem_hyp_32⟩, rfl⟩
    obtain ⟨q, hq⟩ := hS z h_step_hyp_3496 w h_step_hyp_60128
    obtain ⟨q₁, hq₁⟩ := hS z h_step_hyp_3496 O h_step_hyp_34482
    obtain ⟨q₂, hq₂⟩ := hS w h_step_hyp_60128 O h_step_hyp_34482
    refine ⟨q / (q₁ * q₂), ?_⟩
    rw [← Complex.dist_eq, core_arithmetic_eq_lem_11556 h_mem_hyp_2126 h_ideal_mem_hyp_32, Complex.dist_eq, Complex.dist_eq,
      Complex.dist_eq, hq, hq₁, hq₂]
    push_cast
    rfl
  have coeff_ne_zero_of_val_lem (j : Fin 2) : u j.castSucc ≠ O := fun h => Fin.castSucc_ne_last j (hu.1 h)
  have h_ideal_mem_hyp_32 (j : Fin 5) : w j ≠ O := fun h => (h_step_hyp_60128 j).2 (h ▸ h_step_hyp_61662)
  set k := g * (g * g)
  set u' : Fin 2 → ℂ := fun j => coreArithmeticDef_498 O (u j.castSucc)
  have hbase : CombinatoricsGraphNs176 k (coreArithmeticDef_498 O '' (S \ {O}) ∩ absDef_524 (2 * (c - O).re)
      (2 * (c - O).im) (1 + 2 * ((c - O).re * O.re + (c - O).im * O.im))) u' := by
    refine ⟨(inj_eq_lem_224 O).comp (hu.1.comp (Fin.castSucc_injective 2)), fun j =>
      ⟨⟨_, ⟨(hu.2.1 _).1, coeff_ne_zero_of_val_lem j⟩, rfl⟩,
        (norm_iff_lem_32 (coeff_ne_zero_of_val_lem j)).1 (hu.2.1 _).2⟩, fun j j' => ?_⟩
    exact core_arithmetic_prop_lem_1592 (hu.2.2 _ _) (hu.2.2 _ 2) (hu.2.2 _ 2) (coeff_ne_zero_of_val_lem j) (coeff_ne_zero_of_val_lem j')
  have hb := hL k _ hS' _ _ _ hab u' (coreArithmeticDef_498 O ∘ w) hbase
    ((inj_eq_lem_224 O).comp hw)
    (fun j => ⟨⟨w j, ⟨(h_step_hyp_60128 j).1, h_ideal_mem_hyp_32 j⟩, rfl⟩,
      fun h => (h_step_hyp_60128 j).2 ((norm_iff_lem_32 (h_ideal_mem_hyp_32 j)).2 h)⟩)
    (by
      rintro _ ⟨j, rfl⟩ j'
      exact core_arithmetic_prop_lem_1592 (hwu _ ⟨j, rfl⟩ _) (hwu _ ⟨j, rfl⟩ 2) (hu.2.2 _ 2) (h_ideal_mem_hyp_32 j)
        (coeff_ne_zero_of_val_lem j'))
  have hzb := hb (coreArithmeticDef_498 O z)
    ⟨⟨z, ⟨h_step_hyp_3496, h_mem_hyp_2126⟩, rfl⟩, (norm_iff_lem_32 h_mem_hyp_2126).1 deriv_card_coeff_prop_lem⟩
  set m := G k + k + g
  have h_exists_hyp_110 (j : Fin 2) : AbelianHeightsFieldNs m O (u' j) :=
    (core_arithmetic_prop_lem_262 (hu.2.2 _ 2)).symm.mono (by omega)
  obtain ⟨q, hq⟩ := hS z h_step_hyp_3496 O h_step_hyp_34482
  have h_mem_hyp_1124 : AbelianHeightsFieldNs (G m) z O := by
    have := hT m (u' 0) (u' 1) (coreArithmeticDef_498 O z) O ((hbase.1.ne (by decide)))
      ((hbase.2.2 0 1).mono (by omega)) ((hzb 0).mono (by omega)) ((hzb 1).mono (by omega))
      (h_exists_hyp_110 0) (h_exists_hyp_110 1)
      ⟨q⁻¹, by rw [core_arithmetic_eq_lem_13324, Complex.dist_eq, hq, Rat.cast_inv]⟩
    simpa only [inj_eq_lem_250] using core_arithmetic_prop_lem_262 this
  have hk : k ≤ G^[2] g := hG.tensor_liouville_le_lem_8 (hG.core_arithmetic_le_lem_262 1 g)
    (hG.tensor_liouville_le_lem_8 (hG.core_arithmetic_le_lem_262 0 g) (hG.core_arithmetic_le_lem_262 0 g))
  have h_le_hyp_774 : G k ≤ G^[3] g := hG.abelian_heights_le_lem_2 hk
  have hm : m ≤ G^[5] g :=
    hG.log_le_lem_14 (hG.log_le_lem_14 h_le_hyp_774 (hG.up hk (by norm_num))) (hG.core_arithmetic_le_lem_262 4 g)
  have h_measurable_hyp_90 : G m ≤ G^[6] g := hG.abelian_heights_le_lem_2 hm
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact h_mem_hyp_1124.mono (hGG'.le h_measurable_hyp_90 (by norm_num))
  · refine (core_arithmetic_prop_lem_3520 (hzb j) h_mem_hyp_1124 (hu.2.2 _ 2) h_mem_hyp_2126 (coeff_ne_zero_of_val_lem j)).mono
      (hGG'.le (i := 8) ?_ (by norm_num))
    exact hG.tensor_liouville_le_lem_8 (hG.tensor_liouville_le_lem_8 (hG.up h_le_hyp_774 (by norm_num)) h_measurable_hyp_90) (hG.core_arithmetic_le_lem_262 7 g)

end Corollaries.AbelianHeightsNs156
