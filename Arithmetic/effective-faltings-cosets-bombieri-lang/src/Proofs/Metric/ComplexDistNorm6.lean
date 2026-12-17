module
public import Proofs.NumberField.NumberFieldPolyRingHom11

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs1893

open ComplexConjugate AuxNs3019.AuxNs3904 aux_sym_5167.V.aux_sym_7037

private def complexDef_109 (O z : ℂ) : ℂ := O + (conj (z - O))⁻¹

private lemma eq_of_complex_lem_460 (O z : ℂ) : complexDef_109 O (complexDef_109 O z) = z := by
  simp [complexDef_109]

private lemma injective_of_complex_lem_7 (O : ℂ) : Function.Injective (complexDef_109 O) :=
  Function.LeftInverse.injective (eq_of_complex_lem_460 O)

private lemma dist_eq_of_complex_lem_3 {O z w : ℂ} (hz : z ≠ O) (hw : w ≠ O) :
    dist (complexDef_109 O z) (complexDef_109 O w) = dist z w / (dist z O * dist w O) := by
  have hz' : conj (z - O) ≠ 0 := (map_ne_zero _).mpr (sub_ne_zero.mpr hz)
  have hw' : conj (w - O) ≠ 0 := (map_ne_zero _).mpr (sub_ne_zero.mpr hw)
  simp only [Complex.dist_eq]
  rw [complexDef_109, complexDef_109, add_sub_add_left_eq_sub, inv_sub_inv hz' hw', ← map_sub, ← map_mul,
    norm_div, Complex.norm_conj, Complex.norm_conj, norm_mul, sub_sub_sub_cancel_right,
    norm_sub_rev w z]

private lemma dist_eq_of_complex_lem_4 (O z : ℂ) :
    dist (complexDef_109 O z) O = (dist z O)⁻¹ := by
  rw [Complex.dist_eq, Complex.dist_eq, complexDef_109, add_sub_cancel_left, norm_inv,
    Complex.norm_conj]

private lemma dist_norm_iff_of_complex_lem {O c z : ℂ} (hz : z ≠ O) :
    z ∈ Metric.sphere c ‖O - c‖ ↔ complexDef_109 O z ∈ aux_sym_9995 (2 * (c - O).re)
      (2 * (c - O).im) (1 + 2 * ((c - O).re * O.re + (c - O).im * O.im)) := by
  have hn : (z.re - O.re) ^ 2 + (z.im - O.im) ^ 2 ≠ 0 := by
    have := Complex.normSq_pos.mpr (sub_ne_zero.mpr hz)
    rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at this
    nlinarith
  rw [Metric.mem_sphere, Complex.dist_eq, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    Complex.sq_norm, Complex.sq_norm]
  simp only [aux_sym_9995, Set.mem_ofPred_eq, complexDef_109, Complex.add_re, Complex.add_im,
    Complex.inv_re, Complex.inv_im, Complex.normSq_conj, Complex.conj_re, Complex.conj_im]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  constructor
  · intro h
    field_simp
    linear_combination -h
  · intro h
    field_simp at h
    linear_combination -h

private lemma of_complex_lem_369 {a b c : ℕ} {O z w : ℂ} (hzw : AuxNs654 a z w)
    (hz : AuxNs654 b z O) (hw : AuxNs654 c w O) (h_step_27609 : z ≠ O) (h_step_18087 : w ≠ O) :
    AuxNs654 (a * (b * c)) (complexDef_109 O z) (complexDef_109 O w) := by
  obtain ⟨t, ht, hzw⟩ := hzw
  obtain ⟨s, hs, hz⟩ := hz
  obtain ⟨s', hs', hw⟩ := hw
  refine ⟨t / (s * s'), ht.aux_decl_448 (hs.mul hs'), ?_⟩
  rw [dist_eq_of_complex_lem_3 h_step_27609 h_step_18087, hzw, hz, hw]
  push_cast
  rfl

private lemma of_complex_lem_859 {a b c : ℕ} {O z w : ℂ}
    (hzw : AuxNs654 a (complexDef_109 O z) (complexDef_109 O w)) (hz : AuxNs654 b z O)
    (hw : AuxNs654 c w O) (h_step_27609 : z ≠ O) (h_step_18087 : w ≠ O) : AuxNs654 (a * b * c) z w := by
  obtain ⟨t, ht, hzw⟩ := hzw
  obtain ⟨s, hs, hz⟩ := hz
  obtain ⟨s', hs', hw⟩ := hw
  refine ⟨t * s * s', (ht.mul hs).mul hs', ?_⟩
  have hz₀ : dist z O ≠ 0 := dist_ne_zero.mpr h_step_27609
  have hw₀ : dist w O ≠ 0 := dist_ne_zero.mpr h_step_18087
  rw [dist_eq_of_complex_lem_3 h_step_27609 h_step_18087] at hzw
  push_cast
  rw [← hzw, ← hz, ← hw]
  field_simp

private lemma of_complex_lem_43 {a : ℕ} {O z : ℂ} (h : AuxNs654 a z O) :
    AuxNs654 a (complexDef_109 O z) O := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨t⁻¹, ht.aux_decl_130, by rw [dist_eq_of_complex_lem_4, h, Rat.cast_inv]⟩

theorem aux_lem_9863 : auxDef_3125 := by
  intro G G' hGG' hT hL g S hS c r hr u w hu hw h_step_53232 hwu z ⟨h_step_3067, aux_sym_1439⟩ i
  have hG := hGG'.1
  set O := u 2
  have h_step_30401 : O ∈ S := (hu.2.1 2).1
  have h_step_54569 : O ∈ Metric.sphere c r := (hu.2.1 2).2
  obtain rfl : r = ‖O - c‖ := by rw [Metric.mem_sphere, Complex.dist_eq] at h_step_54569; exact h_step_54569.symm
  have h_step_47354 : g ≤ G' g := hGG'.le (hG.aux_sym_582 0 g) (by norm_num)
  by_cases h_step_27609 : z = O
  · rw [h_step_27609]
    exact (hu.2.2 2 i).mono h_step_47354
  have aux_sym_6589 : c - O ≠ 0 := fun h => by
    rw [sub_eq_zero] at h
    rw [h, sub_self, norm_zero] at hr
    exact lt_irrefl 0 hr
  have hab : 2 * (c - O).re ≠ 0 ∨ 2 * (c - O).im ≠ 0 := by
    by_contra h
    push Not at h
    exact aux_sym_6589 (Complex.ext (by simpa using h.1) (by simpa using h.2))
  have hS' : complexNormDef_10 (complexDef_109 O '' (S \ {O})) := by
    rintro _ ⟨z, ⟨h_step_3067, h_step_27609⟩, rfl⟩ _ ⟨w, ⟨h_step_53232, h_step_18087⟩, rfl⟩
    obtain ⟨q, hq⟩ := hS z h_step_3067 w h_step_53232
    obtain ⟨q₁, hq₁⟩ := hS z h_step_3067 O h_step_30401
    obtain ⟨q₂, hq₂⟩ := hS w h_step_53232 O h_step_30401
    refine ⟨q / (q₁ * q₂), ?_⟩
    rw [← Complex.dist_eq, dist_eq_of_complex_lem_3 h_step_27609 h_step_18087, Complex.dist_eq, Complex.dist_eq,
      Complex.dist_eq, hq, hq₁, hq₂]
    push_cast
    rfl
  have aux_sym_8036 (j : Fin 2) : u j.castSucc ≠ O := fun h => Fin.castSucc_ne_last j (hu.1 h)
  have h_step_18087 (j : Fin 5) : w j ≠ O := fun h => (h_step_53232 j).2 (h ▸ h_step_54569)
  set k := g * (g * g)
  set u' : Fin 2 → ℂ := fun j => complexDef_109 O (u j.castSucc)
  have hbase : AuxNs1289 k (complexDef_109 O '' (S \ {O}) ∩ aux_sym_9995 (2 * (c - O).re)
      (2 * (c - O).im) (1 + 2 * ((c - O).re * O.re + (c - O).im * O.im))) u' := by
    refine ⟨(injective_of_complex_lem_7 O).comp (hu.1.comp (Fin.castSucc_injective 2)), fun j =>
      ⟨⟨_, ⟨(hu.2.1 _).1, aux_sym_8036 j⟩, rfl⟩,
        (dist_norm_iff_of_complex_lem (aux_sym_8036 j)).1 (hu.2.1 _).2⟩, fun j j' => ?_⟩
    exact of_complex_lem_369 (hu.2.2 _ _) (hu.2.2 _ 2) (hu.2.2 _ 2) (aux_sym_8036 j) (aux_sym_8036 j')
  have hb := hL k _ hS' _ _ _ hab u' (complexDef_109 O ∘ w) hbase
    ((injective_of_complex_lem_7 O).comp hw)
    (fun j => ⟨⟨w j, ⟨(h_step_53232 j).1, h_step_18087 j⟩, rfl⟩,
      fun h => (h_step_53232 j).2 ((dist_norm_iff_of_complex_lem (h_step_18087 j)).2 h)⟩)
    (by
      rintro _ ⟨j, rfl⟩ j'
      exact of_complex_lem_369 (hwu _ ⟨j, rfl⟩ _) (hwu _ ⟨j, rfl⟩ 2) (hu.2.2 _ 2) (h_step_18087 j)
        (aux_sym_8036 j'))
  have hzb := hb (complexDef_109 O z)
    ⟨⟨z, ⟨h_step_3067, h_step_27609⟩, rfl⟩, (dist_norm_iff_of_complex_lem h_step_27609).1 aux_sym_1439⟩
  set m := G k + k + g
  have h_step_12407 (j : Fin 2) : AuxNs654 m O (u' j) :=
    (of_complex_lem_43 (hu.2.2 _ 2)).symm.mono (by omega)
  obtain ⟨q, hq⟩ := hS z h_step_3067 O h_step_30401
  have h_step_14045 : AuxNs654 (G m) z O := by
    have := hT m (u' 0) (u' 1) (complexDef_109 O z) O ((hbase.1.ne (by decide)))
      ((hbase.2.2 0 1).mono (by omega)) ((hzb 0).mono (by omega)) ((hzb 1).mono (by omega))
      (h_step_12407 0) (h_step_12407 1)
      ⟨q⁻¹, by rw [dist_eq_of_complex_lem_4, Complex.dist_eq, hq, Rat.cast_inv]⟩
    simpa only [eq_of_complex_lem_460] using of_complex_lem_43 this
  have hk : k ≤ G^[2] g := hG.aux_sym_351 (hG.aux_sym_582 1 g)
    (hG.aux_sym_351 (hG.aux_sym_582 0 g) (hG.aux_sym_582 0 g))
  have h_step_2843 : G k ≤ G^[3] g := hG.aux_le_lem_6 hk
  have hm : m ≤ G^[5] g :=
    hG.aux_sym_266 (hG.aux_sym_266 h_step_2843 (hG.up hk (by norm_num))) (hG.aux_sym_582 4 g)
  have h_step_40784 : G m ≤ G^[6] g := hG.aux_le_lem_6 hm
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact h_step_14045.mono (hGG'.le h_step_40784 (by norm_num))
  · refine (of_complex_lem_859 (hzb j) h_step_14045 (hu.2.2 _ 2) h_step_27609 (aux_sym_8036 j)).mono
      (hGG'.le (i := 8) ?_ (by norm_num))
    exact hG.aux_sym_351 (hG.aux_sym_351 (hG.up h_step_2843 (by norm_num)) h_step_40784) (hG.aux_sym_582 7 g)

end AuxNs3019.AuxNs1893
