module

public import Proofs.Weierstrass.WeierstrassPrimeComplex

@[expose] public section

namespace AuxNs3019

open Filter Topology

variable {L : PeriodPair}

private theorem of_complex_lem_671 {g₂ g₃ e₁ e₂ e₃ : ℂ}
    (h₁ : 4 * e₁ ^ 3 - g₂ * e₁ - g₃ = 0) (h₂ : 4 * e₂ ^ 3 - g₂ * e₂ - g₃ = 0)
    (h₃ : 4 * e₃ ^ 3 - g₂ * e₃ - g₃ = 0) (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) :
    -2 * (6 * e₁ ^ 2 - g₂ / 2) * (6 * e₂ ^ 2 - g₂ / 2) * (6 * e₃ ^ 2 - g₂ / 2) =
      g₂ ^ 3 - 27 * g₃ ^ 2 := by
  have hg₂ : g₂ = 4 * (e₁ ^ 2 + e₁ * e₂ + e₂ ^ 2) := by
    have h : (e₁ - e₂) * (4 * (e₁ ^ 2 + e₁ * e₂ + e₂ ^ 2) - g₂) = 0 := by
      linear_combination h₁ - h₂
    linear_combination -(mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 h₁₂)
  have h_step_51300 : g₂ = 4 * (e₁ ^ 2 + e₁ * e₃ + e₃ ^ 2) := by
    have h : (e₁ - e₃) * (4 * (e₁ ^ 2 + e₁ * e₃ + e₃ ^ 2) - g₂) = 0 := by
      linear_combination h₁ - h₃
    linear_combination -(mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 h₁₃)
  have h_step_32022 : e₃ = -e₁ - e₂ := by
    have h : (e₂ - e₃) * (e₁ + e₂ + e₃) = 0 := by linear_combination (h_step_51300 - hg₂) / 4
    linear_combination (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 h₂₃)
  have hg₃ : g₃ = 4 * e₁ * e₂ * e₃ := by linear_combination -h₁ - e₁ * hg₂ - 4 * e₁ * e₂ * h_step_32022
  subst hg₃ hg₂ h_step_32022
  ring

private def AuxNs577 (L : PeriodPair) (t : ℂ) : Prop := t ∉ L.lattice ∧ 2 * t ∈ L.lattice

private theorem AuxNs577.aux_sym_191 {t : ℂ} (ht : AuxNs577 L t) : AuxNs577 L (-t) :=
  ⟨fun h ↦ ht.1 (by simpa using neg_mem h), by simpa using neg_mem ht.2⟩

private theorem AuxNs577.aux_sym_60 {s t : ℂ} (hs : AuxNs577 L s) (ht : AuxNs577 L t)
    (hst : AuxNs577 L (s + t)) : AuxNs577 L (s - t) := by
  refine ⟨fun h ↦ hst.1 ?_, ?_⟩
  · rw [show s + t = s - t + 2 * t by ring]
    exact add_mem h ht.2
  · rw [show 2 * (s - t) = 2 * s - 2 * t by ring]
    exact sub_mem hs.2 ht.2

private theorem eq_of_complex_lem_543 {l : ℂ} (hl : l ∈ L.lattice) (z : ℂ) :
    L.derivWeierstrassP (z + l) = L.derivWeierstrassP z :=
  L.derivWeierstrassP_add_coe z ⟨l, hl⟩

private theorem le_of_complex_lem_93 (hD : auxDef_5921) {w : ℂ} (hw : w ∉ L.lattice) :
    0 ≤ meromorphicOrderAt L.derivWeierstrassP w := by
  by_cases h2 : 2 * w ∈ L.lattice
  · rw [(hD L w).2.1 hw h2]
    exact zero_le_one
  · exact ((hD L w).2.2 h2).ge

private theorem eq_of_complex_lem_182 (hD : auxDef_5921) {w t u : ℂ} (hw : w ∈ L.lattice)
    (ht : AuxNs577 L t) (hu : u = w + t) : meromorphicOrderAt L.derivWeierstrassP u = 1 := by
  subst hu
  refine (hD L (w + t)).2.1 (fun h ↦ ht.1 (by simpa using sub_mem h hw)) ?_
  rw [mul_add, two_mul w]
  exact add_mem (add_mem hw hw) ht.2

private noncomputable def complexDef_35 (L : PeriodPair) (a b z : ℂ) : ℂ :=
  L.derivWeierstrassP z * L.derivWeierstrassP (z + a) * L.derivWeierstrassP (z + b) *
    L.derivWeierstrassP (z + (a + b))

private theorem of_complex_lem_836 (a x : ℂ) :
    MeromorphicAt (fun z ↦ L.derivWeierstrassP (z + a)) x :=
  meromorphicAt_fun_comp_add_const_iff_meromorphicAt.2 (L.meromorphic_derivWeierstrassP _)

private theorem of_complex_lem_690 (a b : ℂ) :
    Meromorphic (complexDef_35 L a b) := fun x ↦
  (((L.meromorphic_derivWeierstrassP x).mul (of_complex_lem_836 a x)).mul
    (of_complex_lem_836 b x)).mul (of_complex_lem_836 (a + b) x)

private theorem of_complex_lem_906 (a b z : ℂ) :
    meromorphicOrderAt (complexDef_35 L a b) z =
      meromorphicOrderAt L.derivWeierstrassP z + meromorphicOrderAt L.derivWeierstrassP (z + a) +
        meromorphicOrderAt L.derivWeierstrassP (z + b) +
          meromorphicOrderAt L.derivWeierstrassP (z + (a + b)) := by
  have hP := L.meromorphic_derivWeierstrassP z
  have hA := of_complex_lem_836 (L := L) a z
  have hB := of_complex_lem_836 (L := L) b z
  have hC := of_complex_lem_836 (L := L) (a + b) z
  rw [show complexDef_35 L a b = L.derivWeierstrassP *
      (fun z ↦ L.derivWeierstrassP (z + a)) * (fun z ↦ L.derivWeierstrassP (z + b)) *
        (fun z ↦ L.derivWeierstrassP (z + (a + b))) from rfl,
    meromorphicOrderAt_mul ((hP.mul hA).mul hB) hC,
    meromorphicOrderAt_mul (hP.mul hA) hB, meromorphicOrderAt_mul hP hA,
    meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt,
    meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt,
    meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt]

private theorem le_of_complex_lem_31 (hD : auxDef_5921) {a b : ℂ}
    (ha : AuxNs577 L a) (hb : AuxNs577 L b) (hab : AuxNs577 L (a + b)) (z : ℂ) :
    0 ≤ meromorphicOrderAt (complexDef_35 L a b) z := by
  have hba : AuxNs577 L (b - a) := hb.aux_sym_60 ha (by rwa [add_comm])
  have hm (w : ℂ) (hw : w ∈ L.lattice) :
      meromorphicOrderAt L.derivWeierstrassP w = ((-3 : ℤ) : WithTop ℤ) := (hD L w).1 hw
  rw [of_complex_lem_906]
  by_cases h0 : z ∈ L.lattice
  · rw [hm z h0, eq_of_complex_lem_182 hD h0 ha rfl, eq_of_complex_lem_182 hD h0 hb rfl,
      eq_of_complex_lem_182 hD h0 hab rfl]
    norm_cast
  by_cases h1 : z + a ∈ L.lattice
  · rw [hm _ h1, eq_of_complex_lem_182 hD h1 ha.aux_sym_191 (by ring : z = z + a + -a),
      eq_of_complex_lem_182 hD h1 hba (by ring : z + b = z + a + (b - a)),
      eq_of_complex_lem_182 hD h1 hb (by ring : z + (a + b) = z + a + b)]
    norm_cast
  by_cases h2 : z + b ∈ L.lattice
  · rw [hm _ h2, eq_of_complex_lem_182 hD h2 hb.aux_sym_191 (by ring : z = z + b + -b),
      eq_of_complex_lem_182 hD h2 hba.aux_sym_191 (by ring : z + a = z + b + -(b - a)),
      eq_of_complex_lem_182 hD h2 ha (by ring : z + (a + b) = z + b + a)]
    norm_cast
  by_cases h3 : z + (a + b) ∈ L.lattice
  · rw [hm _ h3, eq_of_complex_lem_182 hD h3 hab.aux_sym_191 (by ring : z = z + (a + b) + -(a + b)),
      eq_of_complex_lem_182 hD h3 hb.aux_sym_191 (by ring : z + a = z + (a + b) + -b),
      eq_of_complex_lem_182 hD h3 ha.aux_sym_191 (by ring : z + b = z + (a + b) + -a)]
    norm_cast
  exact add_nonneg (add_nonneg (add_nonneg (le_of_complex_lem_93 hD h0) (le_of_complex_lem_93 hD h1))
    (le_of_complex_lem_93 hD h2)) (le_of_complex_lem_93 hD h3)

private theorem weierstrass_eq_zero_of_complex_lem (hH : auxDef_11855) {t : ℂ} (ht : AuxNs577 L t) :
    4 * L.weierstrassP t ^ 3 - L.g₂ * L.weierstrassP t - L.g₃ = 0 := by
  have h := L.derivWeierstrassP_sq t ht.1
  rw [((hH L).2 t ht.1).2 ht.2] at h
  linear_combination -h

private theorem weierstrass_ne_of_complex_lem_2 (hF : weierstrassComplexDef_18) {s t : ℂ} (hs : AuxNs577 L s)
    (ht : AuxNs577 L t) (hst : s - t ∉ L.lattice) : L.weierstrassP s ≠ L.weierstrassP t := by
  intro h
  rcases (hF L).2 s hs.1 t ht.1 h with h | h
  · exact hst h
  · rw [show s - t = s + t - 2 * t by ring] at hst
    exact hst (sub_mem h ht.2)

private theorem weierstrass_tendsto_ne_of_complex_lem (hH : auxDef_11855) (hP : weierstrassDerivDef)
    {t : ℂ} (ht : AuxNs577 L t) :
    Tendsto (fun u ↦ L.derivWeierstrassP (u + t) / u) (𝓝[≠] 0)
      (𝓝 (6 * L.weierstrassP t ^ 2 - L.g₂ / 2)) := by
  refine (hasDerivAt_iff_tendsto_slope_zero.1 (hP L t ht.1).2).congr fun u ↦ ?_
  rw [((hH L).2 t ht.1).2 ht.2, sub_zero, smul_eq_mul, add_comm t u, div_eq_inv_mul]

private theorem tendsto_nhds_ne_of_complex_lem_2 (hF : weierstrassComplexDef_18) (hH : auxDef_11855)
    (hP : weierstrassDerivDef) (aux_sym_5944 : weierstrassTendstoNhdsDef) {a b : ℂ} (ha : AuxNs577 L a)
    (hb : AuxNs577 L b) (hab : AuxNs577 L (a + b)) :
    Tendsto (complexDef_35 L a b) (𝓝[≠] 0) (𝓝 (complexDef_31 L)) := by
  have hΔ := of_complex_lem_671 (weierstrass_eq_zero_of_complex_lem hH ha)
    (weierstrass_eq_zero_of_complex_lem hH hb) (weierstrass_eq_zero_of_complex_lem hH hab)
    (weierstrass_ne_of_complex_lem_2 hF ha hb (by simpa using (hb.aux_sym_60 ha (by rwa [add_comm])).aux_sym_191.1))
    (weierstrass_ne_of_complex_lem_2 hF ha hab (by simpa using hb.aux_sym_191.1))
    (weierstrass_ne_of_complex_lem_2 hF hb hab (by simpa using ha.aux_sym_191.1))
  have h := ((((aux_sym_5944 L).2.mul (weierstrass_tendsto_ne_of_complex_lem hH hP ha)).mul
    (weierstrass_tendsto_ne_of_complex_lem hH hP hb)).mul (weierstrass_tendsto_ne_of_complex_lem hH hP hab))
  rw [hΔ] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  simp only [complexDef_35]
  field_simp [Set.mem_compl_singleton_iff.1 hu]

theorem aux_lem_30772 : AuxNs1815 := by
  intro hF hH hP aux_sym_5944 h_step_55136 hD L a b aux_sym_2090 hb2 ha hb hab z hz
  have hA : AuxNs577 L a := ⟨ha, aux_sym_2090⟩
  have hB : AuxNs577 L b := ⟨hb, hb2⟩
  have hAB : AuxNs577 L (a + b) := ⟨hab, by rw [mul_add]; exact add_mem aux_sym_2090 hb2⟩
  obtain ⟨c, hc⟩ := h_step_55136 L (complexDef_35 L a b) (fun _ ↦ 1)
    (of_complex_lem_690 a b) (Meromorphic.const 1)
    (fun l hl w ↦ by
      simp only [complexDef_35, add_right_comm w l, eq_of_complex_lem_543 hl])
    (fun _ _ _ ↦ rfl) (fun _ ↦ by simp [meromorphicOrderAt_const])
    (fun w ↦ by
      simpa [meromorphicOrderAt_const] using
        le_of_complex_lem_31 hD hA hB hAB w)
  have hc' (w : ℂ) : Tendsto (complexDef_35 L a b) (𝓝[≠] w) (𝓝 c) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hc w] with u hu
    simp [hu]
  have h_step_18726 : z ∉ L.lattice := fun h ↦ hz (by rw [two_mul]; exact add_mem h h)
  have hnot (t : ℂ) (ht : 2 * t ∈ L.lattice) : z + t ∉ L.lattice := fun h ↦ hz (by
    rw [show 2 * z = 2 * (z + t) - 2 * t by ring, two_mul (z + t)]
    exact sub_mem (add_mem h h) ht)
  have hcont (t : ℂ) (ht : 2 * t ∈ L.lattice) :
      ContinuousAt (fun u ↦ L.derivWeierstrassP (u + t)) z :=
    (L.analyticOnNhd_derivWeierstrassP _ (hnot t ht)).continuousAt.comp_of_eq
      (continuousAt_id.add continuousAt_const : ContinuousAt (· + t) z) rfl
  have hf : ContinuousAt (complexDef_35 L a b) z :=
    (((L.analyticOnNhd_derivWeierstrassP z h_step_18726).continuousAt.mul (hcont a aux_sym_2090)).mul
      (hcont b hb2)).mul (hcont (a + b) hAB.2)
  have hcz : complexDef_35 L a b z = c :=
    tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds) (hc' z)
  have h_step_7277 : c = complexDef_31 L :=
    tendsto_nhds_unique (hc' 0) (tendsto_nhds_ne_of_complex_lem_2 hF hH hP aux_sym_5944 hA hB hAB)
  exact hcz.trans h_step_7277

end AuxNs3019
