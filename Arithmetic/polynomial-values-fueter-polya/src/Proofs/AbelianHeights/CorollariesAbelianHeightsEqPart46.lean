module

public import Proofs.AbelianHeights.CorollariesAbelianHeights48

@[expose] public section

namespace Corollaries

open Filter Topology

variable {L : PeriodPair}

private theorem abelian_heights_eq_lem_2288 {g₂ g₃ e₁ e₂ e₃ : ℂ}
    (h₁ : 4 * e₁ ^ 3 - g₂ * e₁ - g₃ = 0) (h₂ : 4 * e₂ ^ 3 - g₂ * e₂ - g₃ = 0)
    (h₃ : 4 * e₃ ^ 3 - g₂ * e₃ - g₃ = 0) (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) :
    -2 * (6 * e₁ ^ 2 - g₂ / 2) * (6 * e₂ ^ 2 - g₂ / 2) * (6 * e₃ ^ 2 - g₂ / 2) =
      g₂ ^ 3 - 27 * g₃ ^ 2 := by
  have hg₂ : g₂ = 4 * (e₁ ^ 2 + e₁ * e₂ + e₂ ^ 2) := by
    have h : (e₁ - e₂) * (4 * (e₁ ^ 2 + e₁ * e₂ + e₂ ^ 2) - g₂) = 0 := by
      linear_combination h₁ - h₂
    linear_combination -(mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 h₁₂)
  have h_le_hyp_14190 : g₂ = 4 * (e₁ ^ 2 + e₁ * e₃ + e₃ ^ 2) := by
    have h : (e₁ - e₃) * (4 * (e₁ ^ 2 + e₁ * e₃ + e₃ ^ 2) - g₂) = 0 := by
      linear_combination h₁ - h₃
    linear_combination -(mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 h₁₃)
  have h_le_hyp_8948 : e₃ = -e₁ - e₂ := by
    have h : (e₂ - e₃) * (e₁ + e₂ + e₃) = 0 := by linear_combination (h_le_hyp_14190 - hg₂) / 4
    linear_combination (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 h₂₃)
  have hg₃ : g₃ = 4 * e₁ * e₂ * e₃ := by linear_combination -h₁ - e₁ * hg₂ - 4 * e₁ * e₂ * h_le_hyp_8948
  subst hg₃ hg₂ h_le_hyp_8948
  ring

private def AbelianHeightsNs36 (L : PeriodPair) (t : ℂ) : Prop := t ∉ L.lattice ∧ 2 * t ∈ L.lattice

private theorem AbelianHeightsNs36.mvpoly_poly_eq_lem_14 {t : ℂ} (ht : AbelianHeightsNs36 L t) : AbelianHeightsNs36 L (-t) :=
  ⟨fun h ↦ ht.1 (by simpa using neg_mem h), by simpa using neg_mem ht.2⟩

private theorem AbelianHeightsNs36.core_arithmetic_prop_lem_12 {s t : ℂ} (hs : AbelianHeightsNs36 L s) (ht : AbelianHeightsNs36 L t)
    (hst : AbelianHeightsNs36 L (s + t)) : AbelianHeightsNs36 L (s - t) := by
  refine ⟨fun h ↦ hst.1 ?_, ?_⟩
  · rw [show s + t = s - t + 2 * t by ring]
    exact add_mem h ht.2
  · rw [show 2 * (s - t) = 2 * s - 2 * t by ring]
    exact sub_mem hs.2 ht.2

private theorem deriv_eq_lem_466 {l : ℂ} (hl : l ∈ L.lattice) (z : ℂ) :
    L.derivWeierstrassP (z + l) = L.derivWeierstrassP z :=
  L.derivWeierstrassP_add_coe z ⟨l, hl⟩

private theorem deriv_le_lem_26 (hD : IsWittMatrixPrimeDvdPred) {w : ℂ} (hw : w ∉ L.lattice) :
    0 ≤ meromorphicOrderAt L.derivWeierstrassP w := by
  by_cases h2 : 2 * w ∈ L.lattice
  · rw [(hD L w).2.1 hw h2]
    exact zero_le_one
  · exact ((hD L w).2.2 h2).ge

private theorem deriv_eq_lem_164 (hD : IsWittMatrixPrimeDvdPred) {w t u : ℂ} (hw : w ∈ L.lattice)
    (ht : AbelianHeightsNs36 L t) (hu : u = w + t) : meromorphicOrderAt L.derivWeierstrassP u = 1 := by
  subst hu
  refine (hD L (w + t)).2.1 (fun h ↦ ht.1 (by simpa using sub_mem h hw)) ?_
  rw [mul_add, two_mul w]
  exact add_mem (add_mem hw hw) ht.2

private noncomputable def derivDef_16 (L : PeriodPair) (a b z : ℂ) : ℂ :=
  L.derivWeierstrassP z * L.derivWeierstrassP (z + a) * L.derivWeierstrassP (z + b) *
    L.derivWeierstrassP (z + (a + b))

private theorem deriv_prop_lem_56 (a x : ℂ) :
    MeromorphicAt (fun z ↦ L.derivWeierstrassP (z + a)) x :=
  meromorphicAt_fun_comp_add_const_iff_meromorphicAt.2 (L.meromorphic_derivWeierstrassP _)

private theorem abelian_heights_prop_lem_550 (a b : ℂ) :
    Meromorphic (derivDef_16 L a b) := fun x ↦
  (((L.meromorphic_derivWeierstrassP x).mul (deriv_prop_lem_56 a x)).mul
    (deriv_prop_lem_56 b x)).mul (deriv_prop_lem_56 (a + b) x)

private theorem deriv_eq_lem_840 (a b z : ℂ) :
    meromorphicOrderAt (derivDef_16 L a b) z =
      meromorphicOrderAt L.derivWeierstrassP z + meromorphicOrderAt L.derivWeierstrassP (z + a) +
        meromorphicOrderAt L.derivWeierstrassP (z + b) +
          meromorphicOrderAt L.derivWeierstrassP (z + (a + b)) := by
  have hP := L.meromorphic_derivWeierstrassP z
  have hA := deriv_prop_lem_56 (L := L) a z
  have hB := deriv_prop_lem_56 (L := L) b z
  have hC := deriv_prop_lem_56 (L := L) (a + b) z
  rw [show derivDef_16 L a b = L.derivWeierstrassP *
      (fun z ↦ L.derivWeierstrassP (z + a)) * (fun z ↦ L.derivWeierstrassP (z + b)) *
        (fun z ↦ L.derivWeierstrassP (z + (a + b))) from rfl,
    meromorphicOrderAt_mul ((hP.mul hA).mul hB) hC,
    meromorphicOrderAt_mul (hP.mul hA) hB, meromorphicOrderAt_mul hP hA,
    meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt,
    meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt,
    meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt]

private theorem abelian_heights_le_lem_290 (hD : IsWittMatrixPrimeDvdPred) {a b : ℂ}
    (ha : AbelianHeightsNs36 L a) (hb : AbelianHeightsNs36 L b) (hab : AbelianHeightsNs36 L (a + b)) (z : ℂ) :
    0 ≤ meromorphicOrderAt (derivDef_16 L a b) z := by
  have hba : AbelianHeightsNs36 L (b - a) := hb.core_arithmetic_prop_lem_12 ha (by rwa [add_comm])
  have hm (w : ℂ) (hw : w ∈ L.lattice) :
      meromorphicOrderAt L.derivWeierstrassP w = ((-3 : ℤ) : WithTop ℤ) := (hD L w).1 hw
  rw [deriv_eq_lem_840]
  by_cases h0 : z ∈ L.lattice
  · rw [hm z h0, deriv_eq_lem_164 hD h0 ha rfl, deriv_eq_lem_164 hD h0 hb rfl,
      deriv_eq_lem_164 hD h0 hab rfl]
    norm_cast
  by_cases h1 : z + a ∈ L.lattice
  · rw [hm _ h1, deriv_eq_lem_164 hD h1 ha.mvpoly_poly_eq_lem_14 (by ring : z = z + a + -a),
      deriv_eq_lem_164 hD h1 hba (by ring : z + b = z + a + (b - a)),
      deriv_eq_lem_164 hD h1 hb (by ring : z + (a + b) = z + a + b)]
    norm_cast
  by_cases h2 : z + b ∈ L.lattice
  · rw [hm _ h2, deriv_eq_lem_164 hD h2 hb.mvpoly_poly_eq_lem_14 (by ring : z = z + b + -b),
      deriv_eq_lem_164 hD h2 hba.mvpoly_poly_eq_lem_14 (by ring : z + a = z + b + -(b - a)),
      deriv_eq_lem_164 hD h2 ha (by ring : z + (a + b) = z + b + a)]
    norm_cast
  by_cases h3 : z + (a + b) ∈ L.lattice
  · rw [hm _ h3, deriv_eq_lem_164 hD h3 hab.mvpoly_poly_eq_lem_14 (by ring : z = z + (a + b) + -(a + b)),
      deriv_eq_lem_164 hD h3 hb.mvpoly_poly_eq_lem_14 (by ring : z + a = z + (a + b) + -b),
      deriv_eq_lem_164 hD h3 ha.mvpoly_poly_eq_lem_14 (by ring : z + b = z + (a + b) + -a)]
    norm_cast
  exact add_nonneg (add_nonneg (add_nonneg (deriv_le_lem_26 hD h0) (deriv_le_lem_26 hD h1))
    (deriv_le_lem_26 hD h2)) (deriv_le_lem_26 hD h3)

private theorem abelian_heights_eq_zero_lem_92 (hH : IsDerivIffPred6) {t : ℂ} (ht : AbelianHeightsNs36 L t) :
    4 * L.weierstrassP t ^ 3 - L.g₂ * L.weierstrassP t - L.g₃ = 0 := by
  have h := L.derivWeierstrassP_sq t ht.1
  rw [((hH L).2 t ht.1).2 ht.2] at h
  linear_combination -h

private theorem abelian_heights_ne_lem_36 (hF : IsAbelianHeightsExistsPred152) {s t : ℂ} (hs : AbelianHeightsNs36 L s)
    (ht : AbelianHeightsNs36 L t) (hst : s - t ∉ L.lattice) : L.weierstrassP s ≠ L.weierstrassP t := by
  intro h
  rcases (hF L).2 s hs.1 t ht.1 h with h | h
  · exact hst h
  · rw [show s - t = s + t - 2 * t by ring] at hst
    exact hst (sub_mem h ht.2)

private theorem tendsto_deriv_ne_lem (hH : IsDerivIffPred6) (hP : IsHasDerivDerivEqPred)
    {t : ℂ} (ht : AbelianHeightsNs36 L t) :
    Tendsto (fun u ↦ L.derivWeierstrassP (u + t) / u) (𝓝[≠] 0)
      (𝓝 (6 * L.weierstrassP t ^ 2 - L.g₂ / 2)) := by
  refine (hasDerivAt_iff_tendsto_slope_zero.1 (hP L t ht.1).2).congr fun u ↦ ?_
  rw [((hH L).2 t ht.1).2 ht.2, sub_zero, smul_eq_mul, add_comm t u, div_eq_inv_mul]

private theorem tendsto_ne_lem_10 (hF : IsAbelianHeightsExistsPred152) (hH : IsDerivIffPred6)
    (hP : IsHasDerivDerivEqPred) (IsConvexMeasureExistsPred82 : IsTendstoDerivNePred) {a b : ℂ} (ha : AbelianHeightsNs36 L a)
    (hb : AbelianHeightsNs36 L b) (hab : AbelianHeightsNs36 L (a + b)) :
    Tendsto (derivDef_16 L a b) (𝓝[≠] 0) (𝓝 (abelianHeightsDef_48 L)) := by
  have hΔ := abelian_heights_eq_lem_2288 (abelian_heights_eq_zero_lem_92 hH ha)
    (abelian_heights_eq_zero_lem_92 hH hb) (abelian_heights_eq_zero_lem_92 hH hab)
    (abelian_heights_ne_lem_36 hF ha hb (by simpa using (hb.core_arithmetic_prop_lem_12 ha (by rwa [add_comm])).mvpoly_poly_eq_lem_14.1))
    (abelian_heights_ne_lem_36 hF ha hab (by simpa using hb.mvpoly_poly_eq_lem_14.1))
    (abelian_heights_ne_lem_36 hF hb hab (by simpa using ha.mvpoly_poly_eq_lem_14.1))
  have h := ((((IsConvexMeasureExistsPred82 L).2.mul (tendsto_deriv_ne_lem hH hP ha)).mul
    (tendsto_deriv_ne_lem hH hP hb)).mul (tendsto_deriv_ne_lem hH hP hab))
  rw [hΔ] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  simp only [derivDef_16]
  field_simp [Set.mem_compl_singleton_iff.1 hu]

theorem abelian_heights_eq_lem_2998 : AbelianHeightsNs142 := by
  intro hF hH hP IsConvexMeasureExistsPred82 h_step_hyp_62280 hD L a b matrix_linear_eq_lem_2406 hb2 ha hb hab z hz
  have hA : AbelianHeightsNs36 L a := ⟨ha, matrix_linear_eq_lem_2406⟩
  have hB : AbelianHeightsNs36 L b := ⟨hb, hb2⟩
  have hAB : AbelianHeightsNs36 L (a + b) := ⟨hab, by rw [mul_add]; exact add_mem matrix_linear_eq_lem_2406 hb2⟩
  obtain ⟨c, hc⟩ := h_step_hyp_62280 L (derivDef_16 L a b) (fun _ ↦ 1)
    (abelian_heights_prop_lem_550 a b) (Meromorphic.const 1)
    (fun l hl w ↦ by
      simp only [derivDef_16, add_right_comm w l, deriv_eq_lem_466 hl])
    (fun _ _ _ ↦ rfl) (fun _ ↦ by simp [meromorphicOrderAt_const])
    (fun w ↦ by
      simpa [meromorphicOrderAt_const] using
        abelian_heights_le_lem_290 hD hA hB hAB w)
  have hc' (w : ℂ) : Tendsto (derivDef_16 L a b) (𝓝[≠] w) (𝓝 c) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hc w] with u hu
    simp [hu]
  have h_step_hyp_21172 : z ∉ L.lattice := fun h ↦ hz (by rw [two_mul]; exact add_mem h h)
  have hnot (t : ℂ) (ht : 2 * t ∈ L.lattice) : z + t ∉ L.lattice := fun h ↦ hz (by
    rw [show 2 * z = 2 * (z + t) - 2 * t by ring, two_mul (z + t)]
    exact sub_mem (add_mem h h) ht)
  have hcont (t : ℂ) (ht : 2 * t ∈ L.lattice) :
      ContinuousAt (fun u ↦ L.derivWeierstrassP (u + t)) z :=
    (L.analyticOnNhd_derivWeierstrassP _ (hnot t ht)).continuousAt.comp_of_eq
      (continuousAt_id.add continuousAt_const : ContinuousAt (· + t) z) rfl
  have hf : ContinuousAt (derivDef_16 L a b) z :=
    (((L.analyticOnNhd_derivWeierstrassP z h_step_hyp_21172).continuousAt.mul (hcont a matrix_linear_eq_lem_2406)).mul
      (hcont b hb2)).mul (hcont (a + b) hAB.2)
  have hcz : derivDef_16 L a b z = c :=
    tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds) (hc' z)
  have h_step_hyp_8290 : c = abelianHeightsDef_48 L :=
    tendsto_nhds_unique (hc' 0) (tendsto_ne_lem_10 hF hH hP IsConvexMeasureExistsPred82 hA hB hAB)
  exact hcz.trans h_step_hyp_8290

end Corollaries
