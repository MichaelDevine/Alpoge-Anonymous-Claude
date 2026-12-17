import Proofs.General.AuxLemmas407

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexConjugate

namespace aux_sym_5167.AuxNs5459.MeasureIntegrableNs2

variable {n : ℕ}

private lemma of_complex_lem_249 {Ω : Set (AuxStruct22 n)} {F : AuxStruct22 n → ℂ} {k : ℕ∞ω}
    (hF : ∀ y ∈ Ω, ContDiffAt ℝ k F y) (hs : tsupport F ⊆ Ω) : ContDiff ℝ k F := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ Ω
  · exact hF y hy
  · have h0 : F =ᶠ[𝓝 y] 0 := (notMem_tsupport_iff_eventuallyEq).1 (fun h => hy (hs h))
    exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq h0

private lemma continuous_lem_195 {Ω : Set (AuxStruct22 n)} (h_step_54887 : IsOpen Ω) {F G : AuxStruct22 n → ℂ}
    (hF : ContinuousOn F Ω) (hG : Continuous G) (hs : tsupport G ⊆ Ω) :
    Continuous fun y => F y * G y := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ Ω
  · exact ((hF.continuousAt (h_step_54887.mem_nhds hy)).mul hG.continuousAt)
  · have h0 : G =ᶠ[𝓝 y] 0 := (notMem_tsupport_iff_eventuallyEq).1 (fun h => hy (hs h))
    have : (fun y => F y * G y) =ᶠ[𝓝 y] fun _ => 0 := h0.mono fun z hz => by simp [hz]
    exact (continuousAt_const).congr this.symm

theorem of_complex_lem_952 {Ω : Set (AuxStruct22 n)} (h_step_54887 : IsOpen Ω) {u θ : AuxStruct22 n → ℂ} (hu : ContDiffOn ℝ ∞ u Ω)
    (hθ : auxDef_8083 Ω θ) : auxDef_8083 Ω fun y => u y * θ y := by
  obtain ⟨h1, h2, h3⟩ := hθ
  have hs : tsupport (fun y => u y * θ y) ⊆ Ω :=
    (tsupport_mul_subset_right (f := u) (g := θ)).trans h3
  refine ⟨of_complex_lem_249 (fun y hy => ?_) hs, h2.mul_left, hs⟩
  exact (hu.contDiffAt (h_step_54887.mem_nhds hy)).mul h1.contDiffAt

theorem of_complex_lem_87 {Ω : Set (AuxStruct22 n)} {θ : AuxStruct22 n → ℂ} (hθ : auxDef_8083 Ω θ) :
    auxDef_8083 Ω fun y => conj (θ y) := by
  obtain ⟨h1, h2, h3⟩ := hθ
  refine ⟨conjCLE.contDiff.comp h1, h2.comp_left (map_zero _), ?_⟩
  exact (tsupport_comp_subset (map_zero (starRingEnd ℂ)) θ).trans h3

theorem eq_of_complex_deriv_lem_21 {θ : AuxStruct22 n → ℂ} {y : AuxStruct22 n} (hθ : DifferentiableAt ℝ θ y) (v : AuxStruct22 n) :
    aux_sym_310 (fun z => conj (θ z)) y v = conj (aux_sym_1609 θ y v) := by
  have h : HasFDerivAt (fun z => conj (θ z)) (conjCLE.toContinuousLinearMap.comp (fderiv ℝ θ y)) y :=
    conjCLE.toContinuousLinearMap.hasFDerivAt.comp y hθ.hasFDerivAt
  simp only [aux_sym_310, aux_sym_1609, h.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    conjCLE_apply, map_div₀, map_add, map_mul, conj_I, map_ofNat]
  ring

private lemma integrable_integral_eq_of_complex_lem {Ω : Set (AuxStruct22 n)} (h_step_54887 : IsOpen Ω) {g θ : AuxStruct22 n → ℂ}
    (hg : ContDiffOn ℝ 1 g Ω) (hθ : auxDef_8083 Ω θ) (w : AuxStruct22 n) :
    Integrable (fun y => g y * fderiv ℝ θ y w) ∧ Integrable (fun y => fderiv ℝ g y w * θ y) ∧
    ∫ y, g y * fderiv ℝ θ y w = -∫ y, fderiv ℝ g y w * θ y := by
  obtain ⟨h1, h2, h3⟩ := hθ
  have aux_sym_8786 : ContinuousOn g Ω := hg.continuousOn
  have aux_sym_4448 : ContinuousOn (fun y => fderiv ℝ g y w) Ω :=
    ((hg.continuousOn_fderiv_of_isOpen h_step_54887 le_rfl).clm_apply continuousOn_const)
  have h_step_37396 : Continuous fun y => fderiv ℝ θ y w :=
    (h1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hs1 : tsupport (fun y => fderiv ℝ θ y w) ⊆ Ω := (tsupport_fderiv_apply_subset ℝ w).trans h3
  have aux_sym_7635 : Integrable (fun y => g y * fderiv ℝ θ y w) :=
    (continuous_lem_195 h_step_54887 aux_sym_8786 h_step_37396 hs1).integrable_of_hasCompactSupport
      ((h2.fderiv_apply (𝕜 := ℝ) w).mul_left)
  have aux_sym_4725 : Integrable (fun y => fderiv ℝ g y w * θ y) :=
    (continuous_lem_195 h_step_54887 aux_sym_4448 h1.continuous h3).integrable_of_hasCompactSupport h2.mul_left
  have aux_sym_5959 : Integrable (fun y => g y * θ y) :=
    (continuous_lem_195 h_step_54887 aux_sym_8786 h1.continuous h3).integrable_of_hasCompactSupport h2.mul_left
  refine ⟨aux_sym_7635, aux_sym_4725, integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable aux_sym_4725 aux_sym_7635 aux_sym_5959 ?_ ?_⟩
  · intro x hx
    exact (hg.differentiableOn one_ne_zero).differentiableAt (h_step_54887.mem_nhds (h3 hx))
  · intro x _
    exact h1.differentiable (by simp) x

theorem integral_eq_of_complex_lem_9 {Ω : Set (AuxStruct22 n)} (h_step_54887 : IsOpen Ω) {g θ : AuxStruct22 n → ℂ}
    (hg : ContDiffOn ℝ 1 g Ω) (hθ : auxDef_8083 Ω θ) (v : AuxStruct22 n) :
    ∫ y, g y * aux_sym_1609 θ y v = -∫ y, aux_sym_1609 g y v * θ y := by
  obtain ⟨a1, a2, a3⟩ := integrable_integral_eq_of_complex_lem h_step_54887 hg hθ v
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := integrable_integral_eq_of_complex_lem h_step_54887 hg hθ (I • v)
  have e1 : (fun y => g y * aux_sym_1609 θ y v) =
      fun y => (1 / 2 : ℂ) * (g y * fderiv ℝ θ y v) + (I / 2) * (g y * fderiv ℝ θ y (I • v)) := by
    funext y; simp only [aux_sym_1609]; ring
  have e2 : (fun y => aux_sym_1609 g y v * θ y) =
      fun y => (1 / 2 : ℂ) * (fderiv ℝ g y v * θ y) + (I / 2) * (fderiv ℝ g y (I • v) * θ y) := by
    funext y; simp only [aux_sym_1609]; ring
  rw [e1, e2, integral_add (a1.const_mul _) (aux_sym_8407.const_mul _), integral_add (a2.const_mul _)
    (aux_sym_6691.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    a3, aux_sym_5404]
  ring

theorem integral_eq_of_complex_lem_8 {Ω : Set (AuxStruct22 n)} (h_step_54887 : IsOpen Ω) {g θ : AuxStruct22 n → ℂ}
    (hg : ContDiffOn ℝ 1 g Ω) (hθ : auxDef_8083 Ω θ) (v : AuxStruct22 n) :
    ∫ y, g y * aux_sym_310 θ y v = -∫ y, aux_sym_310 g y v * θ y := by
  obtain ⟨a1, a2, a3⟩ := integrable_integral_eq_of_complex_lem h_step_54887 hg hθ v
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := integrable_integral_eq_of_complex_lem h_step_54887 hg hθ (I • v)
  have e1 : (fun y => g y * aux_sym_310 θ y v) =
      fun y => (1 / 2 : ℂ) * (g y * fderiv ℝ θ y v) + (-I / 2) * (g y * fderiv ℝ θ y (I • v)) := by
    funext y; simp only [aux_sym_310]; ring
  have e2 : (fun y => aux_sym_310 g y v * θ y) =
      fun y => (1 / 2 : ℂ) * (fderiv ℝ g y v * θ y) + (-I / 2) * (fderiv ℝ g y (I • v) * θ y) := by
    funext y; simp only [aux_sym_310]; ring
  rw [e1, e2, integral_add (a1.const_mul _) (aux_sym_8407.const_mul _), integral_add (a2.const_mul _)
    (aux_sym_6691.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    a3, aux_sym_5404]
  ring

private lemma of_complex_lem_355 {Ω : Set (AuxStruct22 n)} (h_step_54887 : IsOpen Ω) {g : AuxStruct22 n → ℂ}
    (hg : ContDiffOn ℝ ∞ g Ω) (v : AuxStruct22 n) : ContDiffOn ℝ ∞ (fun y => aux_sym_1609 g y v) Ω := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ g) Ω := hg.fderiv_of_isOpen h_step_54887 (by simp)
  have h1 := hd.clm_apply (contDiffOn_const (c := v))
  have h2 := hd.clm_apply (contDiffOn_const (c := I • v))
  simp only [aux_sym_1609]
  exact ((h1.add (contDiffOn_const.mul h2)).div_const _)

private lemma eq_of_complex_lem_1026 {Ω : Set (AuxStruct22 n)} (h_step_54887 : IsOpen Ω) {g : AuxStruct22 n → ℂ}
    (hg : ContDiffOn ℝ ∞ g Ω) {y : AuxStruct22 n} (hy : y ∈ Ω) (a c : AuxStruct22 n) :
    aux_sym_1609 (fun z => aux_sym_1609 g z c) y a = aux_sym_1609 (fun z => aux_sym_1609 g z a) y c := by
  have hgy : ContDiffAt ℝ ∞ g y := hg.contDiffAt (h_step_54887.mem_nhds hy)
  have hsymm := hgy.isSymmSndFDerivAt (by simp)
  have h_step_12493 : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hgy.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have key : ∀ u w : AuxStruct22 n, fderiv ℝ (fun z => fderiv ℝ g z u) y w = fderiv ℝ (fderiv ℝ g) y w u := by
    intro u w
    rw [fderiv_clm_apply h_step_12493 (differentiableAt_const u)]
    simp
  have hdu : ∀ u : AuxStruct22 n, DifferentiableAt ℝ (fun z => fderiv ℝ g z u) y :=
    fun u => h_step_12493.clm_apply (differentiableAt_const u)
  have hf : ∀ u w : AuxStruct22 n,
      fderiv ℝ (fun z => (fderiv ℝ g z u + I * fderiv ℝ g z (I • u)) / 2) y w =
        (fderiv ℝ (fderiv ℝ g) y w u + I * fderiv ℝ (fderiv ℝ g) y w (I • u)) / 2 := by
    intro u w
    have h := ((hdu u).hasFDerivAt.add ((hdu (I • u)).hasFDerivAt.const_mul I)).const_mul (1 / 2 : ℂ)
    have e : (fun z => (fderiv ℝ g z u + I * fderiv ℝ g z (I • u)) / 2) = fun z =>
        (1 / 2 : ℂ) * (((fun z => fderiv ℝ g z u) + fun z => I * fderiv ℝ g z (I • u)) z) := by
      funext z; simp only [Pi.add_apply]; ring
    rw [e, h.fderiv]
    simp [key]
    ring
  simp only [aux_sym_1609]
  rw [hf c a, hf c (I • a), hf a c, hf a (I • c), hsymm a c, hsymm a (I • c), hsymm (I • a) c,
    hsymm (I • a) (I • c)]
  ring

theorem integral_eq_zero_of_complex_lem {Ω : Set (AuxStruct22 n)} (h_step_54887 : IsOpen Ω) {g θ : AuxStruct22 n → ℂ}
    (hg : ContDiffOn ℝ ∞ g Ω) (hθ : auxDef_8083 Ω θ) (j k : Fin n) :
    ∫ y, (aux_sym_1609 g y (aux_decl_1015 k) * aux_sym_1609 θ y (aux_decl_1015 j) - aux_sym_1609 g y (aux_decl_1015 j) * aux_sym_1609 θ y (aux_decl_1015 k)) = 0 := by
  have hk := of_complex_lem_355 h_step_54887 hg (aux_decl_1015 k)
  have hj := of_complex_lem_355 h_step_54887 hg (aux_decl_1015 j)
  have aux_sym_7635 : Integrable (fun y => aux_sym_1609 g y (aux_decl_1015 k) * aux_sym_1609 θ y (aux_decl_1015 j)) := by
    obtain ⟨a1, -, -⟩ := integrable_integral_eq_of_complex_lem h_step_54887 (hk.of_le (by simp)) hθ (aux_decl_1015 j)
    obtain ⟨aux_sym_8407, -, -⟩ := integrable_integral_eq_of_complex_lem h_step_54887 (hk.of_le (by simp)) hθ (I • aux_decl_1015 j)
    have : (fun y => aux_sym_1609 g y (aux_decl_1015 k) * aux_sym_1609 θ y (aux_decl_1015 j)) = fun y =>
        (1 / 2 : ℂ) * (aux_sym_1609 g y (aux_decl_1015 k) * fderiv ℝ θ y (aux_decl_1015 j)) +
          (I / 2) * (aux_sym_1609 g y (aux_decl_1015 k) * fderiv ℝ θ y (I • aux_decl_1015 j)) := by
      funext y; simp only [aux_sym_1609]; ring
    rw [this]; exact (a1.const_mul _).add (aux_sym_8407.const_mul _)
  have aux_sym_4725 : Integrable (fun y => aux_sym_1609 g y (aux_decl_1015 j) * aux_sym_1609 θ y (aux_decl_1015 k)) := by
    obtain ⟨a1, -, -⟩ := integrable_integral_eq_of_complex_lem h_step_54887 (hj.of_le (by simp)) hθ (aux_decl_1015 k)
    obtain ⟨aux_sym_8407, -, -⟩ := integrable_integral_eq_of_complex_lem h_step_54887 (hj.of_le (by simp)) hθ (I • aux_decl_1015 k)
    have : (fun y => aux_sym_1609 g y (aux_decl_1015 j) * aux_sym_1609 θ y (aux_decl_1015 k)) = fun y =>
        (1 / 2 : ℂ) * (aux_sym_1609 g y (aux_decl_1015 j) * fderiv ℝ θ y (aux_decl_1015 k)) +
          (I / 2) * (aux_sym_1609 g y (aux_decl_1015 j) * fderiv ℝ θ y (I • aux_decl_1015 k)) := by
      funext y; simp only [aux_sym_1609]; ring
    rw [this]; exact (a1.const_mul _).add (aux_sym_8407.const_mul _)
  rw [integral_sub aux_sym_7635 aux_sym_4725, integral_eq_of_complex_lem_9 h_step_54887 (hk.of_le (by simp)) hθ,
    integral_eq_of_complex_lem_9 h_step_54887 (hj.of_le (by simp)) hθ]
  have : (fun y => aux_sym_1609 (fun z => aux_sym_1609 g z (aux_decl_1015 k)) y (aux_decl_1015 j) * θ y) =
      fun y => aux_sym_1609 (fun z => aux_sym_1609 g z (aux_decl_1015 j)) y (aux_decl_1015 k) * θ y := by
    funext y
    by_cases hy : y ∈ Ω
    · rw [eq_of_complex_lem_1026 h_step_54887 hg hy]
    · have : θ y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (hθ.2.2 h))
      simp [this]
  rw [this]; ring

end aux_sym_5167.AuxNs5459.MeasureIntegrableNs2
