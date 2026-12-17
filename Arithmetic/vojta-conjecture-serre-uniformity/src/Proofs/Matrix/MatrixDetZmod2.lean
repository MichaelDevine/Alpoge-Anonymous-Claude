module
public import Proofs.Matrix.MatrixDetZmod
public import Proofs.Matrix.MatrixZmodPrime19
public import Proofs.Norm.PrimeComplexNormEqZero

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane Matrix Real Function.Periodic Filter Topology
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : auxDef_10244 p}
  {F : matrixZmodDef_42 p → matrixZmodDef_42 p → ℍ → ℂ} {ψ : matrixZmodDef_42 p}

private theorem aux_lem_14968 : MDiff aux_sym_10519 :=
  (ModularForm.E₄.holo'.pow 3).div CuspForm.discriminant.holo' ModularForm.discriminant_ne_zero

private theorem ne_of_complex_lem_4 (a : ℂ) : ∃ τ : ℍ, aux_sym_10519 τ ≠ a := by
  obtain ⟨δ, hδ, hj⟩ := complex_norm_le_lem_82
  set x : ℝ := min δ (1 / 2) with hx
  have hx0 : 0 < x := lt_min hδ (by norm_num)
  have hx1 : x < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨τ₁, h₁⟩ := complex_eq_lem_105 one_pos hx0 hx1
  obtain ⟨τ₂, h₂⟩ := complex_eq_lem_105 one_pos (half_pos hx0) (by linarith)
  have aux_sym_8036 : aux_sym_10519 τ₁ ≠ aux_sym_10519 τ₂ := by
    refine hj τ₁ τ₂ ?_ ?_ ?_
    · rw [h₁, Complex.norm_real, Real.norm_of_nonneg hx0.le]
      exact min_le_left _ _
    · rw [h₂, Complex.norm_real, Real.norm_of_nonneg (half_pos hx0).le]
      linarith [min_le_left δ (1 / 2)]
    · rw [h₁, h₂]
      intro h
      have := Complex.ofReal_injective h
      linarith
  by_cases h : aux_sym_10519 τ₁ = a
  · exact ⟨τ₂, fun h' => aux_sym_8036 (h.trans h'.symm)⟩
  · exact ⟨τ₁, h⟩

private theorem complex_lem_282 {a : ℝ} (ha : 0 < a) (b : ℝ) :
    MDiff fun τ : ℍ => ModularForm.discriminant (ofComplex ((a : ℂ) * τ + b)) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hΔ := UpperHalfPlane.mdifferentiable_iff.mp CuspForm.discriminant.holo'
  have hmaps : Set.MapsTo (fun z : ℂ => (a : ℂ) * z + b) {z | 0 < z.im} {z | 0 < z.im} := by
    intro z hz
    simp only [Set.mem_ofPred_eq, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero] at hz ⊢
    positivity
  refine (hΔ.comp (by fun_prop : Differentiable ℂ fun z : ℂ => (a : ℂ) * z + b).differentiableOn
    hmaps).congr fun z hz => ?_
  rw [Function.comp_apply, ofComplex_apply_of_im_pos (show 0 < z.im from hz)]
  rfl

private theorem aux_lem_18378 (k : Fin 2) (ψ : matrixZmodDef_42 p) : MDiff (complexDef_332 k ψ) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  by_cases h : ψ 1 0 = 0
  · have e : complexDef_332 k ψ = fun τ : ℍ =>
        ModularForm.discriminant (ofComplex (((p : ℝ) : ℂ) * τ + ((0 : ℝ) : ℂ))) := by
      funext τ
      simp [complexDef_332, h]
    rw [e]
    exact complex_lem_282 hp 0
  · set n : ℕ := (if k = 0 then ψ 1 1 / ψ 1 0 else -ψ 0 0 / ψ 1 0).val with hn
    have e : complexDef_332 k ψ = fun τ : ℍ =>
        ModularForm.discriminant (ofComplex (((1 / p : ℝ) : ℂ) * τ + ((n / p : ℝ) : ℂ))) := by
      funext τ
      simp only [complexDef_332, h, ite_false, hn]
      congr 2
      push_cast
      ring
    rw [e]
    exact complex_lem_282 (by positivity) _

private noncomputable def complexDef_147 (c : auxDef_10244 p) (ψ : matrixZmodDef_42 p) (m₀ N₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  (p : ℂ) ^ (if ψ 1 0 = 0 then 12 * N₀ else 0) * complexExpDef_6 c ψ m₀ τ₁ τ₂ ^ 24 *
    (complexDef_332 0 ψ τ₁ * complexDef_332 1 ψ τ₂ /
      (ModularForm.discriminant τ₁ * ModularForm.discriminant τ₂)) ^ N₀

private theorem aux_lem_32888 (τ₁ τ₂ : ℍ) : complexDef_141 c ψ m₀ N₀ τ₁ τ₂ =
    complexDef_147 c ψ m₀ N₀ τ₁ τ₂ / (aux_sym_10519 τ₁ - aux_sym_10519 τ₂) ^ finsetSumDef_80 c ψ m₀ := rfl

private theorem complex_deriv_lem_125 {U : Set ℂ} (hU : U ⊆ {z | 0 < z.im}) (w : ℍ)
    (hS : DifferentiableOn ℂ (fun z => complexExpDef_6 c ψ m₀ (ofComplex z) w) U) :
    DifferentiableOn ℂ (fun z => complexDef_147 c ψ m₀ N₀ (ofComplex z) w) U := by
  have hL := (UpperHalfPlane.mdifferentiable_iff.mp (aux_lem_18378 (p := p) 0 ψ)).mono hU
  have hΔ := (UpperHalfPlane.mdifferentiable_iff.mp CuspForm.discriminant.holo').mono hU
  exact ((differentiableOn_const _).mul (hS.pow 24)).mul
    (((hL.mul (differentiableOn_const _)).div (hΔ.mul (differentiableOn_const _))
      fun z _ => mul_ne_zero (ModularForm.discriminant_ne_zero _)
        (ModularForm.discriminant_ne_zero _)).pow N₀)

private theorem complex_deriv_lem_196 {U : Set ℂ} (hU : U ⊆ {z | 0 < z.im}) (w : ℍ)
    (hS : DifferentiableOn ℂ (fun z => complexExpDef_6 c ψ m₀ w (ofComplex z)) U) :
    DifferentiableOn ℂ (fun z => complexDef_147 c ψ m₀ N₀ w (ofComplex z)) U := by
  have hL := (UpperHalfPlane.mdifferentiable_iff.mp (aux_lem_18378 (p := p) 1 ψ)).mono hU
  have hΔ := (UpperHalfPlane.mdifferentiable_iff.mp CuspForm.discriminant.holo').mono hU
  exact ((differentiableOn_const _).mul (hS.pow 24)).mul
    ((((differentiableOn_const _).mul hL).div ((differentiableOn_const _).mul hΔ)
      fun z _ => mul_ne_zero (ModularForm.discriminant_ne_zero _)
        (ModularForm.discriminant_ne_zero _)).pow N₀)

private theorem eq_of_complex_deriv_lem_27 {B Y : ℝ} (hB : 0 ≤ B) {r n d : ℂ → ℂ} {e : ℤ}
    (hr : DifferentiableOn ℂ r {z | B < z.im}) (hn : DifferentiableOn ℂ n {z | B < z.im})
    (hd : DifferentiableOn ℂ d {z | 0 < z.im}) (aux_sym_6653 : ∃ z : ℂ, 0 < z.im ∧ d z ≠ 0)
    (h : ∀ z : ℂ, B < z.im → Y < z.im → d z ≠ 0 → r z = n z / d z ^ e)
    {z : ℂ} (hz : B < z.im) (h_step_43703 : d z ≠ 0) : r z = n z / d z ^ e := by
  set U : Set ℂ := {z | B < z.im} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hH : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have h_step_25699 : U ⊆ {z : ℂ | 0 < z.im} := fun z hz => lt_of_le_of_lt hB hz
  have key : ∀ z : ℂ, d z ≠ 0 →
      (r z = n z / d z ^ e ↔ r z * d z ^ e.toNat - n z * d z ^ (-e).toNat = 0) := by
    intro z hz
    have hA : d z ^ e.toNat ≠ 0 := pow_ne_zero _ hz
    have hB' : d z ^ (-e).toNat ≠ 0 := pow_ne_zero _ hz
    have he : d z ^ e = d z ^ e.toNat / d z ^ (-e).toNat := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hz, Int.toNat_sub_toNat_neg]
    rw [he, eq_div_iff (div_ne_zero hA hB'), ← mul_div_assoc, div_eq_iff hB', sub_eq_zero]
  have hiso : ∀ z₀ ∈ U, ∀ᶠ z in 𝓝[≠] z₀, d z ≠ 0 := by
    intro z₀ hz₀
    by_contra hcon
    rw [Filter.not_eventually] at hcon
    have h0 := (hd.analyticOnNhd hH).eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_halfSpace_im_gt 0).isPreconnected (h_step_25699 hz₀) (hcon.mono fun z hz => not_not.mp hz)
    obtain ⟨z₁, hz₁, aux_sym_8036⟩ := aux_sym_6653
    exact aux_sym_8036 (h0 hz₁)
  set G : ℂ → ℂ := fun z => r z * d z ^ e.toNat - n z * d z ^ (-e).toNat with hG
  have hdU : DifferentiableOn ℂ d U := hd.mono h_step_25699
  have h_step_43943 : DifferentiableOn ℂ G U := (hr.mul (hdU.pow _)).sub (hn.mul (hdU.pow _))
  set z₀ : ℂ := ((max B Y + 1 : ℝ) : ℂ) * Complex.I with h_step_27873
  have h_step_53899 : z₀.im = max B Y + 1 := by simp [h_step_27873]
  have hz₀ : z₀ ∈ U := by
    change B < z₀.im
    rw [h_step_53899]
    linarith [le_max_left B Y]
  have aux_sym_398 : ∀ᶠ w in 𝓝[≠] z₀, G w = 0 := by
    have hV : {w : ℂ | max B Y < w.im} ∈ 𝓝 z₀ :=
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds
        (by change max B Y < z₀.im; rw [h_step_53899]; linarith)
    filter_upwards [hiso z₀ hz₀, mem_nhdsWithin_of_mem_nhds hV] with w hw hwV
    exact (key w hw).mp (h w (lt_of_le_of_lt (le_max_left _ _) hwV)
      (lt_of_le_of_lt (le_max_right _ _) hwV) hw)
  have h0 := (h_step_43943.analyticOnNhd hUo).eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_halfSpace_im_gt B).isPreconnected hz₀ aux_sym_398.frequently
  exact (key z h_step_43703).mpr (h0 hz)

private theorem eq_of_complex_lem_879 {z : ℂ} (hz : 0 < z.im) : (ofComplex z).im = z.im := by
  rw [ofComplex_apply_of_im_pos hz]
  rfl

theorem AuxNs5506.lt_of_complex_lem_8 (H : AuxNs5506 t N₀ m₀ c F) (hψ : ψ.det = t)
    {R : ℍ → ℍ → ℂ} (h₁ : ∀ τ₂, MDiff fun τ₁ => R τ₁ τ₂) (h₂ : ∀ τ₁, MDiff (R τ₁))
    (hY : ∃ Y : ℝ, ∀ τ₁ τ₂ : ℍ, Y < τ₁.im → Y < τ₂.im → aux_sym_10519 τ₁ ≠ aux_sym_10519 τ₂ →
      R τ₁ τ₂ = complexDef_141 c ψ m₀ N₀ τ₁ τ₂) :
    ∃ C : ℝ, ∀ τ₁ τ₂ : ℍ, C < τ₁.im * τ₂.im → aux_sym_10519 τ₁ ≠ aux_sym_10519 τ₂ →
      R τ₁ τ₂ = complexDef_141 c ψ m₀ N₀ τ₁ τ₂ := by
  obtain ⟨Y, hY⟩ := hY
  obtain ⟨C₁, hC₁⟩ := H.complex_deriv_lt_lem_12 hψ
  obtain ⟨C₂, hC₂⟩ := H.complex_deriv_lt_lem_15 hψ
  set C : ℝ := max (max C₁ C₂) 0 with hC
  have aux_sym_9176 : 0 ≤ C := le_max_right _ _
  have h_step_43606 : C₁ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have h_step_30673 : C₂ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hj := UpperHalfPlane.mdifferentiable_iff.mp aux_lem_14968
  have step : ∀ τ₁ τ₂ : ℍ, Y < τ₂.im → C < τ₁.im * τ₂.im → aux_sym_10519 τ₁ ≠ aux_sym_10519 τ₂ →
      R τ₁ τ₂ = complexDef_141 c ψ m₀ N₀ τ₁ τ₂ := by
    intro τ₁ τ₂ h_step_2773 hτ aux_sym_8036
    have hy := τ₂.im_pos
    have hB : 0 ≤ C / τ₂.im := div_nonneg aux_sym_9176 hy.le
    have hreg : ∀ z : ℂ, C / τ₂.im < z.im ↔ C < z.im * τ₂.im := fun z => div_lt_iff₀ hy
    have h_step_25699 : {z : ℂ | C / τ₂.im < z.im} ⊆ {z : ℂ | 0 < z.im} :=
      fun z hz => lt_of_le_of_lt hB hz
    have hS : DifferentiableOn ℂ (fun z => complexExpDef_6 c ψ m₀ (ofComplex z) τ₂)
        {z | C / τ₂.im < z.im} :=
      (hC₁ τ₂).mono fun z hz => lt_of_le_of_lt h_step_43606 ((hreg z).mp hz)
    have hr := (UpperHalfPlane.mdifferentiable_iff.mp (h₁ τ₂)).mono h_step_25699
    have hd : DifferentiableOn ℂ (fun z => aux_sym_10519 (ofComplex z) - aux_sym_10519 τ₂) {z | 0 < z.im} :=
      hj.sub (differentiableOn_const _)
    obtain ⟨τ₀, h_step_13602⟩ := ne_of_complex_lem_4 (aux_sym_10519 τ₂)
    have key := eq_of_complex_deriv_lem_27 (Y := Y) (e := finsetSumDef_80 c ψ m₀) hB hr
      (complex_deriv_lem_125 (N₀ := N₀) h_step_25699 τ₂ hS) hd
      ⟨τ₀, τ₀.im_pos, by simpa [ofComplex_apply] using sub_ne_zero.mpr h_step_13602⟩
      (fun z h_step_31160 h_step_8591 h_step_43703 => by
        have h_step_18726 : 0 < z.im := lt_of_le_of_lt hB h_step_31160
        have := hY (ofComplex z) τ₂ (by rwa [eq_of_complex_lem_879 h_step_18726]) h_step_2773 (sub_ne_zero.mp h_step_43703)
        simpa only [Function.comp_apply, aux_lem_32888] using this)
      (z := τ₁) ((hreg _).mpr hτ) (by simpa [ofComplex_apply] using sub_ne_zero.mpr aux_sym_8036)
    simpa only [Function.comp_apply, ofComplex_apply, aux_lem_32888] using key
  refine ⟨C, fun τ₁ τ₂ hτ aux_sym_8036 => ?_⟩
  have hy := τ₁.im_pos
  have hB : 0 ≤ C / τ₁.im := div_nonneg aux_sym_9176 hy.le
  have hreg : ∀ z : ℂ, C / τ₁.im < z.im ↔ C < τ₁.im * z.im := fun z => div_lt_iff₀' hy
  have h_step_25699 : {z : ℂ | C / τ₁.im < z.im} ⊆ {z : ℂ | 0 < z.im} :=
    fun z hz => lt_of_le_of_lt hB hz
  have hS : DifferentiableOn ℂ (fun z => complexExpDef_6 c ψ m₀ τ₁ (ofComplex z))
      {z | C / τ₁.im < z.im} :=
    (hC₂ τ₁).mono fun z hz => lt_of_le_of_lt h_step_30673 ((hreg z).mp hz)
  have hr := (UpperHalfPlane.mdifferentiable_iff.mp (h₂ τ₁)).mono h_step_25699
  have hd : DifferentiableOn ℂ (fun z => aux_sym_10519 τ₁ - aux_sym_10519 (ofComplex z)) {z | 0 < z.im} :=
    (differentiableOn_const _).sub hj
  obtain ⟨τ₀, h_step_13602⟩ := ne_of_complex_lem_4 (aux_sym_10519 τ₁)
  have key := eq_of_complex_deriv_lem_27 (Y := Y) (e := finsetSumDef_80 c ψ m₀) hB hr
    (complex_deriv_lem_196 (N₀ := N₀) h_step_25699 τ₁ hS) hd
    ⟨τ₀, τ₀.im_pos, by simpa [ofComplex_apply] using sub_ne_zero.mpr (Ne.symm h_step_13602)⟩
    (fun z h_step_31160 h_step_8591 h_step_43703 => by
      have h_step_18726 : 0 < z.im := lt_of_le_of_lt hB h_step_31160
      have := step τ₁ (ofComplex z) (by rwa [eq_of_complex_lem_879 h_step_18726])
        (by rw [eq_of_complex_lem_879 h_step_18726]; exact (hreg z).mp h_step_31160) (sub_ne_zero.mp h_step_43703)
      simpa only [Function.comp_apply, aux_lem_32888] using this)
    (z := τ₂) ((hreg _).mpr hτ) (by simpa [ofComplex_apply] using sub_ne_zero.mpr aux_sym_8036)
  simpa only [Function.comp_apply, ofComplex_apply, aux_lem_32888] using key

end AuxNs3019
