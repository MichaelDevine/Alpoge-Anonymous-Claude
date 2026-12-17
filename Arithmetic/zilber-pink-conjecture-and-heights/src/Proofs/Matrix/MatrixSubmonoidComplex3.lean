import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixTrace2
import Proofs.Matrix.MatrixDetLinearMap13
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_2832.aux_sym_5475
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_5475

theorem aux_lem_1130 : auxDef_2519 := by
  rintro aux_sym_3657 k hk ⟨C, hC⟩ ε hε
  let T : Set ℝ := (fun u : ℂ => ((k u).im + C) / u.im) '' AuxNs14
  have hT : BddBelow T := ⟨-C, by
    rintro _ ⟨u, hu, rfl⟩
    have := (abs_le.1 (hC u hu)).1
    rw [le_div_iff₀ hu]
    linarith⟩
  obtain ⟨_, ⟨u0, hu0, rfl⟩, h0⟩ := Real.lt_sInf_add_pos (s := T) ⟨_, I, by simp [AuxNs14], rfl⟩ (show 0 < ε / 11 by positivity)
  set c := sInf T with hc
  have aux_sym_3129 : 0 < u0.im := hu0
  have h1 : ∀ u ∈ AuxNs14, c * u.im ≤ (k u).im + C := fun u hu => (le_div_iff₀ hu).1 (csInf_le hT ⟨u, hu, rfl⟩)
  rw [div_lt_iff₀ aux_sym_3129] at h0
  let f : ℂ → ℂ := fun u => k u - c * u + (C + ε / 11 * u0.im : ℝ) * I
  have aux_sym_8919 : ∀ u, (f u).re = (k u).re - c * u.re := fun u => by simp [f]
  have aux_sym_6739 : ∀ u, (f u).im = (k u).im - c * u.im + (C + ε / 11 * u0.im) := fun u => by simp [f]
  have hm : Set.MapsTo (fun z : ℂ => u0.re + u0.im * z) AuxNs14 AuxNs14 := fun z hz => by
    simpa [AuxNs14] using mul_pos aux_sym_3129 hz
  have h2 := aux_sym_3657 (fun z => f (u0.re + u0.im * z))
    (DifferentiableOn.comp (g := f) ((hk.sub (by fun_prop)).add_const _) (by fun_prop) hm) fun z hz => by
      have := h1 _ (hm hz)
      have h3 : 0 < ε / 11 * u0.im := by positivity
      show 0 < (f _).im
      rw [aux_sym_6739]
      linarith
  refine ⟨max (1 + |u0.re| + u0.im) ((|(f u0).re| + |c|) / (ε / 11)), fun u hx hy => ?_⟩
  have a1 := (le_max_left _ _).trans hy
  have a2 := (div_le_iff₀ (by positivity)).1 ((le_max_right _ _).trans hy)
  have a0 := abs_nonneg u0.re
  have aux_sym_2778 : 0 < u.im := by linarith
  have hz : ((u - u0.re) / u0.im).im = u.im / u0.im := by simp [div_ofReal_im]
  have h3 := (h2 ((u - u0.re) / u0.im) (by
    show (0 : ℝ) < im _
    rw [hz]
    positivity)).2
  have y2 : (u0.im : ℂ) ≠ 0 := by exact_mod_cast aux_sym_3129.ne'
  simp only [mul_div_cancel₀ _ y2, add_sub_cancel, re_add_im] at h3
  have h4 : aux_sym_10288 ((u - u0.re) / u0.im) ≤ 5 * u.im / u0.im := by
    have aux_sym_8407 : (u.re - u0.re) ^ 2 ≤ u.im ^ 2 := sq_le_sq' (by linarith [(abs_le.1 hx).1, le_abs_self u0.re])
      (by linarith [(abs_le.1 hx).2, neg_abs_le u0.re])
    rw [aux_sym_10288, hz, Complex.sq_norm, normSq_apply]
    simp only [add_re, add_im, hz, div_ofReal_re, sub_re, ofReal_re, I_re, I_im, add_zero]
    field_simp
    nlinarith
  have h5 : 0 ≤ (f u0).im := by
    have := h1 u0 hu0
    have h3 : 0 < ε / 11 * u0.im := by positivity
    rw [aux_sym_6739]
    linarith
  have aux_sym_10106 : |(f u).re - (f u0).re| ≤ 10 * (ε / 11 * u.im) := by
    refine le_trans ?_ (h3.trans ((mul_le_mul h4 (show _ ≤ 2 * (ε / 11 * u0.im) by rw [aux_sym_6739]; linarith) h5
      (by positivity)).trans_eq (by field_simp; norm_num)))
    simpa using abs_re_le_norm (f u - (starRingEnd ℂ) (f u0))
  have h7 : |c * u.re| ≤ |c| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hx
  rw [aux_sym_8919 u, abs_le] at aux_sym_10106
  rw [abs_le] at h7 ⊢
  constructor <;> linarith [le_abs_self (f u0).re, neg_abs_le (f u0).re]

theorem aux_le_lem_10672 {u : ℂ} (hu : u ∈ AuxNs14) : 1 ≤ aux_sym_10288 u := by
  have h : 0 < u.im := hu
  rw [aux_sym_10288, le_div_iff₀ h, Complex.sq_norm, normSq_apply]
  simp only [add_re, add_im, I_re, I_im]
  nlinarith [mul_self_nonneg (u.re + 0)]

variable {g : ℕ}

theorem complex_norm_le_lem_20 (aux_sym_3657 : complexDerivNormDef_19) {β : ℂ → complexDef_360 g} (hβ : AnalyticOnNhd ℂ β AuxNs14) (hm : Set.MapsTo β AuxNs14 (aux_sym_7103 g))
    (m : Fin g → ℝ) (h0 : m ≠ 0) {u : ℂ} (hu : u ∈ AuxNs14) :
    m ⬝ᵥ (sym (β I)).map im *ᵥ m ≤ aux_sym_10288 u * (m ⬝ᵥ (sym (β u)).map im *ᵥ m) ∧
      ‖∑ i, ∑ j, (m i : ℂ) * (sym (β u) i j * m j)‖ ≤ 2 * ‖∑ i, ∑ j, (m i : ℂ) * (sym (β I) i j * m j)‖ * aux_sym_10288 u := by
  have aux_sym_6739 : ∀ τ : aux_sym_3628 g, (∑ i, ∑ j, (m i : ℂ) * (τ i j * m j)).im = m ⬝ᵥ τ.map im *ᵥ m := fun τ => by
    simp [dotProduct, mulVec, Finset.mul_sum]
  obtain ⟨h1, h2⟩ := aux_sym_3657 (fun z => ∑ i, ∑ j, (m i : ℂ) * (sym (β z) i j * m j))
    (DifferentiableOn.fun_sum fun i _ => DifferentiableOn.fun_sum fun j _ z hz =>
      (((complex_analytic_lem_51 (hβ z hz) i j).differentiableAt.mul_const _).const_mul _).differentiableWithinAt)
    (fun z hz => by
      show (0 : ℝ) < im _
      rw [aux_sym_6739]
      simpa using (hm hz).2.dotProduct_mulVec_pos h0) u hu
  have hk := aux_le_lem_10672 hu
  refine ⟨by rwa [aux_sym_6739, aux_sym_6739, div_le_iff₀' (by linarith)] at h1, ?_⟩
  set a := ∑ i, ∑ j, (m i : ℂ) * (sym (β I) i j * m j)
  have h3 := norm_le_norm_sub_add _ ((starRingEnd ℂ) a) |>.trans (add_le_add h2 (Complex.norm_conj a).le)
  nlinarith [im_le_norm a, norm_nonneg a]

theorem le_of_matrix_lem_85 {Y aux_sym_3415 : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) (h_step_33655 : aux_sym_3415.PosDef) {κ : ℝ} (hκ : 0 < κ)
    (h : ∀ m, m ≠ 0 → m ⬝ᵥ aux_sym_3415 *ᵥ m ≤ κ * (m ⬝ᵥ Y *ᵥ m)) (i : Fin g) : Y⁻¹ i i ≤ κ * aux_sym_3415⁻¹ i i := by
  have e : ∀ Z : Matrix (Fin g) (Fin g) ℝ, Z.PosDef → Z *ᵥ (fun j => Z⁻¹ j i) = Pi.single i 1 := fun Z aux_sym_5944 => by
    funext j
    have := congrFun (congrFun (mul_nonsing_inv Z aux_sym_5944.det_pos.ne'.isUnit) j) i
    rw [one_apply] at this
    rw [Pi.single_apply]
    exact this
  have h1 := h (fun j => Y⁻¹ j i) fun h0 => hY.inv.diag_pos.ne' (congrFun h0 i)
  have h2 := h_step_33655.posSemidef.dotProduct_mulVec_nonneg ((fun j => Y⁻¹ j i) - κ • fun j => aux_sym_3415⁻¹ j i)
  have h3 : (fun j => aux_sym_3415⁻¹ j i) ⬝ᵥ aux_sym_3415 *ᵥ (fun j => Y⁻¹ j i) = Y⁻¹ i i := by
    rw [dotProduct_mulVec, ← mulVec_transpose, show aux_sym_3415ᵀ = aux_sym_3415 from h_step_33655.1.eq, e aux_sym_3415 h_step_33655, single_dotProduct, one_mul]
  rw [e Y hY, dotProduct_single, mul_one] at h1
  simp only [star_trivial, mulVec_sub, mulVec_smul, e aux_sym_3415 h_step_33655, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, h3, dotProduct_single, smul_eq_mul, mul_one, Pi.sub_apply, Pi.smul_apply] at h2
  exact le_of_mul_le_mul_left (by linarith) hκ

theorem le_of_matrix_lem_152 {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℝ} (hH : H.PosDef) (i j : n) :
    |H i j| ≤ H i i + H j j := by
  have h1 := hH.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have h2 := hH.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  have h3 : H j i = H i j := hH.1.apply i j
  have h4 := hH.diag_pos (i := i)
  have h5 := hH.diag_pos (i := j)
  simp only [star_trivial, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, single_dotProduct, one_mul,
    mulVec_single_one, Pi.add_apply, Pi.sub_apply, col_apply] at h1 h2
  rw [abs_le]
  constructor <;> linarith

theorem aux_lem_18670 : auxDef_12771 := by
  intro aux_sym_7167 aux_sym_4350 aux_sym_725 aux_sym_3657 g β hβ hm
  have hI : I ∈ AuxNs14 := by simp [AuxNs14]
  have low : ∀ β : ℂ → complexDef_360 g, AnalyticOnNhd ℂ β AuxNs14 → Set.MapsTo β AuxNs14 (aux_sym_7103 g) → ∀ u ∈ AuxNs14, ∀ i,
      aux_sym_10930 (β u) (.inr i) (.inl i) ≤ aux_sym_10288 u * aux_sym_10930 (β I) (.inr i) (.inl i) := fun β hβ hm u hu i =>
    le_of_matrix_lem_85 (hm hu).2 (hm hI).2 (by linarith [aux_le_lem_10672 hu]) (fun m h0 => (complex_norm_le_lem_20 aux_sym_3657 hβ hm m h0 hu).1) i
  let γ : aux_sym_5458 g := SymplecticGroup.symJ (Fin g) ℤ
  have aux_sym_5952 : aux_sym_2041 ℝ γ = Matrix.J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [γ, aux_sym_2041, Matrix.J, one_apply]
  have hJ' : aux_sym_2041 ℝ γ⁻¹ = -Matrix.J (Fin g) ℝ := by
    have h1 : aux_sym_2041 ℝ γ * aux_sym_2041 ℝ γ⁻¹ = 1 := by
      have := (Matrix.map_mul (f := Int.castRingHom ℝ) (L := γ.1) (M := (γ⁻¹).1)).symm
      rw [← Submonoid.coe_mul, mul_inv_cancel] at this
      exact this.trans (Matrix.map_one _ (map_zero _) (map_one _))
    rw [← Matrix.inv_eq_right_inv h1, aux_sym_5952, J_inv]
  let H : ℂ → AuxNs196 g ℝ := fun u => -(Matrix.J (Fin g) ℝ * aux_sym_10930 (β u))
  have e1 : ∀ u i b, H u (.inl i) b = aux_sym_10930 (β u) (.inr i) b := fun u i b => by
    simp [H, Matrix.mul_apply, Matrix.J, one_apply]
  have e2 : ∀ u i b, H u (.inr i) b = -aux_sym_10930 (β u) (.inl i) b := fun u i b => by
    simp [H, Matrix.mul_apply, Matrix.J, one_apply]
  have aux_sym_7858 : ∀ u ∈ AuxNs14, ∀ i, aux_sym_10930 (auxDef_2809 γ (β u)) (.inr i) (.inl i) = H u (.inr i) (.inr i) := fun u hu i => by
    rw [((aux_sym_725 g).2.2 γ).2 _ (hm hu), auxDef_13176, aux_sym_5952, hJ', e2]
    simp [Matrix.mul_apply, Matrix.J, one_apply]
  have hd : ∀ u ∈ AuxNs14, ∀ a, H u a a ≤ aux_sym_10288 u * H I a a := by
    rintro u hu (i | i)
    · rw [e1, e1]
      exact low β hβ hm u hu i
    · rw [← aux_sym_7858 u hu, ← aux_sym_7858 I hI]
      exact low _ (((aux_sym_725 g).2.2 γ).1.comp hβ hm) (fun z hz => ((aux_sym_4350 g).2.2.2 γ _ (hm hz)).2.1) u hu i
  have A : ∀ p, ∃ C : ℝ, ∀ u ∈ AuxNs14, ‖β u p‖ ≤ C * aux_sym_10288 u := fun p => by
    have aux_sym_5331 : ∀ (τ : aux_sym_3628 g) (a b : Fin g), ∑ i, ∑ j, ((Pi.single a 1 + Pi.single b 1 : Fin g → ℝ) i : ℂ) *
        (τ i j * (Pi.single a 1 + Pi.single b 1 : Fin g → ℝ) j) = τ a a + τ a b + (τ b a + τ b b) := fun τ a b => by
      simp [Pi.single_apply, apply_ite ofReal, add_mul, mul_add, Finset.sum_add_distrib]
      ring
    have F : ∀ a b : Fin g, ∃ C : ℝ, ∀ u ∈ AuxNs14,
        ‖sym (β u) a a + sym (β u) a b + (sym (β u) b a + sym (β u) b b)‖ ≤ C * aux_sym_10288 u := fun a b =>
      ⟨_, fun u hu => aux_sym_5331 _ a b ▸ (complex_norm_le_lem_20 aux_sym_3657 hβ hm _ (fun h => by
        have := congrFun h a
        simp only [Pi.add_apply, Pi.single_apply, if_true, Pi.zero_apply] at this
        split_ifs at this <;> norm_num at this) hu).2⟩
    obtain ⟨C1, h1⟩ := F p.1.1 p.1.2
    obtain ⟨aux_sym_2246, h2⟩ := F p.1.1 p.1.1
    obtain ⟨aux_sym_6164, h3⟩ := F p.1.2 p.1.2
    refine ⟨(4 * C1 + aux_sym_2246 + aux_sym_6164) / 8, fun u hu => ?_⟩
    have h4 : sym (β u) p.1.1 p.1.2 = β u p := congrFun (aux_eq_lem_569 (β u)) p
    have h5 : sym (β u) p.1.2 p.1.1 = β u p := (congrFun (congrFun (aux_eq_lem_10538 (β u)) _) _).trans h4
    have aux_sym_10106 := h1 u hu
    have h7 := h2 u hu
    have h_step_21241 := h3 u hu
    rw [h4, h5] at aux_sym_10106
    generalize sym (β u) p.1.1 p.1.1 = x, sym (β u) p.1.2 p.1.2 = y, β u p = z at *
    have h_step_256 := (norm_sub_le (4 * (x + z + (z + y)) - (x + x + (x + x))) (y + y + (y + y))).trans
      (add_le_add (norm_sub_le _ _) le_rfl)
    rw [show 4 * (x + z + (z + y)) - (x + x + (x + x)) - (y + y + (y + y)) = 8 * z by ring, norm_mul, norm_mul,
      Complex.norm_ofNat, Complex.norm_ofNat] at h_step_256
    linarith
  choose C hC using A
  obtain ⟨C1, h1⟩ := (Set.finite_range C).bddAbove
  obtain ⟨aux_sym_2246, h2⟩ := (Set.finite_range fun a => H I a a).bddAbove
  refine ⟨max C1 (2 * aux_sym_2246), fun u hu => ?_⟩
  have hk := zero_le_one.trans (aux_le_lem_10672 hu)
  have hH : ∀ a b, |H u a b| ≤ max C1 (2 * aux_sym_2246) * aux_sym_10288 u := fun a b => by
    have h3 := mul_le_mul_of_nonneg_left (h2 ⟨a, rfl⟩) hk
    have h4 := mul_le_mul_of_nonneg_left (h2 ⟨b, rfl⟩) hk
    have h5 := mul_le_mul_of_nonneg_right (le_max_right C1 (2 * aux_sym_2246)) hk
    linarith [le_of_matrix_lem_152 (H := H u) (aux_sym_7167 g _ (hm hu)).2.1.2.2 a b, hd u hu a, hd u hu b]
  refine ⟨fun p => (hC p u hu).trans (mul_le_mul_of_nonneg_right ((h1 ⟨p, rfl⟩).trans (le_max_left _ _)) hk), ?_⟩
  rintro (i | i) b
  · rw [← abs_neg, ← e2]
    exact hH _ _
  · rw [← e1]
    exact hH _ _

end aux_sym_2832.aux_sym_5475
