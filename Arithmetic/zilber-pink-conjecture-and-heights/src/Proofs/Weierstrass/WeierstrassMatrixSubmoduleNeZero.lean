import Mathlib
import Proofs.Weierstrass.WeierstrassComplexAnalytic
import Proofs.Polynomial.PolyMatrixSubmodule2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.J.AuxNs2599

open UpperHalfPlane ModularForm
open scoped MatrixGroups

noncomputable section

theorem aux_ne_zero_lem_498 : (60 * (2 * riemannZeta 4)) ^ 3 = 27 * (140 * (2 * riemannZeta 6)) ^ 2 ∧
    140 * (2 * riemannZeta 6) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · rw [riemannZeta_four, aux_sym_8266.aux_sym_6392.PolyMatrixNs14.complex_eq_lem_628]
    ring
  · rw [aux_sym_8266.aux_sym_6392.PolyMatrixNs14.complex_eq_lem_628]
    have hπ : ((Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (by norm_num)
      (mul_ne_zero (by norm_num) (div_ne_zero (pow_ne_zero 6 hπ) (by norm_num)))

theorem ne_zero_of_complex_lem_81 (τ : ℍ) (h : 0 < ((τ : ℂ) / 1).im) :
    (aux_sym_8266.aux_sym_6392.PolyMatrixNs14.complexDef_625 1 τ h).g₂ ^ 3 - 27 * (aux_sym_8266.aux_sym_6392.PolyMatrixNs14.complexDef_625 1 τ h).g₃ ^ 2 ≠ 0 ∧
      aux_sym_1422.P.aux_sym_3518 (aux_sym_8266.aux_sym_6392.PolyMatrixNs14.complexDef_625 1 τ h) = aux_sym_1422.aux_sym_8934 τ := by
  obtain ⟨hα, hβ⟩ := aux_ne_zero_lem_498
  set α : ℂ := 60 * (2 * riemannZeta 4) with h_step_15877
  set β : ℂ := 140 * (2 * riemannZeta 6) with h_step_28129
  have hG := aux_sym_8266.aux_sym_6392.aux_lem_7643 (aux_sym_8266.aux_sym_6392.PolyMatrixNs14.complexDef_625 1 τ h) τ rfl rfl
  have hA : (aux_sym_8266.aux_sym_6392.PolyMatrixNs14.complexDef_625 1 τ h).g₂ = α * E₄ τ := by
    rw [PeriodPair.g₂, hG.1, h_step_15877]
    ring
  have hB : (aux_sym_8266.aux_sym_6392.PolyMatrixNs14.complexDef_625 1 τ h).g₃ = β * E₆ τ := by
    rw [PeriodPair.g₃, hG.2, h_step_28129]
    ring
  have aux_sym_10106 : E₆ τ ^ 2 = E₄ τ ^ 3 - 1728 * discriminant τ := by
    rw [discriminant_eq_E₄_cube_sub_E₆_sq]
    ring
  have hΔ := discriminant_ne_zero τ
  have hd : (α * E₄ τ) ^ 3 - 27 * (β * E₆ τ) ^ 2 = 27 * 1728 * β ^ 2 * discriminant τ := by
    linear_combination E₄ τ ^ 3 * hα - 27 * β ^ 2 * aux_sym_10106
  have aux_sym_6653 : 27 * 1728 * β ^ 2 * discriminant τ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hβ)) hΔ
  refine ⟨by rw [hA, hB, hd]; exact aux_sym_6653, ?_⟩
  rw [aux_sym_1422.P.aux_sym_3518, hA, hB, hd, aux_sym_1422.aux_sym_8934, div_eq_div_iff aux_sym_6653 hΔ]
  linear_combination 1728 * E₄ τ ^ 3 * discriminant τ * hα

theorem aux_lem_14300 (L L' : PeriodPair) (s : ℂ) (hs : s ≠ 0) (h1 : L'.ω₁ = s * L.ω₁)
    (h2 : L'.ω₂ = s * L.ω₂) :
    L'.g₂ ^ 3 - 27 * L'.g₃ ^ 2 = s⁻¹ ^ 12 * (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) ∧
      aux_sym_1422.P.aux_sym_3518 L' = aux_sym_1422.P.aux_sym_3518 L := by
  obtain ⟨e2, aux_sym_7858⟩ := aux_sym_8266.aux_sym_6392.aux_lem_6286 L L' s hs h1 h2
  have hu : s⁻¹ ^ 12 ≠ 0 := pow_ne_zero _ (inv_ne_zero hs)
  refine ⟨by rw [e2, aux_sym_7858]; ring, ?_⟩
  rw [aux_sym_1422.P.aux_sym_3518, aux_sym_1422.P.aux_sym_3518, e2, aux_sym_7858,
    show 1728 * (s⁻¹ ^ 4 * L.g₂) ^ 3 = s⁻¹ ^ 12 * (1728 * L.g₂ ^ 3) by ring,
    show (s⁻¹ ^ 4 * L.g₂) ^ 3 - 27 * (s⁻¹ ^ 6 * L.g₃) ^ 2 =
      s⁻¹ ^ 12 * (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) by ring,
    mul_div_mul_left _ _ hu]

theorem aux_ne_zero_lem_1085 (L : PeriodPair) (h : 0 < (L.ω₂ / L.ω₁).im) :
    L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0 ∧ aux_sym_1422.P.aux_sym_3518 L = aux_sym_1422.aux_sym_5590 (L.ω₂ / L.ω₁) := by
  have h1 := aux_sym_8266.aux_sym_6392.PolyMatrixNs14.aux_ne_zero_lem_702 L
  let τ : ℍ := ⟨L.ω₂ / L.ω₁, h⟩
  have hτ : 0 < ((τ : ℂ) / 1).im := by
    rw [div_one]
    exact τ.im_pos
  obtain ⟨hd, hj⟩ := ne_zero_of_complex_lem_81 τ hτ
  obtain ⟨sd, sj⟩ := aux_lem_14300 (aux_sym_8266.aux_sym_6392.PolyMatrixNs14.complexDef_625 1 τ hτ) L L.ω₁ h1
    (show L.ω₁ = L.ω₁ * 1 by ring) (show L.ω₂ = L.ω₁ * (L.ω₂ / L.ω₁) by field_simp)
  refine ⟨by rw [sd]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h1)) hd, ?_⟩
  rw [sj, hj]
  exact (aux_sym_1422.complex_eq_lem_22 τ).symm

theorem aux_eq_lem_2826 (L L' : PeriodPair) (h : L.lattice = L'.lattice) : L.g₂ = L'.g₂ ∧ L.g₃ = L'.g₃ := by
  refine ⟨?_, ?_⟩
  · rw [PeriodPair.g₂, PeriodPair.g₂, aux_sym_8266.aux_sym_6392.PolyMatrixNs14.aux_eq_lem_13395 L L' h]
  · rw [PeriodPair.g₃, PeriodPair.g₃, aux_sym_8266.aux_sym_6392.PolyMatrixNs14.aux_eq_lem_13395 L L' h]

theorem aux_sym_2307 (L : PeriodPair) : L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0 := by
  obtain ⟨L', hL, hpos⟩ := aux_sym_8266.aux_sym_6392.PolyMatrixNs14.aux_lt_lem_8 L
  obtain ⟨e2, aux_sym_7858⟩ := aux_eq_lem_2826 L L' hL.symm
  rw [e2, aux_sym_7858]
  exact (aux_ne_zero_lem_1085 L' hpos).1

theorem eq_of_complex_lem_352 (L : PeriodPair) (l : ℂ) (h : aux_sym_8266.aux_sym_6392.aux_sym_1134 L (aux_sym_8266.aux_decl_67 l) = aux_sym_8266.f l) :
    aux_sym_1422.P.aux_sym_3518 L = (aux_sym_8266.aux_sym_7379 l).c₄ ^ 3 / (aux_sym_8266.aux_sym_7379 l).Δ := by
  rw [← aux_sym_8266.aux_sym_6392.U.eq_of_complex_lem_876 L l h]
  have hc : (aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_29 L (aux_sym_8266.aux_decl_67 l)).c₄ = 12 * L.g₂ := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_29]
    ring
  have hD : (aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_29 L (aux_sym_8266.aux_decl_67 l)).Δ = L.g₂ ^ 3 - 27 * L.g₃ ^ 2 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_29]
    ring
  rw [hc, hD, aux_sym_1422.P.aux_sym_3518]
  ring

theorem complex_ne_zero_lem_92 (L L' : PeriodPair) (hj : aux_sym_1422.P.aux_sym_3518 L = aux_sym_1422.P.aux_sym_3518 L') :
    ∃ s : ℂ, s ≠ 0 ∧ (L'.lattice : Set ℂ) = (fun z => s * z) '' (L.lattice : Set ℂ) := by
  obtain ⟨L1, aux_sym_9303, hpos⟩ := aux_sym_8266.aux_sym_6392.PolyMatrixNs14.aux_lt_lem_8 L
  obtain ⟨e2, aux_sym_7858⟩ := aux_eq_lem_2826 L L1 aux_sym_9303.symm
  have hA := aux_sym_2307 L1
  have ha := aux_sym_2307 L'
  have hr : L1.g₂ ^ 3 * L'.g₃ ^ 2 = L'.g₂ ^ 3 * L1.g₃ ^ 2 := by
    have h0 := hj
    rw [aux_sym_1422.P.aux_sym_3518, aux_sym_1422.P.aux_sym_3518, e2, aux_sym_7858, div_eq_div_iff hA ha] at h0
    linear_combination (-1 / 46656 : ℂ) * h0
  obtain ⟨s, hs, aux_sym_4074, h_step_49251⟩ := aux_sym_8266.aux_sym_6392.PolyMatrixNs14.complex_ne_zero_lem_22 _ _ _ _
    (fun h => hA (sub_eq_zero.mpr h)) (fun h => ha (sub_eq_zero.mpr h)) hr
  have hp : 0 < ((s * L1.ω₂) / (s * L1.ω₁)).im := by
    rw [mul_div_mul_left _ _ hs]
    exact hpos
  obtain ⟨f2, aux_sym_2616⟩ := aux_sym_8266.aux_sym_6392.aux_lem_6286 L1 (aux_sym_8266.aux_sym_6392.PolyMatrixNs14.complexDef_625 _ _ hp) s hs rfl rfl
  have h_step_6662 : (aux_sym_8266.aux_sym_6392.PolyMatrixNs14.complexDef_625 _ _ hp).lattice = L'.lattice :=
    aux_sym_1422.J.aux_lem_2451 _ L' (by rw [f2, aux_sym_4074]) (by rw [aux_sym_2616, h_step_49251])
  refine ⟨s, hs, ?_⟩
  rw [← h_step_6662, ← aux_sym_9303]
  have aux_sym_5060 : (aux_sym_8266.aux_sym_6392.PolyMatrixNs14.complexDef_625 _ _ hp).lattice =
      L1.lattice.map (LinearMap.mulLeft ℤ s) := by
    rw [PeriodPair.lattice, PeriodPair.lattice, Submodule.map_span, Set.image_pair]
    rfl
  rw [aux_sym_5060, Submodule.map_coe]
  rfl

theorem eq_zero_of_complex_lem_110 (τ : ℍ) {a b : ℤ} (h : (a : ℂ) * (τ : ℂ) + b = 0) : a = 0 ∧ b = 0 := by
  have aux_sym_6739 := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im] at aux_sym_6739
  have ha : a = 0 := by
    rcases mul_eq_zero.mp aux_sym_6739 with h1 | h1
    · exact_mod_cast h1
    · exact absurd h1 (ne_of_gt τ.im_pos)
  refine ⟨ha, ?_⟩
  rw [ha] at h
  simpa using h

theorem aux_lem_20309 : aux_sym_1422.P.auxDef_10666 := by
  intro τ τ' hj
  have hτ : 0 < ((τ : ℂ) / 1).im := by
    rw [div_one]
    exact τ.im_pos
  have hτ' : 0 < ((τ' : ℂ) / 1).im := by
    rw [div_one]
    exact τ'.im_pos
  obtain ⟨s, hs, hL⟩ := complex_ne_zero_lem_92 (aux_sym_8266.aux_sym_6392.PolyMatrixNs14.complexDef_625 1 τ hτ)
    (aux_sym_8266.aux_sym_6392.PolyMatrixNs14.complexDef_625 1 τ' hτ') (by rw [(ne_zero_of_complex_lem_81 τ hτ).2, (ne_zero_of_complex_lem_81 τ' hτ').2, hj])
  have m1 : (1 : ℂ) ∈ (fun z => s * z) '' ((aux_sym_8266.aux_sym_6392.PolyMatrixNs14.complexDef_625 1 τ hτ).lattice : Set ℂ) := by
    rw [← hL]
    exact PeriodPair.ω₁_mem_lattice _
  have aux_sym_1112 : (τ' : ℂ) ∈ (fun z => s * z) '' ((aux_sym_8266.aux_sym_6392.PolyMatrixNs14.complexDef_625 1 τ hτ).lattice : Set ℂ) := by
    rw [← hL]
    exact PeriodPair.ω₂_mem_lattice _
  have aux_sym_9946 : s ∈ ((aux_sym_8266.aux_sym_6392.PolyMatrixNs14.complexDef_625 1 τ' hτ').lattice : Set ℂ) := by
    rw [hL]
    exact ⟨1, PeriodPair.ω₁_mem_lattice _, mul_one s⟩
  have aux_sym_3185 : s * (τ : ℂ) ∈ ((aux_sym_8266.aux_sym_6392.PolyMatrixNs14.complexDef_625 1 τ' hτ').lattice : Set ℂ) := by
    rw [hL]
    exact ⟨τ, PeriodPair.ω₂_mem_lattice _, rfl⟩
  obtain ⟨x1, hx1, e1⟩ := m1
  obtain ⟨aux_sym_9368, hx2, e2⟩ := aux_sym_1112
  obtain ⟨p, q, hpq⟩ := PeriodPair.mem_lattice.mp hx1
  obtain ⟨r, t, aux_sym_1417⟩ := PeriodPair.mem_lattice.mp hx2
  obtain ⟨h_step_11073, n1, h3⟩ := PeriodPair.mem_lattice.mp aux_sym_9946
  obtain ⟨h_step_52644, aux_sym_6544, h4⟩ := PeriodPair.mem_lattice.mp aux_sym_3185
  change (p : ℂ) * 1 + q * τ = x1 at hpq
  change (r : ℂ) * 1 + t * τ = aux_sym_9368 at aux_sym_1417
  change (h_step_11073 : ℂ) * 1 + n1 * τ' = s at h3
  change (h_step_52644 : ℂ) * 1 + aux_sym_6544 * τ' = s * τ at h4
  have aux_sym_10280 : s * ((p : ℂ) + q * τ) = 1 := by rw [← e1, ← hpq, mul_one]
  have E2 : s * ((r : ℂ) + t * τ) = τ' := by rw [← e2, ← aux_sym_1417, mul_one]
  have aux_sym_7635 := eq_zero_of_complex_lem_110 τ' (a := r * n1 + t * aux_sym_6544 - 1) (b := r * h_step_11073 + t * h_step_52644) (by
    push_cast
    linear_combination (r : ℂ) * h3 + (t : ℂ) * h4 + E2)
  have aux_sym_4725 := eq_zero_of_complex_lem_110 τ' (a := p * n1 + q * aux_sym_6544) (b := p * h_step_11073 + q * h_step_52644 - 1) (by
    push_cast
    linear_combination (p : ℂ) * h3 + (q : ℂ) * h4 + aux_sym_10280)
  have aux_sym_6395 : (t * p - r * q) * (aux_sym_6544 * h_step_11073 - h_step_52644 * n1) = 1 := by
    have ha : r * n1 + t * aux_sym_6544 = 1 := by linarith [aux_sym_7635.1]
    have hb : r * h_step_11073 + t * h_step_52644 = 0 := aux_sym_7635.2
    have hc : p * n1 + q * aux_sym_6544 = 0 := aux_sym_4725.1
    have hd : p * h_step_11073 + q * h_step_52644 = 1 := by linarith [aux_sym_4725.2]
    linear_combination (p * h_step_11073 + q * h_step_52644) * ha + hd - (r * h_step_11073 + t * h_step_52644) * hc
  have aux_sym_6094 : t * p - r * q = 1 ∨ t * p - r * q = -1 :=
    Int.eq_one_or_neg_one_of_mul_eq_one aux_sym_6395
  have key : (τ' : ℂ) * ((p : ℂ) + q * τ) = r + t * τ := by
    linear_combination ((r : ℂ) + t * τ) * aux_sym_10280 - ((p : ℂ) + q * τ) * E2
  have h_step_28792 := congrArg Complex.re key
  have aux_sym_4802 := congrArg Complex.im key
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.intCast_re,
    Complex.intCast_im, zero_mul, sub_zero, add_zero, UpperHalfPlane.coe_re,
    UpperHalfPlane.coe_im] at h_step_28792 aux_sym_4802
  have hsq : τ'.im * (((p : ℝ) + q * τ.re) ^ 2 + (q * τ.im) ^ 2) = ((t : ℝ) * p - r * q) * τ.im := by
    linear_combination ((p : ℝ) + q * τ.re) * aux_sym_4802 - (q : ℝ) * τ.im * h_step_28792
  have h_step_25974 : t * p - r * q = 1 := by
    rcases aux_sym_6094 with h | h
    · exact h
    · exfalso
      have hr : ((t : ℝ) * p - r * q) = -1 := by exact_mod_cast h
      rw [hr] at hsq
      have := τ.im_pos
      have := τ'.im_pos
      nlinarith [sq_nonneg ((p : ℝ) + q * τ.re), sq_nonneg ((q : ℝ) * τ.im)]
  have hw : (p : ℂ) + q * τ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at aux_sym_10280
    exact zero_ne_one aux_sym_10280
  let γ : SL(2, ℤ) := ⟨!![t, r; q, p], by rw [Matrix.det_fin_two_of]; exact h_step_25974⟩
  refine ⟨γ, UpperHalfPlane.ext ?_⟩
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [γ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq, eq_intCast,
    Complex.ofReal_intCast]
  rw [eq_div_iff (by rw [add_comm]; exact hw)]
  linear_combination key

theorem aux_lem_13926 : aux_sym_1422.P.complexDef_480 :=
  ⟨fun L h => (aux_ne_zero_lem_1085 L h).2, eq_of_complex_lem_352, complex_ne_zero_lem_92⟩

end

end aux_sym_1422.J.AuxNs2599

namespace aux_sym_1422.J

theorem aux_lem_24236 : aux_sym_1422.P.complexDef_480 := AuxNs2599.aux_lem_13926

theorem aux_lem_28575 : aux_sym_1422.P.auxDef_10666 := AuxNs2599.aux_lem_20309

theorem aux_lem_28178 : aux_sym_1422.P.aux_sym_8014 := ⟨aux_lem_2451, aux_lem_24236, aux_lem_28575⟩

end aux_sym_1422.J
