import Mathlib
import Proofs.Weierstrass.WeierstrassPolyMatrixEq
import Proofs.Weierstrass.WeierstrassValuationPolyLe2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.aux_sym_6392.AuxNs5462

open Polynomial WeierstrassCurve.Affine aux_sym_8266.aux_sym_6392.U

noncomputable section

theorem of_complex_lem_477 (l : ℂ) (hl : IsAlgebraic ℚ l) (h_step_17229 : l ≠ 0) (aux_sym_2961 : l ≠ 1)
    (T : (aux_sym_7379 l).toAffine.Point) (n : ℕ) (hn : 0 < n) (hT : n • T = 0) (aux_sym_4786 : T ≠ 0) :
    IsAlgebraic ℚ (aux_sym_10735 T) := by
  by_contra hx
  set R : Subring ℂ := (integralClosure ℚ ℂ).toSubring with hR
  have hxR : aux_sym_10735 T ∉ R := by
    intro hm
    exact hx (isAlgebraic_iff_isIntegral.mpr hm)
  obtain ⟨V, h_step_23143, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hxR
  have h_step_54298 : l ∈ V := h_step_23143 (show l ∈ integralClosure ℚ ℂ from isAlgebraic_iff_isIntegral.mp hl)
  have hnR : ((n : ℂ)) ∈ V := h_step_23143 (show (n : ℂ) ∈ integralClosure ℚ ℂ from
    (integralClosure ℚ ℂ).natCast_mem n)
  have aux_sym_1930 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h_step_50328 : ((n : ℂ))⁻¹ ∈ V := h_step_23143 (show ((n : ℂ))⁻¹ ∈ integralClosure ℚ ℂ by
    have : ((n : ℂ))⁻¹ = algebraMap ℚ ℂ ((n : ℚ)⁻¹) := by simp
    rw [this]; exact (integralClosure ℚ ℂ).algebraMap_mem _)
  let u : Vˣ := ⟨⟨n, hnR⟩, ⟨_, h_step_50328⟩, by ext; simp [aux_sym_1930], by ext; simp [aux_sym_1930]⟩
  have h_step_48820 : V.valuation (n : ℂ) = 1 := V.valuation_unit u
  have h_step_756 : V.valuation l ≤ 1 := (V.valuation_le_one_iff l).mpr h_step_54298
  have h := aux_sym_8266.C.aux_lem_7645 ℂ V.ValueGroup V.valuation l h_step_17229 aux_sym_2961 T n hn hT aux_sym_4786
  rw [h_step_48820, one_pow, mul_one, max_eq_left h_step_756] at h
  exact hxV ((V.valuation_le_one_iff _).mp h)

section AuxNs6813

variable (l r s m : ℂ)

theorem aux_lem_22677 (x1 aux_sym_9368 aux_sym_9616 ε L c : ℂ)
    (hQ : ∀ t, (L * t + c) ^ 2 - (t - r) ^ 2 * (t - s) = -((t - x1) * (t - aux_sym_9368) * (t - aux_sym_9616)))
    (hm : m ^ 2 = r - s) (hε : ε ^ 2 = m ^ 2) :
    (L * x1 + c - ε * (x1 - r)) * (L * aux_sym_9368 + c - ε * (aux_sym_9368 - r)) * (L * aux_sym_9616 + c - ε * (aux_sym_9616 - r)) =
      (L * r + c) ^ 3 := by
  by_cases hα : L - ε = 0
  · have hL : L = ε := by linear_combination hα
    rw [hL]; ring
  · obtain ⟨α, hα'⟩ : ∃ α, α = L - ε := ⟨_, rfl⟩
    have hα0 : α ≠ 0 := by rw [hα']; exact hα
    obtain ⟨t0, aux_sym_9449⟩ : ∃ t0, t0 = -(c + ε * r) / α := ⟨_, rfl⟩
    have hc : c = -α * t0 - ε * r := by rw [aux_sym_9449]; field_simp; ring
    have hL : L = α + ε := by rw [hα']; ring
    subst hc hL
    have h0 := hQ t0
    have key : (t0 - x1) * (t0 - aux_sym_9368) * (t0 - aux_sym_9616) = (t0 - r) ^ 3 := by
      linear_combination h0 - (t0 - r) ^ 2 * hε - (t0 - r) ^ 2 * hm
    linear_combination (-α ^ 3) * key

variable (h_step_39363 : ∀ x : ℂ, x ^ 3 + aux_decl_67 l * x ^ 2 + l * x = (x - r) ^ 2 * (x - s))
  (hd : 3 * r ^ 2 + 2 * aux_decl_67 l * r + l = 0) (hm : m ^ 2 = r - s)

include h_step_39363 in
theorem aux_eq_lem_3196 {x y : ℂ} (h : (aux_sym_7379 l).toAffine.Equation x y) : y ^ 2 = (x - r) ^ 2 * (x - s) := by
  rw [equation_iff] at h
  simp only [aux_sym_7379] at h
  rw [← h_step_39363]; linear_combination h

include h_step_39363 hd hm in
theorem ne_zero_of_complex_lem_35 {x y : ℂ} (h : (aux_sym_7379 l).toAffine.Nonsingular x y) (ε : ℂ) (hε : ε ^ 2 = m ^ 2) :
    y + ε * (x - r) ≠ 0 := by
  intro h0
  have he := aux_eq_lem_3196 l r s h_step_39363 h.1
  have hy : y = -ε * (x - r) := by linear_combination h0
  rw [hy] at he
  have hx3 : (x - r) ^ 3 = 0 := by linear_combination (-1 : ℂ) * he + (x - r) ^ 2 * hε + (x - r) ^ 2 * hm
  have hx : x = r := by have := pow_eq_zero_iff (n := 3) (by norm_num) |>.mp hx3; linear_combination this
  rw [hx, sub_self, mul_zero] at hy
  rw [hx, hy] at h
  have := (ne_zero_of_complex_lem_18 l r h).2
  apply this
  simp only [aux_decl_67] at hd
  linear_combination hd

def complexDef_28 : (aux_sym_7379 l).toAffine.Point → ℂ
  | .zero => 1
  | .some x y _ => (y - m * (x - r)) / (y + m * (x - r))

include h_step_39363 hd hm in
theorem aux_eq_lem_7460 (P Q : (aux_sym_7379 l).toAffine.Point) :
    complexDef_28 l r m (P + Q) = complexDef_28 l r m P * complexDef_28 l r m Q := by
  have hm' : (-m) ^ 2 = m ^ 2 := by ring
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · show complexDef_28 l r m (0 + Q) = complexDef_28 l r m 0 * complexDef_28 l r m Q
    rw [zero_add]; show _ = 1 * _; rw [one_mul]
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · show complexDef_28 l r m (_ + 0) = _ * complexDef_28 l r m 0
    rw [add_zero]; show _ = _ * 1; rw [mul_one]
  have d1 := ne_zero_of_complex_lem_35 l r s m h_step_39363 hd hm h₁ m rfl
  have n1 := ne_zero_of_complex_lem_35 l r s m h_step_39363 hd hm h₁ (-m) hm'
  have d2 := ne_zero_of_complex_lem_35 l r s m h_step_39363 hd hm h₂ m rfl
  have aux_sym_6544 := ne_zero_of_complex_lem_35 l r s m h_step_39363 hd hm h₂ (-m) hm'
  by_cases hxy : x₁ = x₂ ∧ y₁ = (aux_sym_7379 l).toAffine.negY x₂ y₂
  · rw [Point.add_of_Y_eq hxy.1 hxy.2]
    obtain ⟨rfl, hy⟩ := hxy
    simp only [negY, aux_sym_7379, zero_mul, sub_zero] at hy
    subst hy
    simp only [complexDef_28]
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero d1 d2)]
    ring
  · rw [Point.add_some hxy]
    have h3 := nonsingular_add h₁ h₂ hxy
    have d3 := ne_zero_of_complex_lem_35 l r s m h_step_39363 hd hm h3 m rfl
    have aux_sym_1186 := ne_zero_of_complex_lem_35 l r s m h_step_39363 hd hm h3 (-m) hm'
    have hQ := fun t => congrArg (Polynomial.eval t) (addPolynomial_slope h₁.1 h₂.1 hxy)
    have hy2 : y₂ = (aux_sym_7379 l).toAffine.slope x₁ x₂ y₁ y₂ * (x₂ - x₁) + y₁ := by
      by_cases hx : x₁ = x₂
      · have hy : y₁ ≠ (aux_sym_7379 l).toAffine.negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
        have := Y_eq_of_Y_ne h₁.1 h₂.1 hx hy
        rw [← hx, ← this]; ring
      · rw [slope_of_X_ne hx]
        have : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
        field_simp; ring
    simp only [complexDef_28]
    generalize (aux_sym_7379 l).toAffine.slope x₁ x₂ y₁ y₂ = L at d3 aux_sym_1186 hQ hy2 ⊢
    have h_step_40754 : (aux_sym_7379 l).toAffine.addY x₁ x₂ y₁ L =
        -(L * ((aux_sym_7379 l).toAffine.addX x₁ x₂ L - x₁) + y₁) := by
      simp only [addY, negY, negAddY]
      simp only [aux_sym_7379]; ring
    rw [h_step_40754] at d3 aux_sym_1186 ⊢
    generalize (aux_sym_7379 l).toAffine.addX x₁ x₂ L = x₃ at d3 aux_sym_1186 hQ ⊢
    have hQ' : ∀ t, (L * t + (y₁ - L * x₁)) ^ 2 - (t - r) ^ 2 * (t - s) =
        -((t - x₁) * (t - x₂) * (t - x₃)) := by
      intro t
      have := hQ t
      simp only [addPolynomial_eq, Cubic.toPoly, aux_sym_7379, eval_neg, eval_add, eval_mul, eval_pow,
        eval_C, eval_X, eval_sub] at this
      rw [← h_step_39363]
      linear_combination this
    have Pm := aux_lem_22677 r s m x₁ x₂ x₃ m L (y₁ - L * x₁) hQ' hm rfl
    have aux_sym_8204 := aux_lem_22677 r s m x₁ x₂ x₃ (-m) L (y₁ - L * x₁) hQ' hm hm'
    rw [div_mul_div_comm, div_eq_div_iff d3 (mul_ne_zero d1 d2), hy2]
    linear_combination Pm - aux_sym_8204

include h_step_39363 hd hm in
theorem aux_eq_lem_9272 (P : (aux_sym_7379 l).toAffine.Point) (n : ℕ) :
    complexDef_28 l r m (n • P) = complexDef_28 l r m P ^ n := by
  induction n with
  | zero => simp [complexDef_28]
  | succ k ih => rw [succ_nsmul, aux_eq_lem_7460 l r s m h_step_39363 hd hm, ih, pow_succ]

include h_step_39363 hd hm in
theorem of_complex_lem_386 (hm0 : m ≠ 0) (aux_sym_10627 : IsAlgebraic ℚ m) (hsa : IsAlgebraic ℚ s)
    (h_step_1872 : IsAlgebraic ℚ r)
    (x y : ℂ) (h : (aux_sym_7379 l).toAffine.Nonsingular x y)
    (hT : addOrderOf (Point.some x y h : (aux_sym_7379 l).toAffine.Point) ≠ 0) :
    IsAlgebraic ℚ x ∧ IsAlgebraic ℚ y := by
  set n := addOrderOf (Point.some x y h : (aux_sym_7379 l).toAffine.Point)
  have hn : 0 < n := Nat.pos_of_ne_zero hT
  have h_step_29166 := addOrderOf_nsmul_eq_zero (Point.some x y h : (aux_sym_7379 l).toAffine.Point)
  have hc := aux_eq_lem_9272 l r s m h_step_39363 hd hm (Point.some x y h) n
  rw [h_step_29166] at hc
  simp only [complexDef_28] at hc
  set u := (y - m * (x - r)) / (y + m * (x - r)) with hu
  have aux_sym_1538 := ne_zero_of_complex_lem_35 l r s m h_step_39363 hd hm h m rfl
  have hn1 := ne_zero_of_complex_lem_35 l r s m h_step_39363 hd hm h (-m) (by ring)
  have hua : IsAlgebraic ℚ u := by
    refine ⟨X ^ n - C 1, X_pow_sub_C_ne_zero hn 1, ?_⟩
    simp [← hc]
  have he := aux_eq_lem_3196 l r s h_step_39363 h.1
  have hX : x - r ≠ 0 := by
    intro h0
    rw [h0] at aux_sym_1538 he
    have : y = 0 := by simpa using he
    apply aux_sym_1538; rw [this]; ring
  set t := y / (x - r) with ht
  have hu1 : u ≠ 1 := by
    intro h1
    rw [hu, div_eq_one_iff_eq aux_sym_1538] at h1
    apply hm0
    have : 2 * m * (x - r) = 0 := by linear_combination -h1
    rcases mul_eq_zero.mp this with h2 | h2
    · rcases mul_eq_zero.mp h2 with h3 | h3
      · norm_num at h3
      · exact h3
    · exact absurd h2 hX
  have htu : t = m * (1 + u) / (1 - u) := by
    generalize hD : y + m * (x - r) = D at aux_sym_1538 hu
    have e1 : 1 - u = (2 * m * (x - r)) / D := by
      rw [hu, eq_div_iff aux_sym_1538, sub_mul, div_mul_cancel₀ _ aux_sym_1538, one_mul, ← hD]; ring
    have e2 : 1 + u = (2 * y) / D := by
      rw [hu, eq_div_iff aux_sym_1538, add_mul, div_mul_cancel₀ _ aux_sym_1538, one_mul, ← hD]; ring
    rw [e1, e2, ht]
    field_simp
  have hxt : x = t ^ 2 + s := by
    rw [ht, div_pow, he]
    field_simp
    ring
  have aux_sym_5826 : y = t * (x - r) := by rw [ht]; field_simp
  have mem : ∀ z : ℂ, IsAlgebraic ℚ z ↔ z ∈ algebraicClosure ℚ ℂ := fun z =>
    (mem_algebraicClosure_iff).symm
  have aux_sym_7163 : t ∈ algebraicClosure ℚ ℂ := by
    rw [htu]
    have hu' := (mem u).mp hua
    have hm' := (mem m).mp aux_sym_10627
    exact div_mem (mul_mem hm' (add_mem (one_mem _) hu')) (sub_mem (one_mem _) hu')
  have hxa : x ∈ algebraicClosure ℚ ℂ := by
    rw [hxt]; exact add_mem (pow_mem aux_sym_7163 2) ((mem s).mp hsa)
  have hra : r ∈ algebraicClosure ℚ ℂ := (mem r).mp h_step_1872
  refine ⟨(mem x).mpr hxa, (mem y).mpr ?_⟩
  rw [aux_sym_5826]; exact mul_mem aux_sym_7163 (sub_mem hxa hra)

end AuxNs6813

end

end aux_sym_8266.aux_sym_6392.AuxNs5462

namespace aux_sym_8266.aux_sym_6392

open Polynomial WeierstrassCurve.Affine aux_sym_8266.aux_sym_6392.U aux_sym_8266.aux_sym_6392.AuxNs5462

theorem aux_lem_25525 : aux_sym_8266.aux_sym_6392.U.complexDef_602 := by
  intro l hl x y h hT
  have mem : ∀ z : ℂ, IsAlgebraic ℚ z ↔ z ∈ algebraicClosure ℚ ℂ := fun z =>
    (mem_algebraicClosure_iff).symm
  have aux_sym_9247 : IsAlgebraic ℚ (1 : ℂ) := isAlgebraic_one
  have aux_sym_1285 : IsAlgebraic ℚ (0 : ℂ) := isAlgebraic_zero
  by_cases h_step_17229 : l = 0
  · subst h_step_17229
    have hI : IsAlgebraic ℚ Complex.I :=
      ⟨X ^ 2 + C 1, X_pow_add_C_ne_zero (by norm_num) 1, by simp [Complex.I_sq]⟩
    exact of_complex_lem_386 0 0 1 Complex.I (fun z => by simp only [aux_decl_67]; ring) (by simp [aux_decl_67])
      (by rw [Complex.I_sq]; ring) Complex.I_ne_zero hI aux_sym_9247 aux_sym_1285 x y h hT
  by_cases aux_sym_2961 : l = 1
  · subst aux_sym_2961
    exact of_complex_lem_386 1 1 0 1 (fun z => by simp only [aux_decl_67]; ring) (by simp only [aux_decl_67]; norm_num)
      (by norm_num) one_ne_zero aux_sym_9247 aux_sym_1285 aux_sym_9247 x y h hT
  have hn : 0 < addOrderOf (Point.some x y h : (aux_sym_7379 l).toAffine.Point) := Nat.pos_of_ne_zero hT
  have hx := of_complex_lem_477 l hl h_step_17229 aux_sym_2961 (Point.some x y h) _ hn
    (addOrderOf_nsmul_eq_zero _) (by simp)
  change IsAlgebraic ℚ x at hx
  refine ⟨hx, ?_⟩
  have he := h.1
  rw [equation_iff] at he
  simp only [aux_sym_7379] at he
  have hy2 : y ^ 2 ∈ algebraicClosure ℚ ℂ := by
    have e : y ^ 2 = x ^ 3 + aux_decl_67 l * x ^ 2 + l * x := by linear_combination he
    have hxA := (mem x).mp hx
    have h_step_22731 := (mem l).mp hl
    have aux_sym_2090 : aux_decl_67 l ∈ algebraicClosure ℚ ℂ := by
      simp only [aux_decl_67]; exact neg_mem (add_mem (one_mem _) h_step_22731)
    rw [e]
    exact add_mem (add_mem (pow_mem hxA 3) (mul_mem aux_sym_2090 (pow_mem hxA 2))) (mul_mem h_step_22731 hxA)
  exact IsAlgebraic.of_pow (n := 2) (by norm_num) ((mem _).mpr hy2)

end aux_sym_8266.aux_sym_6392
