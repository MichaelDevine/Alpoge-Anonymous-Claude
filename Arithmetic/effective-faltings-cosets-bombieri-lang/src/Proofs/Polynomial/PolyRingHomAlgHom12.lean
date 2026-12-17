module
public import Proofs.Polynomial.PolyPrimeComputable4

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs5030

open Polynomial Finset

private theorem of_poly_lem_165 {K : Type*} [Field K] {h : K[X]} (hh : h.Separable)
    (a : K) : (h.comp (X + C a)).Separable := by
  have hc := IsCoprime.map hh (compRingHom (X + C a))
  unfold Separable
  rw [derivative_comp]
  simpa using hc

private theorem of_poly_complex_lem_27 {h : ℂ[X]} {R : ℝ}
    (hR : ∀ w : ℂ, h.eval w = 0 → ‖w‖ < R) {a b : ℂ} (hab : 2 * R ≤ ‖a - b‖) :
    IsCoprime (h.comp (X + C a)) (h.comp (X + C b)) := by
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
  intro z
  by_contra hcon
  simp only [ne_eq, not_or, not_not] at hcon
  obtain ⟨h1, h2⟩ := hcon
  rw [coe_aeval_eq_eval] at h1 h2
  simp only [eval_comp, eval_add, eval_X, eval_C] at h1 h2
  have hsub : a - b = (z + a) - (z + b) := by ring
  have := norm_sub_le (z + a) (z + b)
  rw [← hsub] at this
  linarith [hR _ h1, hR _ h2]

private theorem norm_lt_of_poly_complex_lem {f : ℤ[X]} (hf : f ≠ 0) {H : ℕ}
    (hH : ∀ i, |f.coeff i| ≤ (H : ℤ)) {w : ℂ} (hw : (f.map (Int.castRingHom ℂ)).eval w = 0) :
    ‖w‖ < H + 1 := by
  set h : ℂ[X] := f.map (Int.castRingHom ℂ) with h_step_20419
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have aux_sym_8602 : h ≠ 0 := (Polynomial.map_ne_zero_iff hinj).2 hf
  have hlt : (‖w‖₊ : ℝ) < (cauchyBound h : ℝ) := by
    exact_mod_cast IsRoot.norm_lt_cauchyBound aux_sym_8602 hw
  have hcoeff : ∀ i, ‖h.coeff i‖ ≤ H := by
    intro i
    rw [h_step_20419, coeff_map, eq_intCast, Complex.norm_intCast]
    exact_mod_cast hH i
  have hlc : 1 ≤ ‖h.leadingCoeff‖ := by
    rw [h_step_20419, leadingCoeff_map_of_injective hinj, eq_intCast, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.2 hf)
  have hsup : ((sup (range h.natDegree) (‖h.coeff ·‖₊) : NNReal) : ℝ) ≤ H := by
    have : sup (range h.natDegree) (‖h.coeff ·‖₊) ≤ (H : NNReal) :=
      Finset.sup_le fun i _ => by
        rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_natCast]
        exact hcoeff i
    exact_mod_cast this
  have hcb : (cauchyBound h : ℝ) ≤ H + 1 := by
    rw [cauchyBound, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, coe_nnnorm]
    have hpos : (0 : ℝ) < ‖h.leadingCoeff‖ := by linarith
    have : ((sup (range h.natDegree) (‖h.coeff ·‖₊) : NNReal) : ℝ) / ‖h.leadingCoeff‖ ≤ H := by
      rw [div_le_iff₀ hpos]
      nlinarith [NNReal.coe_nonneg (sup (range h.natDegree) (‖h.coeff ·‖₊))]
    linarith
  rw [← coe_nnnorm]
  linarith

theorem aux_lem_17004 : polyCoeffDef_17 := by
  intro f H J hf hH
  set h : ℂ[X] := f.map (Int.castRingHom ℂ) with h_step_20419
  have h_step_20136 : (f.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) = h := by
    rw [Polynomial.map_map,
      RingHom.ext_int ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℂ)]
  have hsep : h.Separable := h_step_20136 ▸ hf.map
  have aux_sym_706 : f ≠ 0 := by
    rintro rfl
    exact hsep.ne_zero (by simp [h])
  set l := auxDef_5464 H with h_step_6068
  have hl : 2 * ((H : ℝ) + 1) < l := by
    rw [h_step_6068, auxDef_5464]; push_cast; linarith
  have h_step_46364 : (polyProdDef_5 f J l).map (Int.castRingHom ℂ) =
      ∏ i ∈ range J, h.comp (X + C ((i : ℂ) * l)) := by
    simp [polyProdDef_5, h, Polynomial.map_prod, Polynomial.map_comp]
  rw [← separable_map (algebraMap ℚ ℂ), Polynomial.map_map,
    RingHom.ext_int ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℂ), h_step_46364]
  apply separable_prod'
  · intro x _ y _ hxy
    apply of_poly_complex_lem_27 (R := (H : ℝ) + 1)
      (fun w hw => norm_lt_of_poly_complex_lem aux_sym_706 hH hw)
    have hxy' : (1 : ℝ) ≤ |(x : ℝ) - y| := by
      have := Int.one_le_abs (sub_ne_zero.2 (Nat.cast_injective.ne hxy : (x : ℤ) ≠ y))
      exact_mod_cast this
    have heq : (x : ℂ) * l - (y : ℂ) * l = (((x : ℝ) - y) * l : ℝ) := by push_cast; ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_mul, Nat.abs_cast]
    have h_step_17229 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
    nlinarith
  · intro x _
    exact of_poly_lem_165 hsep _

end AuxNs3019.AuxNs5030
