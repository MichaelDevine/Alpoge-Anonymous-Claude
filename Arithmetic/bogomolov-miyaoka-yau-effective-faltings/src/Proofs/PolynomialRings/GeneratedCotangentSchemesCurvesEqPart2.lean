module
public import Proofs.PolynomialRings.GeneratedCotangentSeriesArtinGaloisEq

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open MvPolynomial

variable {ι T F : Type} [Field F] {x : ι → F} {w : ι → MvPowerSeries T F}

theorem schemes_curves_eq_lem_3922 (c : F) :
    PolynomialRingsNs314 x w (algebraMap F (MvPowerSeries T F) c) :=
  ⟨C c, 1, by simp, by simp⟩

theorem polynomial_rings_eq_lem_6770 (i : ι) : PolynomialRingsNs314 x w (w i) :=
  ⟨X i, 1, by simp, by simp⟩

theorem PolynomialRingsNs314.add {f f' : MvPowerSeries T F} (hf : PolynomialRingsNs314 x w f)
    (hf' : PolynomialRingsNs314 x w f') : PolynomialRingsNs314 x w (f + f') := by
  obtain ⟨G, H, hH, h⟩ := hf
  obtain ⟨G', H', h_lt_hyp_1960, h'⟩ := hf'
  refine ⟨G * H' + G' * H, H * H', by simp [hH, h_lt_hyp_1960], ?_⟩
  simp only [map_add, map_mul, ← h, ← h']
  ring

theorem PolynomialRingsNs314.mul {f f' : MvPowerSeries T F} (hf : PolynomialRingsNs314 x w f)
    (hf' : PolynomialRingsNs314 x w f') : PolynomialRingsNs314 x w (f * f') := by
  obtain ⟨G, H, hH, h⟩ := hf
  obtain ⟨G', H', h_lt_hyp_1960, h'⟩ := hf'
  refine ⟨G * G', H * H', by simp [hH, h_lt_hyp_1960], ?_⟩
  simp only [map_mul, ← h, ← h']
  ring

theorem PolynomialRingsNs314.mvpoly_poly_eq_lem_14 {f : MvPowerSeries T F} (hf : PolynomialRingsNs314 x w f) :
    PolynomialRingsNs314 x w (-f) := by
  obtain ⟨G, H, hH, h⟩ := hf
  exact ⟨-G, H, hH, by rw [map_neg, ← h, neg_mul]⟩

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_352 (hw : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (P : MvPolynomial ι F) : MvPowerSeries.constantCoeff (aeval w P) = eval x P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [MvPowerSeries.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, hw]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1286 (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    {f : MvPowerSeries T F} {G H : MvPolynomial ι F} (h : f * aeval w H = aeval w G) :
    MvPowerSeries.constantCoeff f * eval x H = eval x G := by
  have := congrArg MvPowerSeries.constantCoeff h
  rwa [map_mul, polynomial_rings_eq_of_mvpoly_poly_lem_352 hw0, polynomial_rings_eq_of_mvpoly_poly_lem_352 hw0] at this

theorem PolynomialRingsNs314.core_arithmetic_eq_lem_90 (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    {f : MvPowerSeries T F} (hf : PolynomialRingsNs314 x w f) (h : MvPowerSeries.constantCoeff f ≠ 0) :
    PolynomialRingsNs314 x w f⁻¹ := by
  obtain ⟨G, H, hH, hGH⟩ := hf
  refine ⟨H, G, ?_, ?_⟩
  · rw [← polynomial_rings_eq_of_mvpoly_poly_lem_1286 hw0 hGH]
    exact mul_ne_zero h hH
  · rw [← hGH, ← mul_assoc, MvPowerSeries.inv_mul_cancel f h, one_mul]

variable (x w) in
def polynomialRingsDef_1004 : Subalgebra F (MvPowerSeries T F) where
  carrier := {f | PolynomialRingsNs314 x w f}
  mul_mem' := fun hf hf' => PolynomialRingsNs314.mul hf hf'
  add_mem' := fun hf hf' => PolynomialRingsNs314.add hf hf'
  algebraMap_mem' := schemes_curves_eq_lem_3922

theorem polynomial_rings_iff_lem_302 {f : MvPowerSeries T F} :
    f ∈ polynomialRingsDef_1004 x w ↔ PolynomialRingsNs314 x w f :=
  Iff.rfl

end Corollaries.GeneratedCotangent
