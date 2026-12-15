module
public import Proofs.PolynomialRings.PolynomialRingsNs2126PolynomialRings1170
import Proofs.PolynomialRings.PolynomialRingsNs944AbsLe2038

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408.PolynomialRingsNs2126
open Dual IsLocalRing Polynomial
open scoped NNReal

namespace PolynomialRingsNs1914

variable {Φ : Type} [Field Φ] (w : Valuation Φ ℝ≥0)

theorem val_iff_lem_260 (y : w.valuationSubring) : polynomialRingsDef_1170 w (y : Φ) = residue w.valuationSubring y := by
  unfold polynomialRingsDef_1170
  rw [dif_pos ((Valuation.mem_valuationSubring_iff w _).1 y.2)]

theorem val_iff_lem_2 (y : w.valuationSubring) : IsUnit y ↔ w y = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h : w ((u : w.valuationSubring) : Φ) * w (((u⁻¹ : (w.valuationSubring)ˣ) : w.valuationSubring) : Φ) = 1 := by
      rw [← map_mul, ← MulMemClass.coe_mul, u.mul_inv, OneMemClass.coe_one, map_one]
    refine le_antisymm ((Valuation.mem_valuationSubring_iff w _).1 (u : w.valuationSubring).2) ?_
    calc (1 : ℝ≥0) = _ := h.symm
      _ ≤ _ := mul_le_of_le_one_right' ((Valuation.mem_valuationSubring_iff w _).1 (↑u⁻¹ : w.valuationSubring).2)
  · intro h
    have hy0 : (y : Φ) ≠ 0 := by
      intro h0
      rw [h0, map_zero] at h
      exact zero_ne_one h
    exact isUnit_iff_exists_inv.2 ⟨⟨(y : Φ)⁻¹, (Valuation.mem_valuationSubring_iff w _).2 (by rw [map_inv₀, h, inv_one])⟩,
      Subtype.ext (mul_inv_cancel₀ hy0)⟩

theorem ideal_val_iff_lem_8 (y : w.valuationSubring) : residue w.valuationSubring y = 0 ↔ w y < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, val_iff_lem_2]
  exact ⟨fun h => lt_of_le_of_ne ((Valuation.mem_valuationSubring_iff w _).1 y.2) h, ne_of_lt⟩

def IsValValIffPred (k : Subfield (ResidueField w.valuationSubring)) : Subring Φ :=
  (k.toSubring.comap (residue w.valuationSubring)).map w.valuationSubring.subtype

variable {w}

theorem polynomial_rings_le_of_val_lem_2 {k : Subfield (ResidueField w.valuationSubring)} {x : Φ} :
    x ∈ IsValValIffPred w k ↔ ∃ _ : w x ≤ 1, polynomialRingsDef_1170 w x ∈ k := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨(Valuation.mem_valuationSubring_iff w _).1 y.2, ?_⟩
    show polynomialRingsDef_1170 w (y : Φ) ∈ k
    rw [val_iff_lem_260]
    exact hy
  · rintro ⟨h, hk⟩
    refine ⟨⟨x, (Valuation.mem_valuationSubring_iff w _).2 h⟩, ?_, rfl⟩
    show residue w.valuationSubring ⟨x, _⟩ ∈ k
    rw [← val_iff_lem_260]
    exact hk

theorem convex_measure_mem_lem_6 {k : Subfield (ResidueField w.valuationSubring)} {x : Φ} (hx : x ∈ IsValValIffPred w k)
    (h : w x = 1) : x⁻¹ ∈ IsValValIffPred w k := by
  obtain ⟨y, hy, rfl⟩ := hx
  change w (y : Φ) = 1 at h
  have hy0 : (y : Φ) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at h
    exact zero_ne_one h
  have h1 : (y : Φ)⁻¹ ∈ w.valuationSubring := (Valuation.mem_valuationSubring_iff w _).2 (by rw [map_inv₀, h, inv_one])
  refine ⟨⟨_, h1⟩, ?_, rfl⟩
  have e : residue w.valuationSubring ⟨_, h1⟩ = (residue w.valuationSubring y)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul, ← map_one (residue w.valuationSubring)]
    congr 1
    exact Subtype.ext (inv_mul_cancel₀ hy0)
  show residue w.valuationSubring ⟨_, h1⟩ ∈ k
  rw [e]
  exact k.inv_mem hy

end PolynomialRingsNs1914

open PolynomialRingsNs1914 in
public theorem polynomial_rings_eq_lem_5548 : PolynomialRingsNs1914 := by
  intro F Φ _ _ _ _ c s w g T hT f hf
  haveI : CharZero Φ := charZero_of_injective_algebraMap (algebraMap ArtinGaloisStruct462 Φ).injective
  set k := Subfield.closure (Set.range (polynomialRingsDef_1170 w ∘ c ∘ T))
  have core_arithmetic_eq_lem_15176 : ∀ x : ArtinGaloisStruct462, w (algebraMap ArtinGaloisStruct462 Φ x) = s.v x := fun x => by
    rw [← c.commutes]; exact hT.place.const x
  have hint : ∀ n : ℤ, w (n : Φ) = s.v (n : ArtinGaloisStruct462) := fun n => by rw [← core_arithmetic_eq_lem_15176, map_intCast (algebraMap ArtinGaloisStruct462 Φ) n]
  have log_height_abs_le_lem : ∀ n : ℕ, w (n : Φ) = s.v (n : ArtinGaloisStruct462) := fun n => by rw [← core_arithmetic_eq_lem_15176, map_natCast (algebraMap ArtinGaloisStruct462 Φ) n]
  have matrix_linear_dvd_of_ideal_prime_lem : ∀ Y : MvPolynomial (Fin g) ℤ,
      w (c (MvPolynomial.aeval T Y)) = Y.support.sup fun d => s.v (Y.coeff d : ArtinGaloisStruct462) := by
    intro Y
    have h := hT.matrix_linear_dvd_of_ideal_prime_lem (Y.map (algebraMap ℤ ArtinGaloisStruct462))
    rw [MvPolynomial.aeval_map_algebraMap, MvPolynomial.support_map_of_injective _ (algebraMap ℤ ArtinGaloisStruct462).injective_int] at h
    refine h.trans ?_
    congr 1
  have h_mem_hyp_2734 : ∀ i, c (T i) ∈ IsValValIffPred w k := fun i =>
    polynomial_rings_le_of_val_lem_2.2 ⟨hT.frame.mem i, Subfield.subset_closure ⟨i, rfl⟩⟩
  have hq : ∀ m n : ℤ, n ≠ 0 → s.v (m : ArtinGaloisStruct462) ≤ s.v (n : ArtinGaloisStruct462) → (m : Φ) * (n : Φ)⁻¹ ∈ IsValValIffPred w k := by
    intro m n hn hmn
    set r : ℚ := m / n with hr
    have h_eq_hyp_8526 : s.v (n : ArtinGaloisStruct462) ≠ 0 := (Valuation.ne_zero_iff _).2 (Int.cast_ne_zero.2 hn)
    have hr1 : s.v (r : ArtinGaloisStruct462) ≤ 1 := by
      rw [hr, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, map_div₀]
      exact (div_le_one (pos_iff_ne_zero.2 h_eq_hyp_8526)).2 hmn
    have hden : s.v ((r.den : ℕ) : ArtinGaloisStruct462) = 1 := by
      by_cases hp : s.p ∣ r.den
      · exfalso
        have hnum : ¬ s.p ∣ r.num.natAbs := fun h => Nat.not_coprime_of_dvd_of_dvd s.prime.one_lt h hp r.reduced
        have v1 : s.v (r.num : ArtinGaloisStruct462) = 1 := by
          rcases Int.natAbs_eq r.num with h | h
          · conv_lhs => rw [h]
            rw [Int.cast_natCast]
            exact PolynomialRingsNs944.polynomial_rings_eq_lem_5886 s hnum
          · conv_lhs => rw [h]
            rw [Int.cast_neg, Int.cast_natCast, Valuation.map_neg]
            exact PolynomialRingsNs944.polynomial_rings_eq_lem_5886 s hnum
        have v2 : s.v ((r.den : ℕ) : ArtinGaloisStruct462) < 1 := by
          obtain ⟨k', hk'⟩ := hp
          rw [hk', Nat.cast_mul, map_mul]
          exact (mul_le_of_le_one_right' (PolynomialRingsNs944.abs_le_lem_2038 s k')).trans_lt s.lt
        have v3 : s.v ((r.den : ℕ) : ArtinGaloisStruct462) ≠ 0 :=
          (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 r.den_nz)
        rw [Rat.cast_def, map_div₀, v1] at hr1
        exact not_lt.2 ((div_le_one (pos_iff_ne_zero.2 v3)).1 hr1) v2
      · exact PolynomialRingsNs944.polynomial_rings_eq_lem_5886 s hp
    have e : (m : Φ) * (n : Φ)⁻¹ = (r.num : Φ) * ((r.den : ℕ) : Φ)⁻¹ := by
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, ← Rat.cast_def, hr, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
    rw [e]
    exact mul_mem (intCast_mem _ _) (convex_measure_mem_lem_6 (natCast_mem _ _) (by rw [log_height_abs_le_lem, hden]))
  have hM : ∀ (Y : MvPolynomial (Fin g) ℤ) (n₀ : ℤ), n₀ ≠ 0 → (∀ d, s.v (Y.coeff d : ArtinGaloisStruct462) ≤ s.v (n₀ : ArtinGaloisStruct462)) →
      c (MvPolynomial.aeval T Y) * (n₀ : Φ)⁻¹ ∈ IsValValIffPred w k := by
    intro Y n₀ hn hY
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', map_sum, Finset.sum_mul]
    refine Subring.sum_mem _ fun d _ => ?_
    have e : c (algebraMap ℤ F (Y.coeff d) * ∏ i, T i ^ d i) * (n₀ : Φ)⁻¹ =
        ((Y.coeff d : Φ) * (n₀ : Φ)⁻¹) * ∏ i, c (T i) ^ d i := by
      simp only [map_mul, map_prod, map_pow, eq_intCast, map_intCast]
      ring
    rw [e]
    exact mul_mem (hq _ _ hn (hY d)) (prod_mem fun i _ => pow_mem (h_mem_hyp_2734 i) _)
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : ∀ y ∈ Subring.closure (Set.range T), ∃ Y : MvPolynomial (Fin g) ℤ, MvPolynomial.aeval T Y = y := by
    intro y hy
    have h : y ∈ Algebra.adjoin ℤ (Set.range T) := by
      rw [Algebra.adjoin_int]; exact hy
    rw [Algebra.adjoin_range_eq_range_aeval] at h
    exact (AlgHom.mem_range _).1 h
  have hK : ∀ κ ∈ Subfield.closure (Set.range T), w (c κ) ≤ 1 → c κ ∈ IsValValIffPred w k := by
    intro κ hκ h_le_hyp_2576
    obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 hκ
    rcases eq_or_ne z 0 with rfl | h_step_hyp_21172
    · rw [div_zero, map_zero]; exact zero_mem _
    obtain ⟨Y, rfl⟩ := matrix_linear_eq_of_mvpoly_poly_lem_444 y hy
    obtain ⟨Z, rfl⟩ := matrix_linear_eq_of_mvpoly_poly_lem_444 z hz
    have h_diff_hyp : Z ≠ 0 := by rintro rfl; exact h_step_hyp_21172 (map_zero _)
    obtain ⟨d₀, hd₀, hmax⟩ := Finset.exists_max_image Z.support (fun d => s.v (Z.coeff d : ArtinGaloisStruct462))
      (MvPolynomial.support_nonempty.2 h_diff_hyp)
    have core_arithmetic_le_lem_1142 : Z.coeff d₀ ≠ 0 := MvPolynomial.mem_support_iff.1 hd₀
    have h_eq_hyp_8526 : s.v (Z.coeff d₀ : ArtinGaloisStruct462) ≠ 0 := (Valuation.ne_zero_iff _).2 (Int.cast_ne_zero.2 core_arithmetic_le_lem_1142)
    have wz : w (c (MvPolynomial.aeval T Z)) = s.v (Z.coeff d₀ : ArtinGaloisStruct462) := by
      rw [matrix_linear_dvd_of_ideal_prime_lem]
      exact le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f := fun d => s.v (Z.coeff d : ArtinGaloisStruct462)) hd₀)
    have wittSubspaceDef_1018 : w (c (MvPolynomial.aeval T Y)) ≤ s.v (Z.coeff d₀ : ArtinGaloisStruct462) := by
      rw [map_div₀, map_div₀, wz] at h_le_hyp_2576
      exact (div_le_one (pos_iff_ne_zero.2 h_eq_hyp_8526)).1 h_le_hyp_2576
    have h_tot_deg_le_hyp_96 : ∀ d, s.v (Y.coeff d : ArtinGaloisStruct462) ≤ s.v (Z.coeff d₀ : ArtinGaloisStruct462) := by
      intro d
      by_cases hd : d ∈ Y.support
      · exact (Finset.le_sup (f := fun d => s.v (Y.coeff d : ArtinGaloisStruct462)) hd).trans ((matrix_linear_dvd_of_ideal_prime_lem Y).symm.le.trans wittSubspaceDef_1018)
      · rw [MvPolynomial.notMem_support_iff.1 hd, Int.cast_zero, map_zero]; exact zero_le
    have h_diff_on_diff_hyp_30 : ∀ d, s.v (Z.coeff d : ArtinGaloisStruct462) ≤ s.v (Z.coeff d₀ : ArtinGaloisStruct462) := by
      intro d
      by_cases hd : d ∈ Z.support
      · exact hmax d hd
      · rw [MvPolynomial.notMem_support_iff.1 hd, Int.cast_zero, map_zero]; exact zero_le
    have h_eq_hyp_1548 : (Z.coeff d₀ : Φ) ≠ 0 := fun h => h_eq_hyp_8526 (by rw [← hint, h, map_zero])
    have hcz : c (MvPolynomial.aeval T Z) ≠ 0 := by
      intro h; rw [h, map_zero] at wz; exact h_eq_hyp_8526 wz.symm
    have hu : w (c (MvPolynomial.aeval T Z) * (Z.coeff d₀ : Φ)⁻¹) = 1 := by
      rw [map_mul, map_inv₀, wz, hint, mul_inv_cancel₀ h_eq_hyp_8526]
    have e : c (MvPolynomial.aeval T Y / MvPolynomial.aeval T Z) = (c (MvPolynomial.aeval T Y) * (Z.coeff d₀ : Φ)⁻¹) *
        (c (MvPolynomial.aeval T Z) * (Z.coeff d₀ : Φ)⁻¹)⁻¹ := by
      rw [map_div₀]
      field_simp
    rw [e]
    exact mul_mem (hM Y _ core_arithmetic_le_lem_1142 h_tot_deg_le_hyp_96) (convex_measure_mem_lem_6 (hM Z _ core_arithmetic_le_lem_1142 h_diff_on_diff_hyp_30) hu)
  obtain ⟨q, hqc, polynomial_rings_eq_lem_1442, polynomial_rings_eq_lem_774⟩ := hT.IsMvpolyPolyExistsPred114 f hf
  have hcf : c f ∈ w.valuationSubring := (Valuation.mem_valuationSubring_iff w _).2 hf
  set t : w.valuationSubring := ⟨c f, hcf⟩
  obtain ⟨val_exists_lem_44, h_poly_hyp_98⟩ : q.map (c : F →+* Φ) ∈ Polynomial.lifts w.valuationSubring.subtype := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [coeff_map]
    exact ⟨⟨c (q.coeff i), (Valuation.mem_valuationSubring_iff w _).2 (hqc i).2⟩, rfl⟩
  have h_val_hyp_206 : val_exists_lem_44.map w.valuationSubring.subtype = q.map (c : F →+* Φ) := h_poly_hyp_98
  have e0 : ((val_exists_lem_44.eval t : w.valuationSubring) : Φ) = c (q.eval f) := by
    show w.valuationSubring.subtype (val_exists_lem_44.eval t) = _
    rw [← Polynomial.eval₂_hom, ← Polynomial.eval_map, h_val_hyp_206]
    change Polynomial.eval ((c : F →+* Φ) f) (q.map (c : F →+* Φ)) = (c : F →+* Φ) (q.eval f)
    rw [Polynomial.eval_map, Polynomial.eval₂_hom]
  have e1 : (((derivative val_exists_lem_44).eval t : w.valuationSubring) : Φ) = c (q.derivative.eval f) := by
    show w.valuationSubring.subtype ((derivative val_exists_lem_44).eval t) = _
    rw [← Polynomial.eval₂_hom, ← Polynomial.eval_map, ← Polynomial.derivative_map, h_val_hyp_206]
    change Polynomial.eval ((c : F →+* Φ) f) (derivative (q.map (c : F →+* Φ))) = (c : F →+* Φ) (q.derivative.eval f)
    rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_hom]
  set core_arithmetic_eq_lem_20068 := val_exists_lem_44.map (residue w.valuationSubring)
  have core_arithmetic_exists_lem_758 : core_arithmetic_eq_lem_20068.eval (residue w.valuationSubring t) = 0 := by
    rw [Polynomial.eval_map, Polynomial.eval₂_hom, ideal_val_iff_lem_8, e0]
    exact polynomial_rings_eq_lem_1442
  have h_step_hyp_58130 : core_arithmetic_eq_lem_20068 ≠ 0 := by
    intro h
    have h' : (derivative core_arithmetic_eq_lem_20068).eval (residue w.valuationSubring t) = 0 := by rw [h]; simp
    rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_hom, ideal_val_iff_lem_8, e1] at h'
    exact (lt_irrefl (1 : ℝ≥0)) (polynomial_rings_eq_lem_774 ▸ h')
  obtain ⟨p', hp'⟩ : core_arithmetic_eq_lem_20068 ∈ Polynomial.lifts (algebraMap k (ResidueField w.valuationSubring)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    have hc : ((val_exists_lem_44.coeff i : w.valuationSubring) : Φ) = c (q.coeff i) := by
      have := congrArg (fun p => Polynomial.coeff p i) h_val_hyp_206
      simpa [coeff_map] using this
    have hm := polynomial_rings_le_of_val_lem_2.1 (hK _ (hqc i).1 (hqc i).2)
    rw [← hc, val_iff_lem_260] at hm
    obtain ⟨-, hm⟩ := hm
    exact ⟨⟨_, hm⟩, by rw [coeff_map]; rfl⟩
  have hp'' : p'.map (algebraMap k (ResidueField w.valuationSubring)) = core_arithmetic_eq_lem_20068 := hp'
  refine ⟨p', fun h => h_step_hyp_58130 (by rw [← hp'', h, Polynomial.map_zero]), ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hp'', show polynomialRingsDef_1170 w (c f) = residue w.valuationSubring t from
    val_iff_lem_260 w t]
  exact core_arithmetic_exists_lem_758

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408.PolynomialRingsNs2126
