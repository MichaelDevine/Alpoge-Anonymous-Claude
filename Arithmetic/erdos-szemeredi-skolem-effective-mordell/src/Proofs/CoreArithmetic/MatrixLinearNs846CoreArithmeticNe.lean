module
public import Proofs.AbelianHeights.MatrixLinearNs846LogPrimeEq

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Neron.MatrixLinearNs846
open Polynomial

public theorem core_arithmetic_ne_zero_lem_522 : ArtinGaloisNs1518 := by
  intro F E _ _ _ O s ε ϖ e hs hε he hϖ hunif h_mem_hyp_368 h hh
  classical
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  have h_eq_hyp_2826 : s ∈ O := by
    rw [← O.valuation_le_one_iff]
    by_contra hlt
    have := one_lt_pow₀ (lt_of_not_ge hlt) he0
    rw [← map_pow, hs, hε] at this
    exact lt_irrefl _ this
  let h_eq_hyp_4284 : ValuationSubring F := O.comap (algebraMap F E)
  let φ : h_eq_hyp_4284 →+* O := (algebraMap F E).restrict h_eq_hyp_4284 O fun x hx => hx
  have hφ : ∀ a : h_eq_hyp_4284, (φ a : E) = algebraMap F E a := fun a => rfl
  haveI : IsLocalHom φ := by
    refine ⟨fun a ha => ?_⟩
    obtain ⟨b, hb⟩ := ha.exists_right_inv
    have ha0 : (a : F) ≠ 0 := by
      intro h0
      have := congrArg (fun x : O => (x : E)) hb
      simp [hφ, h0] at this
    have hinv : (a : F)⁻¹ ∈ h_eq_hyp_4284 := by
      show algebraMap F E (a : F)⁻¹ ∈ O
      have : (b : E) = algebraMap F E (a : F)⁻¹ := by
        have := congrArg (fun x : O => (x : E)) hb
        simp only [Subring.coe_mul, hφ, OneMemClass.coe_one] at this
        rw [map_inv₀]
        exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact this)
      rw [← this]; exact b.2
    have h1 : a * ⟨_, hinv⟩ = 1 := Subtype.ext (mul_inv_cancel₀ ha0)
    exact ⟨⟨a, ⟨_, hinv⟩, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
  let ρ : IsLocalRing.ResidueField h_eq_hyp_4284 →+* IsLocalRing.ResidueField O := IsLocalRing.ResidueField.map φ
  letI : Algebra (IsLocalRing.ResidueField h_eq_hyp_4284) (IsLocalRing.ResidueField O) := ρ.toAlgebra
  let s' : O := ⟨s, h_eq_hyp_2826⟩
  let artin_galois_le_lem_2234 : IsLocalRing.ResidueField O := IsLocalRing.residue O s'
  have hρ : ∀ a : h_eq_hyp_4284, ρ (IsLocalRing.residue h_eq_hyp_4284 a) = IsLocalRing.residue O (φ a) := fun a =>
    IsLocalRing.ResidueField.map_residue φ a
  have h_step_hyp_26672 : ∀ p : h_eq_hyp_4284[X], IsLocalRing.residue O (p.eval₂ φ s') = aeval artin_galois_le_lem_2234 (p.map (IsLocalRing.residue h_eq_hyp_4284)) := by
    intro p
    rw [aeval_def, eval₂_map, Polynomial.hom_eval₂]
    congr 1
  have hlt : ∀ x : O, IsLocalRing.residue O x = 0 → O.valuation (x : E) < 1 := fun x hx =>
    (O.valuation_lt_one_iff x).mp ((IsLocalRing.residue_eq_zero_iff x).mp hx)
  have matrix_linear_le_lem_796 : ∀ x : O, IsLocalRing.residue O x ≠ 0 → O.valuation (x : E) = 1 := fun x hx => by
    by_contra coeff_ne_zero_of_val_lem
    exact hx ((IsLocalRing.residue_eq_zero_iff x).mpr ((O.valuation_lt_one_iff x).mpr
      (lt_of_le_of_ne (O.valuation_le_one x) coeff_ne_zero_of_val_lem)))
  have h_step_hyp_23774 : ∀ x : O, O.valuation (x : E) = 1 → IsLocalRing.residue O x ≠ 0 := fun x hx h0 => by
    have := hlt x h0
    rw [hx] at this
    exact lt_irrefl _ this
  let ε' : h_eq_hyp_4284 := ⟨ε, (O.valuation_le_one_iff _).mp hε.le⟩
  let h_step_hyp_49572 : h_eq_hyp_4284 := ⟨ϖ, (O.valuation_le_one_iff _).mp hϖ.le⟩
  have finrank_le_lem_260 : artin_galois_le_lem_2234 ^ e = ρ (IsLocalRing.residue h_eq_hyp_4284 ε') := by
    rw [hρ, ← map_pow]
    congr 1
    exact Subtype.ext hs
  have hε0 : IsLocalRing.residue O (φ ε') ≠ 0 := h_step_hyp_23774 _ hε
  have h_ne_zero_hyp_2062 : artin_galois_le_lem_2234 ≠ 0 := by
    intro h0
    rw [h0, zero_pow he0, hρ] at finrank_le_lem_260
    exact hε0 finrank_le_lem_260.symm
  have hee : (e : IsLocalRing.ResidueField O) ≠ 0 := by
    have := h_step_hyp_23774 (e : O) (by simpa using he)
    simpa using this
  let P0 : (IsLocalRing.ResidueField h_eq_hyp_4284)[X] := X ^ e - C (IsLocalRing.residue h_eq_hyp_4284 ε')
  have hP0 : aeval artin_galois_le_lem_2234 P0 = 0 := by
    simp only [P0, map_sub, map_pow, aeval_X, aeval_C, RingHom.algebraMap_toAlgebra, finrank_le_lem_260, sub_self]
  have hint : IsIntegral (IsLocalRing.ResidueField h_eq_hyp_4284) artin_galois_le_lem_2234 := ⟨P0, monic_X_pow_sub_C _ he0, hP0⟩
  obtain ⟨coreArithmeticDef_352, abs_eq_lem_1206⟩ := minpoly.dvd (IsLocalRing.ResidueField h_eq_hyp_4284) artin_galois_le_lem_2234 hP0
  have h_ne_zero_hyp_690 : aeval artin_galois_le_lem_2234 coreArithmeticDef_352 ≠ 0 := by
    intro h0
    have hd := congrArg (fun p => aeval artin_galois_le_lem_2234 (derivative p)) abs_eq_lem_1206
    simp only [P0, derivative_sub, derivative_X_pow, derivative_C, sub_zero, derivative_mul, map_add, map_mul,
      minpoly.aeval, h0, mul_zero, zero_mul, add_zero, aeval_C, aeval_X_pow, map_natCast] at hd
    rcases mul_eq_zero.mp hd with h | h
    · exact hee h
    · exact h_ne_zero_hyp_2062 (pow_eq_zero_iff'.mp h).1
  have hsurj := Polynomial.map_surjective (IsLocalRing.residue h_eq_hyp_4284) IsLocalRing.residue_surjective
  obtain ⟨g, hg⟩ := hsurj (minpoly (IsLocalRing.ResidueField h_eq_hyp_4284) artin_galois_le_lem_2234)
  obtain ⟨k, hk⟩ := hsurj coreArithmeticDef_352
  have log_height_le_lem_26 : ∀ d : h_eq_hyp_4284[X], d.map (IsLocalRing.residue h_eq_hyp_4284) = 0 → ∃ r, d = C h_step_hyp_49572 * r := by
    intro d hd
    apply (Polynomial.C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    have h0 : IsLocalRing.residue h_eq_hyp_4284 (d.coeff i) = 0 := by rw [← coeff_map, hd, coeff_zero]
    have hl : O.valuation (algebraMap F E (d.coeff i)) < 1 := hlt (φ (d.coeff i)) (by rw [← hρ, h0, map_zero])
    by_cases hp : ϖ = 0
    · have h_step_hyp_49946 : O.valuation (algebraMap F E (d.coeff i)) = 0 :=
        le_antisymm (by simpa [hp] using hunif _ hl) zero_le'
      have : ((d.coeff i : h_eq_hyp_4284) : F) = 0 := by simpa using h_step_hyp_49946
      exact ⟨0, Subtype.ext (by simp [this])⟩
    · refine ⟨⟨(d.coeff i : F) / ϖ, ?_⟩, Subtype.ext ?_⟩
      · show algebraMap F E _ ∈ O
        rw [← O.valuation_le_one_iff, map_div₀, map_div₀]
        exact div_le_one_of_le₀ (hunif _ hl) zero_le'
      · show (d.coeff i : F) = ϖ * ((d.coeff i : F) / ϖ)
        rw [mul_div_cancel₀ _ hp]
  have h_step_hyp_13654 : (X ^ e - C ε' : h_eq_hyp_4284[X]).eval₂ φ s' = 0 := by
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero]
    exact Subtype.ext (by rw [SubmonoidClass.coe_pow]; exact hs)
  have card_le_lem_1152 : ∀ n : ℕ, ∀ p : h_eq_hyp_4284[X], ((p.eval₂ φ s' : O) : E) ≠ 0 →
      O.valuation (algebraMap F E ϖ) ^ n < O.valuation ((p.eval₂ φ s' : O) : E) →
        ∃ c : F, O.valuation ((p.eval₂ φ s' : O) : E) = O.valuation (algebraMap F E c) := by
    intro n
    induction n with
    | zero =>
      intro p _ hp
      rw [pow_zero] at hp
      exact absurd (O.valuation_le_one _) (not_le.mpr hp)
    | succ n ih =>
      intro p hp0 hp
      by_cases h1 : O.valuation ((p.eval₂ φ s' : O) : E) = 1
      · exact ⟨1, by rw [h1, map_one, map_one]⟩
      have hr0 : IsLocalRing.residue O (p.eval₂ φ s') = 0 :=
        (IsLocalRing.residue_eq_zero_iff _).mpr ((O.valuation_lt_one_iff _).mpr
          (lt_of_le_of_ne (O.valuation_le_one _) h1))
      have witt_subspace_prop_of_mvpoly_poly_lem_138 : aeval artin_galois_le_lem_2234 (p.map (IsLocalRing.residue h_eq_hyp_4284)) = 0 := by rw [← h_step_hyp_26672]; exact hr0
      obtain ⟨artin_galois_exists_lem_488, hqb⟩ := minpoly.dvd (IsLocalRing.ResidueField h_eq_hyp_4284) artin_galois_le_lem_2234 witt_subspace_prop_of_mvpoly_poly_lem_138
      obtain ⟨q, hq⟩ := hsurj artin_galois_exists_lem_488
      obtain ⟨r, hr⟩ := log_height_le_lem_26 (p - g * q) (by rw [Polynomial.map_sub, Polynomial.map_mul, hg, hq, ← hqb, sub_self])
      obtain ⟨j, hj⟩ := log_height_le_lem_26 (X ^ e - C ε' - g * k) (by
        rw [Polynomial.map_sub, Polynomial.map_mul, hg, hk, ← abs_eq_lem_1206]
        simp [P0])
      have e1 : p.eval₂ φ s' = g.eval₂ φ s' * q.eval₂ φ s' + φ h_step_hyp_49572 * r.eval₂ φ s' := by
        have : p = g * q + C h_step_hyp_49572 * r := by rw [← hr]; ring
        rw [this, eval₂_add, eval₂_mul, eval₂_mul, eval₂_C]
      have e2 : (0 : O) = g.eval₂ φ s' * k.eval₂ φ s' + φ h_step_hyp_49572 * j.eval₂ φ s' := by
        have : (X ^ e - C ε' : h_eq_hyp_4284[X]) = g * k + C h_step_hyp_49572 * j := by rw [← hj]; ring
        rw [← h_step_hyp_13654, this, eval₂_add, eval₂_mul, eval₂_mul, eval₂_C]
      have schemes_curves_mem_lem_272 : O.valuation ((k.eval₂ φ s' : O) : E) = 1 := matrix_linear_le_lem_796 _ (by rw [h_step_hyp_26672, hk]; exact h_ne_zero_hyp_690)
      have matrix_linear_eq_lem_9940 : k.eval₂ φ s' * p.eval₂ φ s' = φ h_step_hyp_49572 * (k * r - q * j).eval₂ φ s' := by
        rw [eval₂_sub, eval₂_mul, eval₂_mul]
        linear_combination (k.eval₂ φ s') * e1 - (q.eval₂ φ s') * e2
      have h_log_le_hyp_782 : O.valuation ((p.eval₂ φ s' : O) : E) =
          O.valuation (algebraMap F E ϖ) * O.valuation (((k * r - q * j).eval₂ φ s' : O) : E) := by
        have := congrArg (fun x : O => O.valuation (x : E)) matrix_linear_eq_lem_9940
        simp only [MulMemClass.coe_mul, map_mul, schemes_curves_mem_lem_272, one_mul] at this
        exact this
      have h_prod_ne_zero_hyp_6 : O.valuation (algebraMap F E ϖ) ≠ 0 := fun h0 =>
        hp0 ((Valuation.zero_iff _).mp (by rw [h_log_le_hyp_782, h0, zero_mul]))
      have h_ne_zero_hyp_928 : (((k * r - q * j).eval₂ φ s' : O) : E) ≠ 0 := fun h0 =>
        hp0 ((Valuation.zero_iff _).mp (by rw [h_log_le_hyp_782, h0, map_zero, mul_zero]))
      have hlt' : O.valuation (algebraMap F E ϖ) ^ n < O.valuation (((k * r - q * j).eval₂ φ s' : O) : E) := by
        rw [h_log_le_hyp_782, pow_succ, mul_comm (O.valuation (algebraMap F E ϖ))] at hp
        exact (mul_lt_mul_iff_of_pos_right (zero_lt_iff.mpr h_prod_ne_zero_hyp_6)).mp hp
      obtain ⟨c, hc⟩ := ih _ h_ne_zero_hyp_928 hlt'
      exact ⟨ϖ * c, by rw [h_log_le_hyp_782, hc, map_mul, map_mul]⟩
  have infPlaceFinPlaceDiscrDef : h ≠ 0 := by rintro rfl; simp at hh
  obtain ⟨i0, matrix_linear_eq_zero_lem_1390, hmax⟩ := h.support.exists_max_image (fun i => O.valuation (algebraMap F E (h.coeff i)))
    (Polynomial.nonempty_support_iff.mpr infPlaceFinPlaceDiscrDef)
  have hc0 : h.coeff i0 ≠ 0 := mem_support_iff.mp matrix_linear_eq_zero_lem_1390
  have hcoeff : ∀ i, O.valuation (algebraMap F E ((h.coeff i0)⁻¹ * h.coeff i)) ≤ 1 := by
    intro i
    by_cases hi : i ∈ h.support
    · rw [map_mul, map_mul, map_inv₀, map_inv₀, ← div_eq_inv_mul]
      exact div_le_one_of_le₀ (hmax i hi) zero_le'
    · rw [notMem_support_iff.mp hi, mul_zero, map_zero, map_zero]
      exact zero_le'
  have hlift : C (h.coeff i0)⁻¹ * h ∈ lifts h_eq_hyp_4284.subtype := (lifts_iff_coeff_lifts _).mpr fun n =>
    ⟨⟨(C (h.coeff i0)⁻¹ * h).coeff n, show algebraMap F E _ ∈ O from
      (O.valuation_le_one_iff _).mp (by rw [coeff_C_mul]; exact hcoeff n)⟩, rfl⟩
  obtain ⟨p, hp⟩ := (mem_lifts _).mp hlift
  have h_step_hyp_29320 : ((p.eval₂ φ s' : O) : E) = algebraMap F E (h.coeff i0)⁻¹ * aeval s h := by
    have h1 : ((p.eval₂ φ s' : O) : E) = p.eval₂ ((algebraMap F E).comp h_eq_hyp_4284.subtype) s := by
      rw [show ((p.eval₂ φ s' : O) : E) = O.subtype (p.eval₂ φ s') from rfl, Polynomial.hom_eval₂]
      rfl
    rw [h1, ← eval₂_map, hp, aeval_def, eval₂_mul, eval₂_C]
  have coeff_ne_zero_of_val_lem : ((p.eval₂ φ s' : O) : E) ≠ 0 := by
    rw [h_step_hyp_29320]
    exact mul_ne_zero (by simpa using hc0) hh
  obtain ⟨n, hn⟩ := h_mem_hyp_368 _ coeff_ne_zero_of_val_lem
  obtain ⟨c', hc'⟩ := card_le_lem_1152 n p coeff_ne_zero_of_val_lem hn
  refine ⟨h.coeff i0 * c', ?_⟩
  have : aeval s h = algebraMap F E (h.coeff i0) * ((p.eval₂ φ s' : O) : E) := by
    rw [h_step_hyp_29320, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul]
  rw [this, map_mul, hc', map_mul, map_mul]

end Arithmetic2.AbelianHeights.Neron.MatrixLinearNs846
