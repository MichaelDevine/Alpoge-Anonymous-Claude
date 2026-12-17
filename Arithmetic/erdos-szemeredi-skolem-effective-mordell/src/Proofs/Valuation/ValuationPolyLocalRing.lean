module
public import Proofs.NumberField.NumberFieldMvpolyPoly20

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs2128
open Polynomial

public theorem aux_lem_21481 : AuxNs3424 := by
  intro F E _ _ _ O s ε ϖ e hs hε he hϖ hunif h_step_4221 h hh
  classical
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  have h_step_16278 : s ∈ O := by
    rw [← O.valuation_le_one_iff]
    by_contra hlt
    have := one_lt_pow₀ (lt_of_not_ge hlt) he0
    rw [← map_pow, hs, hε] at this
    exact lt_irrefl _ this
  let h_step_24293 : ValuationSubring F := O.comap (algebraMap F E)
  let φ : h_step_24293 →+* O := (algebraMap F E).restrict h_step_24293 O fun x hx => hx
  have hφ : ∀ a : h_step_24293, (φ a : E) = algebraMap F E a := fun a => rfl
  haveI : IsLocalHom φ := by
    refine ⟨fun a ha => ?_⟩
    obtain ⟨b, hb⟩ := ha.exists_right_inv
    have ha0 : (a : F) ≠ 0 := by
      intro h0
      have := congrArg (fun x : O => (x : E)) hb
      simp [hφ, h0] at this
    have hinv : (a : F)⁻¹ ∈ h_step_24293 := by
      show algebraMap F E (a : F)⁻¹ ∈ O
      have : (b : E) = algebraMap F E (a : F)⁻¹ := by
        have := congrArg (fun x : O => (x : E)) hb
        simp only [Subring.coe_mul, hφ, OneMemClass.coe_one] at this
        rw [map_inv₀]
        exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact this)
      rw [← this]; exact b.2
    have h1 : a * ⟨_, hinv⟩ = 1 := Subtype.ext (mul_inv_cancel₀ ha0)
    exact ⟨⟨a, ⟨_, hinv⟩, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
  let ρ : IsLocalRing.ResidueField h_step_24293 →+* IsLocalRing.ResidueField O := IsLocalRing.ResidueField.map φ
  letI : Algebra (IsLocalRing.ResidueField h_step_24293) (IsLocalRing.ResidueField O) := ρ.toAlgebra
  let s' : O := ⟨s, h_step_16278⟩
  let aux_sym_6682 : IsLocalRing.ResidueField O := IsLocalRing.residue O s'
  have hρ : ∀ a : h_step_24293, ρ (IsLocalRing.residue h_step_24293 a) = IsLocalRing.residue O (φ a) := fun a =>
    IsLocalRing.ResidueField.map_residue φ a
  have h_step_23599 : ∀ p : h_step_24293[X], IsLocalRing.residue O (p.eval₂ φ s') = aeval aux_sym_6682 (p.map (IsLocalRing.residue h_step_24293)) := by
    intro p
    rw [aeval_def, eval₂_map, Polynomial.hom_eval₂]
    congr 1
  have hlt : ∀ x : O, IsLocalRing.residue O x = 0 → O.valuation (x : E) < 1 := fun x hx =>
    (O.valuation_lt_one_iff x).mp ((IsLocalRing.residue_eq_zero_iff x).mp hx)
  have aux_sym_3753 : ∀ x : O, IsLocalRing.residue O x ≠ 0 → O.valuation (x : E) = 1 := fun x hx => by
    by_contra aux_sym_8036
    exact hx ((IsLocalRing.residue_eq_zero_iff x).mpr ((O.valuation_lt_one_iff x).mpr
      (lt_of_le_of_ne (O.valuation_le_one x) aux_sym_8036)))
  have h_step_21058 : ∀ x : O, O.valuation (x : E) = 1 → IsLocalRing.residue O x ≠ 0 := fun x hx h0 => by
    have := hlt x h0
    rw [hx] at this
    exact lt_irrefl _ this
  let ε' : h_step_24293 := ⟨ε, (O.valuation_le_one_iff _).mp hε.le⟩
  let h_step_43885 : h_step_24293 := ⟨ϖ, (O.valuation_le_one_iff _).mp hϖ.le⟩
  have aux_sym_8090 : aux_sym_6682 ^ e = ρ (IsLocalRing.residue h_step_24293 ε') := by
    rw [hρ, ← map_pow]
    congr 1
    exact Subtype.ext hs
  have hε0 : IsLocalRing.residue O (φ ε') ≠ 0 := h_step_21058 _ hε
  have h_step_55684 : aux_sym_6682 ≠ 0 := by
    intro h0
    rw [h0, zero_pow he0, hρ] at aux_sym_8090
    exact hε0 aux_sym_8090.symm
  have hee : (e : IsLocalRing.ResidueField O) ≠ 0 := by
    have := h_step_21058 (e : O) (by simpa using he)
    simpa using this
  let P0 : (IsLocalRing.ResidueField h_step_24293)[X] := X ^ e - C (IsLocalRing.residue h_step_24293 ε')
  have hP0 : aeval aux_sym_6682 P0 = 0 := by
    simp only [P0, map_sub, map_pow, aeval_X, aeval_C, RingHom.algebraMap_toAlgebra, aux_sym_8090, sub_self]
  have hint : IsIntegral (IsLocalRing.ResidueField h_step_24293) aux_sym_6682 := ⟨P0, monic_X_pow_sub_C _ he0, hP0⟩
  obtain ⟨aux_sym_1352, aux_sym_8713⟩ := minpoly.dvd (IsLocalRing.ResidueField h_step_24293) aux_sym_6682 hP0
  have h_step_20224 : aeval aux_sym_6682 aux_sym_1352 ≠ 0 := by
    intro h0
    have hd := congrArg (fun p => aeval aux_sym_6682 (derivative p)) aux_sym_8713
    simp only [P0, derivative_sub, derivative_X_pow, derivative_C, sub_zero, derivative_mul, map_add, map_mul,
      minpoly.aeval, h0, mul_zero, zero_mul, add_zero, aeval_C, aeval_X_pow, map_natCast] at hd
    rcases mul_eq_zero.mp hd with h | h
    · exact hee h
    · exact h_step_55684 (pow_eq_zero_iff'.mp h).1
  have hsurj := Polynomial.map_surjective (IsLocalRing.residue h_step_24293) IsLocalRing.residue_surjective
  obtain ⟨g, hg⟩ := hsurj (minpoly (IsLocalRing.ResidueField h_step_24293) aux_sym_6682)
  obtain ⟨k, hk⟩ := hsurj aux_sym_1352
  have aux_sym_2075 : ∀ d : h_step_24293[X], d.map (IsLocalRing.residue h_step_24293) = 0 → ∃ r, d = C h_step_43885 * r := by
    intro d hd
    apply (Polynomial.C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    have h0 : IsLocalRing.residue h_step_24293 (d.coeff i) = 0 := by rw [← coeff_map, hd, coeff_zero]
    have hl : O.valuation (algebraMap F E (d.coeff i)) < 1 := hlt (φ (d.coeff i)) (by rw [← hρ, h0, map_zero])
    by_cases hp : ϖ = 0
    · have h_step_44196 : O.valuation (algebraMap F E (d.coeff i)) = 0 :=
        le_antisymm (by simpa [hp] using hunif _ hl) zero_le'
      have : ((d.coeff i : h_step_24293) : F) = 0 := by simpa using h_step_44196
      exact ⟨0, Subtype.ext (by simp [this])⟩
    · refine ⟨⟨(d.coeff i : F) / ϖ, ?_⟩, Subtype.ext ?_⟩
      · show algebraMap F E _ ∈ O
        rw [← O.valuation_le_one_iff, map_div₀, map_div₀]
        exact div_le_one_of_le₀ (hunif _ hl) zero_le'
      · show (d.coeff i : F) = ϖ * ((d.coeff i : F) / ϖ)
        rw [mul_div_cancel₀ _ hp]
  have h_step_12049 : (X ^ e - C ε' : h_step_24293[X]).eval₂ φ s' = 0 := by
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero]
    exact Subtype.ext (by rw [SubmonoidClass.coe_pow]; exact hs)
  have aux_sym_10209 : ∀ n : ℕ, ∀ p : h_step_24293[X], ((p.eval₂ φ s' : O) : E) ≠ 0 →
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
      have aux_sym_5102 : aeval aux_sym_6682 (p.map (IsLocalRing.residue h_step_24293)) = 0 := by rw [← h_step_23599]; exact hr0
      obtain ⟨aux_sym_5581, hqb⟩ := minpoly.dvd (IsLocalRing.ResidueField h_step_24293) aux_sym_6682 aux_sym_5102
      obtain ⟨q, hq⟩ := hsurj aux_sym_5581
      obtain ⟨r, hr⟩ := aux_sym_2075 (p - g * q) (by rw [Polynomial.map_sub, Polynomial.map_mul, hg, hq, ← hqb, sub_self])
      obtain ⟨j, hj⟩ := aux_sym_2075 (X ^ e - C ε' - g * k) (by
        rw [Polynomial.map_sub, Polynomial.map_mul, hg, hk, ← aux_sym_8713]
        simp [P0])
      have e1 : p.eval₂ φ s' = g.eval₂ φ s' * q.eval₂ φ s' + φ h_step_43885 * r.eval₂ φ s' := by
        have : p = g * q + C h_step_43885 * r := by rw [← hr]; ring
        rw [this, eval₂_add, eval₂_mul, eval₂_mul, eval₂_C]
      have e2 : (0 : O) = g.eval₂ φ s' * k.eval₂ φ s' + φ h_step_43885 * j.eval₂ φ s' := by
        have : (X ^ e - C ε' : h_step_24293[X]) = g * k + C h_step_43885 * j := by rw [← hj]; ring
        rw [← h_step_12049, this, eval₂_add, eval₂_mul, eval₂_mul, eval₂_C]
      have aux_sym_6640 : O.valuation ((k.eval₂ φ s' : O) : E) = 1 := aux_sym_3753 _ (by rw [h_step_23599, hk]; exact h_step_20224)
      have aux_sym_7858 : k.eval₂ φ s' * p.eval₂ φ s' = φ h_step_43885 * (k * r - q * j).eval₂ φ s' := by
        rw [eval₂_sub, eval₂_mul, eval₂_mul]
        linear_combination (k.eval₂ φ s') * e1 - (q.eval₂ φ s') * e2
      have h_step_38136 : O.valuation ((p.eval₂ φ s' : O) : E) =
          O.valuation (algebraMap F E ϖ) * O.valuation (((k * r - q * j).eval₂ φ s' : O) : E) := by
        have := congrArg (fun x : O => O.valuation (x : E)) aux_sym_7858
        simp only [MulMemClass.coe_mul, map_mul, aux_sym_6640, one_mul] at this
        exact this
      have h_step_30850 : O.valuation (algebraMap F E ϖ) ≠ 0 := fun h0 =>
        hp0 ((Valuation.zero_iff _).mp (by rw [h_step_38136, h0, zero_mul]))
      have h_step_25951 : (((k * r - q * j).eval₂ φ s' : O) : E) ≠ 0 := fun h0 =>
        hp0 ((Valuation.zero_iff _).mp (by rw [h_step_38136, h0, map_zero, mul_zero]))
      have hlt' : O.valuation (algebraMap F E ϖ) ^ n < O.valuation (((k * r - q * j).eval₂ φ s' : O) : E) := by
        rw [h_step_38136, pow_succ, mul_comm (O.valuation (algebraMap F E ϖ))] at hp
        exact (mul_lt_mul_iff_of_pos_right (zero_lt_iff.mpr h_step_30850)).mp hp
      obtain ⟨c, hc⟩ := ih _ h_step_25951 hlt'
      exact ⟨ϖ * c, by rw [h_step_38136, hc, map_mul, map_mul]⟩
  have aux_sym_8602 : h ≠ 0 := by rintro rfl; simp at hh
  obtain ⟨i0, aux_sym_8999, hmax⟩ := h.support.exists_max_image (fun i => O.valuation (algebraMap F E (h.coeff i)))
    (Polynomial.nonempty_support_iff.mpr aux_sym_8602)
  have hc0 : h.coeff i0 ≠ 0 := mem_support_iff.mp aux_sym_8999
  have hcoeff : ∀ i, O.valuation (algebraMap F E ((h.coeff i0)⁻¹ * h.coeff i)) ≤ 1 := by
    intro i
    by_cases hi : i ∈ h.support
    · rw [map_mul, map_mul, map_inv₀, map_inv₀, ← div_eq_inv_mul]
      exact div_le_one_of_le₀ (hmax i hi) zero_le'
    · rw [notMem_support_iff.mp hi, mul_zero, map_zero, map_zero]
      exact zero_le'
  have hlift : C (h.coeff i0)⁻¹ * h ∈ lifts h_step_24293.subtype := (lifts_iff_coeff_lifts _).mpr fun n =>
    ⟨⟨(C (h.coeff i0)⁻¹ * h).coeff n, show algebraMap F E _ ∈ O from
      (O.valuation_le_one_iff _).mp (by rw [coeff_C_mul]; exact hcoeff n)⟩, rfl⟩
  obtain ⟨p, hp⟩ := (mem_lifts _).mp hlift
  have h_step_25895 : ((p.eval₂ φ s' : O) : E) = algebraMap F E (h.coeff i0)⁻¹ * aeval s h := by
    have h1 : ((p.eval₂ φ s' : O) : E) = p.eval₂ ((algebraMap F E).comp h_step_24293.subtype) s := by
      rw [show ((p.eval₂ φ s' : O) : E) = O.subtype (p.eval₂ φ s') from rfl, Polynomial.hom_eval₂]
      rfl
    rw [h1, ← eval₂_map, hp, aeval_def, eval₂_mul, eval₂_C]
  have aux_sym_8036 : ((p.eval₂ φ s' : O) : E) ≠ 0 := by
    rw [h_step_25895]
    exact mul_ne_zero (by simpa using hc0) hh
  obtain ⟨n, hn⟩ := h_step_4221 _ aux_sym_8036
  obtain ⟨c', hc'⟩ := aux_sym_10209 n p aux_sym_8036 hn
  refine ⟨h.coeff i0 * c', ?_⟩
  have : aeval s h = algebraMap F E (h.coeff i0) * ((p.eval₂ φ s' : O) : E) := by
    rw [h_step_25895, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul]
  rw [this, map_mul, hc', map_mul, map_mul]

end aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs2128
