module
public import Proofs.NumberField.NumberFieldMvpolyPoly9
public import Proofs.NumberField.NumberFieldPlaceValuation3

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs1945.AuxNs764.AuxNs3141
open NumberField IsDedekindDomain

theorem aux_decl_535 : numberFieldMvpolyAlgHomDef_9 := by
  intro L K _ _ _ _ n u w O hG _ hrank P hP
  classical
  have hsupp : P.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (by
    rwa [Ne, MvPolynomial.support_eq_empty])
  obtain ⟨d, hd, hmax⟩ := P.support.exists_max_image (fun d => w.valuation L (P.coeff d)) hsupp
  have hcd : P.coeff d ≠ 0 := MvPolynomial.mem_support_iff.1 hd
  have hle : ∀ d', w.valuation L (P.coeff d') ≤ w.valuation L (P.coeff d) := by
    intro d'
    by_cases h : d' ∈ P.support
    · exact hmax d' h
    · rw [MvPolynomial.notMem_support_iff.1 h, map_zero]
      exact zero_le'
  refine ⟨d, hcd, hle, ?_⟩
  set P' := MvPolynomial.C (P.coeff d)⁻¹ * P with hP'
  have h_step_10619 : ∀ d', P'.coeff d' = (P.coeff d)⁻¹ * P.coeff d' := fun d' => MvPolynomial.coeff_C_mul _ _ _
  have aux_sym_10642 : 0 < w.valuation L (P.coeff d) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hcd)
  have h_step_12138 : ∀ d', w.valuation L (P'.coeff d') ≤ 1 := by
    intro d'
    rw [h_step_10619, map_mul, map_inv₀, inv_mul_le_iff₀ aux_sym_10642, mul_one]
    exact hle d'
  have h_step_53420 : P'.coeff d = 1 := by rw [h_step_10619, inv_mul_cancel₀ hcd]
  have hx : MvPolynomial.aeval u P' ∈ O := (hG P').2 h_step_12138
  obtain ⟨l, hl, h_step_45958⟩ := AuxNs1508.prime_lt_of_number_field_lem_2 w
  have aux_sym_2439 : (l : L) ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
  have h_step_508 : 0 < w.valuation L (l : L) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 aux_sym_2439)
  have hunit : O.valuation (MvPolynomial.aeval u P') = 1 := by
    by_contra aux_sym_8036
    have hlt : O.valuation (MvPolynomial.aeval u P') < 1 :=
      lt_of_le_of_ne ((O.valuation_le_one_iff _).2 hx) aux_sym_8036
    obtain ⟨k, hk⟩ : ∃ k : ℕ, MvPolynomial.aeval u P' ^ k * (algebraMap L K (l : L))⁻¹ ∈ O := by
      by_cases hx0 : MvPolynomial.aeval u P' = 0
      · exact ⟨1, by rw [hx0, pow_one, zero_mul]; exact O.zero_mem⟩
      · refine hrank (l : L) aux_sym_2439 h_step_45958 _ hx fun hinv => ?_
        have h2 := (O.valuation_le_one_iff _).2 hinv
        rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx0))] at h2
        exact absurd hlt (not_lt.2 h2)
    have aux_sym_8159 : MvPolynomial.aeval u (MvPolynomial.C (l : L)⁻¹ * P' ^ k) ∈ O := by
      rw [map_mul, map_pow, MvPolynomial.aeval_C, map_inv₀, mul_comm]
      exact hk
    have h_step_41736 : ∀ d', w.valuation L ((P' ^ k).coeff d') < 1 := by
      intro d'
      have h := (hG _).1 aux_sym_8159 d'
      rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀, inv_mul_le_iff₀ h_step_508, mul_one] at h
      exact lt_of_le_of_lt h h_step_45958
    set A := (w.valuation L).valuationSubring with hA
    have h_step_11608 : ∀ d', P'.coeff d' ∈ A := fun d' => (Valuation.mem_valuationSubring_iff _ _).2 (h_step_12138 d')
    let aux_sym_9621 : MvPolynomial (Fin n) A :=
      ∑ d' ∈ P'.support, MvPolynomial.monomial d' ⟨P'.coeff d', h_step_11608 d'⟩
    have h_step_9001 : ∀ d', ((aux_sym_9621.coeff d' : A) : L) = P'.coeff d' := by
      intro d'
      simp only [aux_sym_9621, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
      split_ifs with h
      · rfl
      · rw [MvPolynomial.notMem_support_iff.1 h]
        rfl
    have aux_sym_5060 : MvPolynomial.map A.subtype aux_sym_9621 = P' :=
      MvPolynomial.ext _ _ fun d' => by rw [MvPolynomial.coeff_map]; exact h_step_9001 d'
    have h_step_3887 : ∀ x : L, w.valuation L x < 1 ↔ A.valuation x < 1 := fun x => by
      rw [← not_le, ← not_le]
      exact not_congr (by simpa only [map_one] using
        Valuation.isEquiv_valuation_valuationSubring (w.valuation L) 1 x)
    have hres : MvPolynomial.map (IsLocalRing.residue A) (aux_sym_9621 ^ k) = 0 := by
      refine MvPolynomial.ext _ _ fun d' => ?_
      rw [MvPolynomial.coeff_map]
      change IsLocalRing.residue A ((aux_sym_9621 ^ k).coeff d') = 0
      rw [IsLocalRing.residue_eq_zero_iff,
        ValuationSubring.valuation_lt_one_iff, ← h_step_3887]
      have h := h_step_41736 d'
      rwa [← aux_sym_5060, ← map_pow, MvPolynomial.coeff_map] at h
    have h_step_10306 : MvPolynomial.map (IsLocalRing.residue A) aux_sym_9621 ≠ 0 := by
      intro h
      have h1 := congrArg (fun p => p.coeff d) h
      simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_zero] at h1
      have h2 : aux_sym_9621.coeff d = 1 := Subtype.ext (by rw [h_step_9001, h_step_53420]; rfl)
      rw [h2, map_one] at h1
      exact one_ne_zero h1
    exact h_step_10306 (IsReduced.eq_zero _ ⟨k, (map_pow _ _ _).symm.trans hres⟩)
  have h_step_44488 : P = MvPolynomial.C (P.coeff d) * P' := by
    rw [hP', ← mul_assoc, ← map_mul, mul_inv_cancel₀ hcd, map_one, one_mul]
  conv_lhs => rw [h_step_44488]
  rw [map_mul, MvPolynomial.aeval_C, map_mul, hunit, mul_one]

end aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs1945.AuxNs764.AuxNs3141
