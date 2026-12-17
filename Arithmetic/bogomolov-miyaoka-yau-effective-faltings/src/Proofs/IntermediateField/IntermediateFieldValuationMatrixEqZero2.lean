import Proofs.IntermediateField.IntermediateFieldValuationDerivation32
import Proofs.Galois.GaloisIntermediateFieldMatrixIff

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18

open Module AuxNs6291 IntermediateField AuxNs36
open scoped NNReal Classical Matrix

namespace AuxNs3468

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
  {b : Valuation Ω ℝ≥0} {S : AuxNs5357 L} {M : AuxStruct121 Ω F S}

theorem aux_eq_zero_lem_828 (hC : AuxNs2638) (hM : AuxNs4937 b M) {γ : S.aux_sym_10325}
    (hR : ∀ f, f ∈ auxDef_2326 M γ ↔ M.v γ.1 f ≤ 1 ∧ γ.2.aux_decl_218 0 (M.red γ.1 f)) {u : F} (h0 : u ≠ 0)
    (hu : u ∈ auxDef_2326 M γ) (hu' : u⁻¹ ∈ auxDef_2326 M γ) :
    M.v γ.1 u = 1 ∧ γ.2.aux_sym_61 (M.red γ.1 u) = 0 := by
  obtain ⟨h1, h_step_48525⟩ := (hR u).1 hu
  obtain ⟨h2, h2'⟩ := (hR _).1 hu'
  have aux_sym_6589 : M.v γ.1 u = 1 := by
    refine le_antisymm h1 ?_
    calc (1 : ℝ≥0) = M.v γ.1 (u * u⁻¹) := by rw [mul_inv_cancel₀ h0, map_one]
      _ = M.v γ.1 u * M.v γ.1 u⁻¹ := map_mul _ _ _
      _ ≤ M.v γ.1 u * 1 := by gcongr
      _ = M.v γ.1 u := mul_one _
  have hr : M.red γ.1 u ≠ 0 := (hM.toAuxStruct159.aux_iff_lem_2068 h1).mp aux_sym_6589
  refine ⟨aux_sym_6589, ?_⟩
  rw [hM.toAuxStruct159.aux_eq_lem_11444 aux_sym_6589] at h2'
  have a1 := (γ.2.aux_iff_lem_967 hr).mp h_step_48525
  have a2 := (γ.2.aux_iff_lem_967 (inv_ne_zero hr)).mp h2'
  rw [γ.2.aux_eq_lem_15486 hC.aux_sym_7194 hr] at a2
  omega

theorem aux_eq_lem_3605 (hC : AuxNs2638) (hM : AuxNs4937 b M) {γ : S.aux_sym_10325}
    (hR : ∀ f, f ∈ auxDef_2326 M γ ↔ M.v γ.1 f ≤ 1 ∧ γ.2.aux_decl_218 0 (M.red γ.1 f)) {q g : F} {k : ℕ} (hq : q ≠ 0)
    (hg : g ≠ 0) (aux_sym_1515 : (auxDef_2326 M γ).valuation q = (auxDef_2326 M γ).valuation (g * M.par γ ^ k)) :
    M.v γ.1 (q / g) = 1 ∧ γ.2.aux_sym_61 (M.red γ.1 (q / g)) = k := by
  obtain ⟨h_step_9840, hpo, -⟩ := hM.par γ
  have hpr : M.red γ.1 (M.par γ) ≠ 0 := by
    intro h
    rw [h, aux_sym_9762.aux_sym_210] at hpo
    exact zero_ne_one hpo
  have h_step_40064 : M.v γ.1 (M.par γ) = 1 := (hM.toAuxStruct159.aux_iff_lem_2068 h_step_9840.2.1).mpr hpr
  have hp0 : M.par γ ≠ 0 := by
    rintro h
    rw [h, map_zero] at h_step_40064
    exact zero_ne_one h_step_40064
  have hgp : g * M.par γ ^ k ≠ 0 := mul_ne_zero hg (pow_ne_zero _ hp0)
  have hu : q / (g * M.par γ ^ k) ∈ auxDef_2326 M γ := (aux_lem_474 _ hgp).mp aux_sym_1515.le
  have hu' : (q / (g * M.par γ ^ k))⁻¹ ∈ auxDef_2326 M γ := by
    rw [inv_div]
    exact (aux_lem_474 _ hq).mp aux_sym_1515.ge
  obtain ⟨huv, huo⟩ := aux_eq_zero_lem_828 hC hM hR (div_ne_zero hq hgp) hu hu'
  have e : q / g = M.par γ ^ k * (q / (g * M.par γ ^ k)) := by
    field_simp
  have hpk : M.v γ.1 (M.par γ ^ k) = 1 := by rw [map_pow, h_step_40064, one_pow]
  rw [e, map_mul, hpk, huv, mul_one]
  refine ⟨rfl, ?_⟩
  rw [hM.toAuxStruct159.aux_sym_6601 γ.1 _ _ hpk.le huv.le, hM.toAuxStruct159.aux_eq_lem_5221 h_step_9840.2.1,
    hC.aux_sym_7194 _ _ _ _ _ (pow_ne_zero _ hpr) ((hM.toAuxStruct159.aux_iff_lem_2068 huv.le).mp huv),
    γ.2.aux_lem_108 hC.aux_sym_7194 hpr, hpo, huo]
  ring

end AuxNs3468

open AuxNs3468 in
theorem aux_sym_4496 : auxDef_10876 := by
  intro hK hLK L Ω F _ _ _ _ _ _ t hB X b S M hM P hP n k q G _ aux_sym_2439 hG
  have hC := hK.aux_sym_5632
  have h_step_4125 := hLK.rings L Ω F t hB X b S M hM
  set D : AuxNs84 Ω F := aux_decl_448 Ω q + n • X.K with hD
  have aux_sym_4293 : ∀ β ∈ P, ∑ᶠ (y) (_ : M.Over y β), y.aux_sym_61 (q / G β) = 2 * k := by
    intro β hβ
    have h_step_29365 : S.aux_sym_2786 β ∈ P ∨ S.aux_sym_2786 (S.aux_sym_2786 β) ∈ P := Or.inr (by rwa [S.aux_sym_5386])
    obtain ⟨h_step_41509, h_step_41784, -, aux_sym_1515⟩ := hG β (Or.inl hβ)
    obtain ⟨h_step_45996, h_step_32924, -, h_step_34727⟩ := hG (S.aux_sym_2786 β) h_step_29365
    obtain ⟨hv1, h_step_6791⟩ := aux_eq_lem_3605 hC hM (h_step_4125.2 β).1 aux_sym_2439 h_step_41509 aux_sym_1515
    obtain ⟨aux_sym_3543, h_step_38745⟩ := aux_eq_lem_3605 hC hM (h_step_4125.2 (S.aux_sym_2786 β)).1 aux_sym_2439 h_step_45996 h_step_34727
    have hw : G (S.aux_sym_2786 β) / G β ∈ auxDef_2326 M (S.aux_sym_2786 β) :=
      ((h_step_4125.2 (S.aux_sym_2786 β)).2.2.2 _ (by rw [M.aux_lem_29337]; exact h_step_41784)).1
    have hw' : (G (S.aux_sym_2786 β) / G β)⁻¹ ∈ auxDef_2326 M (S.aux_sym_2786 β) := by
      rw [inv_div]
      have := h_step_32924
      rw [S.aux_sym_5386] at this
      exact ((h_step_4125.2 (S.aux_sym_2786 β)).2.2.2 _ this).1
    obtain ⟨hwv, hwo⟩ := aux_eq_zero_lem_828 hC hM (h_step_4125.2 (S.aux_sym_2786 β)).1 (div_ne_zero h_step_45996 h_step_41509) hw hw'
    have e : q / G β = q / G (S.aux_sym_2786 β) * (G (S.aux_sym_2786 β) / G β) := by
      field_simp
    have h_step_38136 : M.v (S.aux_sym_2786 β).1 (q / G β) = 1 := by rw [e, map_mul, aux_sym_3543, hwv, mul_one]
    have aux_sym_8119 := hM.slope β (q / G β) 1 1 (by rw [one_smul]; exact hv1) (by rw [one_smul]; exact h_step_38136)
    rw [one_smul, h_step_6791] at aux_sym_8119
    simp only [hP hβ, ↓reduceIte] at aux_sym_8119
    unfold AuxStruct121.Over at aux_sym_8119 ⊢
    rw [aux_sym_8119, e, hM.toAuxStruct159.aux_sym_6601 _ _ _ aux_sym_3543.le hwv.le,
      hC.aux_sym_7194 _ _ _ _ _ ((hM.toAuxStruct159.aux_iff_lem_2068 aux_sym_3543.le).mp aux_sym_3543) ((hM.toAuxStruct159.aux_iff_lem_2068 hwv.le).mp hwv),
      h_step_38745, hwo]
    ring
  have key : ∀ β ∈ P, ∑ y ∈ D.support, (if M.Over y β then D y else 0) = 2 * k := by
    intro β hβ
    obtain ⟨h_step_41509, -, h_step_26621, -⟩ := hG β (Or.inl hβ)
    rw [← finsum_eq_sum_of_support_subset (fun y => if M.Over y β then D y else 0) ?_, ← aux_sym_4293 β hβ]
    · refine finsum_congr fun y => ?_
      rw [finsum_eq_if]
      split_ifs with h
      · rw [hD, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, aux_sym_171 hC.fld_2726 aux_sym_2439,
          y.aux_eq_lem_10546 hC.aux_sym_7194 aux_sym_2439 h_step_41509, h_step_26621 y h]
        ring
      · rfl
    · intro y hy
      rw [Function.mem_support] at hy
      split_ifs at hy
      · exact Finsupp.mem_support_iff.mpr hy
      · exact absurd rfl hy
  unfold sum_aux_3
  rw [← hD, Finsupp.sum]
  calc ∑ y ∈ D.support, (D y : ℝ) * ∑ β ∈ P with M.Over y β, M.aux_sym_272 β / 2
      = ∑ β ∈ P, M.aux_sym_272 β / 2 * ((∑ y ∈ D.support, (if M.Over y β then D y else 0) : ℤ) : ℝ) := by
        simp_rw [Finset.sum_filter, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ => ?_
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> ring
    _ = ∑ β ∈ P, M.aux_sym_272 β / 2 * ((2 * k : ℤ) : ℝ) := Finset.sum_congr rfl fun β hβ => by rw [key β hβ]
    _ ≤ k * ∑ β ∈ P, M.aux_sym_272 β := by
        rw [Finset.mul_sum]
        refine le_of_eq (Finset.sum_congr rfl fun β _ => ?_)
        push_cast
        ring

end aux_sym_5167.AuxNs6225.AuxNs18
