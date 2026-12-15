module
public import Proofs.ArtinGalois.ArtinGaloisNs2170ArtinGaloisEqPart5

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V IntermediateField
open scoped WithZero

namespace ArtinGaloisNs2170

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [CoreArithmeticNs2252 k F]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
private theorem artin_galois_eq_lem_9104 (P : CoreArithmeticNs226 k F) {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) :
    P.nat_deg_exists_lem (f / g) = P.nat_deg_exists_lem f - P.nat_deg_exists_lem g := by
  have hinv := P.artin_galois_eq_zero_lem_668 g (-1)
  rw [zpow_neg_one] at hinv
  rw [div_eq_mul_inv, P.artin_galois_ne_zero_lem_4 hf (inv_ne_zero hg)]
  linarith

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
private theorem finrank_eq_of_submodule_lem_42 {s : F} (hs : s ≠ 0) (V : Submodule k F) :
    Module.finrank k (V.map (LinearMap.mulLeft k s)) = Module.finrank k V :=
  (Submodule.equivMapOfInjective (LinearMap.mulLeft k s) (mul_right_injective₀ hs) V).finrank_eq.symm

private theorem artin_galois_eq_zero_lem_884 {A B : CoreArithmeticNs1746 k F} {f : F} (hAB : A ≤ B + val_iff_lem_160 k f)
    (hB : tensorLiouvilleDef_12 B = 0) : tensorLiouvilleDef_12 A = 0 := by
  have hle : tensorLiouvilleDef_12 A ≤ tensorLiouvilleDef_12 (B + val_iff_lem_160 k f) := Submodule.finrank_mono (artin_galois_le_lem_3462 hAB)
  rw [artin_galois_eq_lem_1180 (submodule_exists_lem_94 f)] at hle
  omega

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
private theorem artin_galois_eq_lem_3662 {D D' : CoreArithmeticNs1746 k F} {s s' : F} (hs : s ∈ matrixDef_200 D')
    (hs' : s' ∈ matrixDef_200 D') (hs0 : s ≠ 0) (h_ne_zero_hyp_1960 : s' ≠ 0)
    (h_supp_mem_hyp_54 : ∀ P : CoreArithmeticNs226 k F, P.nat_deg_exists_lem s = -D' P ∨ P.nat_deg_exists_lem s' = -D' P) :
    (matrixDef_200 D).map (LinearMap.mulLeft k s) ⊓ (matrixDef_200 D).map (LinearMap.mulLeft k s') =
      (matrixDef_200 (D - D')).map (LinearMap.mulLeft k (s * s')) := by
  apply le_antisymm
  · rintro x ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
    simp only [LinearMap.mulLeft_apply] at hab ⊢
    refine ⟨a / s', ?_, by simp only [LinearMap.mulLeft_apply]; field_simp⟩
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    have polynomial_rings_eq_lem_496 : b ≠ 0 := by
      rintro rfl
      simp [hs0, ha0] at hab
    have hba : a / s' = b / s := by
      rw [div_eq_div_iff h_ne_zero_hyp_1960 hs0]
      linear_combination -hab
    show a / s' ∈ matrixDef_200 (D - D')
    rw [artin_galois_iff_lem_798 (div_ne_zero ha0 h_ne_zero_hyp_1960)]
    intro P
    rcases h_supp_mem_hyp_54 P with h | h
    · rw [hba, artin_galois_eq_lem_9104 P polynomial_rings_eq_lem_496 hs0, h, Finsupp.sub_apply]
      have := (artin_galois_iff_lem_798 polynomial_rings_eq_lem_496).1 hb P
      linarith
    · rw [artin_galois_eq_lem_9104 P ha0 h_ne_zero_hyp_1960, h, Finsupp.sub_apply]
      have := (artin_galois_iff_lem_798 ha0).1 ha P
      linarith
  · rintro x ⟨c, hc, rfl⟩
    have hD : D' + (D - D') = D := add_sub_cancel D' D
    refine ⟨⟨s' * c, hD ▸ artin_galois_mem_lem_690 hs' hc, ?_⟩, ⟨s * c, hD ▸ artin_galois_mem_lem_690 hs hc, ?_⟩⟩ <;>
      simp only [LinearMap.mulLeft_apply] <;> ring

theorem artin_galois_eq_lem_3328 {W D D' : CoreArithmeticNs1746 k F} (hW : LinearRecurrenceNs6 W) {s s' : F} (hs : s ∈ matrixDef_200 D') (hs' : s' ∈ matrixDef_200 D')
    (hs0 : s ≠ 0) (h_ne_zero_hyp_1960 : s' ≠ 0) (h_supp_mem_hyp_54 : ∀ P : CoreArithmeticNs226 k F, P.nat_deg_exists_lem s = -D' P ∨ P.nat_deg_exists_lem s' = -D' P)
    (h_mem_hyp_1406 : tensorLiouvilleDef_12 (W - D + D') = 0) :
    matrixDef_200 (D + D') = (matrixDef_200 D).map (LinearMap.mulLeft k s) ⊔ (matrixDef_200 D).map (LinearMap.mulLeft k s') := by
  have hE : 0 ≤ val_iff_lem_160 k s + D' := (artin_galois_iff_lem_658 hs0).1 hs
  have h_le_hyp_4372 : tensorLiouvilleDef_12 (W - D) = 0 := artin_galois_eq_zero_lem_884 (f := s) (B := W - D + D') (by
    rw [Finsupp.le_def] at hE ⊢
    intro P
    have := hE P
    simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply,
      Finsupp.coe_zero, Pi.zero_apply] at this ⊢
    linarith) h_mem_hyp_1406
  have h_step_hyp_3178 : tensorLiouvilleDef_12 (W - (D + D')) = 0 := artin_galois_eq_zero_lem_884 (f := s * s) (B := W - D + D') (by
    rw [witt_subspace_ne_zero_lem_262 hs0 hs0]
    rw [Finsupp.le_def] at hE ⊢
    intro P
    have := hE P
    simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply,
      Finsupp.coe_zero, Pi.zero_apply] at this ⊢
    linarith) h_mem_hyp_1406
  have r1 := hW (D + D')
  have r2 := hW D
  have matrix_linear_le_lem_238 := hW (D - D')
  rw [show W - (D - D') = W - D + D' by abel, h_mem_hyp_1406] at matrix_linear_le_lem_238
  rw [h_step_hyp_3178] at r1
  rw [h_le_hyp_4372] at r2
  rw [map_add] at r1
  rw [map_sub] at matrix_linear_le_lem_238
  have hinf := Submodule.finrank_sup_add_finrank_inf_eq ((matrixDef_200 D).map (LinearMap.mulLeft k s))
    ((matrixDef_200 D).map (LinearMap.mulLeft k s'))
  rw [artin_galois_eq_lem_3662 hs hs' hs0 h_ne_zero_hyp_1960 h_supp_mem_hyp_54, finrank_eq_of_submodule_lem_42 (mul_ne_zero hs0 h_ne_zero_hyp_1960),
    finrank_eq_of_submodule_lem_42 hs0, finrank_eq_of_submodule_lem_42 h_ne_zero_hyp_1960] at hinf
  have hle : (matrixDef_200 D).map (LinearMap.mulLeft k s) ⊔ (matrixDef_200 D).map (LinearMap.mulLeft k s') ≤
      matrixDef_200 (D + D') := by
    refine sup_le (Submodule.map_le_iff_le_comap.2 fun a ha => ?_)
      (Submodule.map_le_iff_le_comap.2 fun a ha => ?_) <;>
    · rw [Submodule.mem_comap, LinearMap.mulLeft_apply, add_comm]
      exact artin_galois_mem_lem_690 (by assumption) ha
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  change _ = tensorLiouvilleDef_12 (D + D')
  change _ + tensorLiouvilleDef_12 (D - D') = tensorLiouvilleDef_12 D + tensorLiouvilleDef_12 D at hinf
  omega
end ArtinGaloisNs2170
