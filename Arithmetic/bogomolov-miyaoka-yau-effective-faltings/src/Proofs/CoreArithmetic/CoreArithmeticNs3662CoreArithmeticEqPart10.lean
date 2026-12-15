import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

namespace Arithmetic2.CoreArithmeticNs3662

theorem core_arithmetic_eq_lem_14856 : IsArtinGaloisEqPred460 := by
  intro hM hA hC hR hP k F E _ _ _ _ _ _ _ _ _ _ Q f hf
  have hz := (Q.IsPolynomialRingsLePred F).matrix_linear_exists_lem_1188 hP
  have h_step_hyp_21172 : (Q.IsPolynomialRingsLePred F).polynomial_rings_exists_lem_18 ≠ 0 := (Q.IsPolynomialRingsLePred F).matrix_linear_ne_zero_lem_230 hP
  obtain ⟨z, h_step_hyp_5108⟩ : ∃ z, z = (Q.IsPolynomialRingsLePred F).polynomial_rings_exists_lem_18 := ⟨_, rfl⟩
  rw [← h_step_hyp_5108] at hz h_step_hyp_21172
  have h_step_hyp_30336 : ∀ a : F, a ∈ (Q.IsPolynomialRingsLePred F).R → algebraMap F E a ∈ Q.R := fun a ha =>
    ValuationSubring.mem_comap.mp ha
  have h_ne_hyp_282 : ∀ a : F, a ≠ 0 → (Q.IsPolynomialRingsLePred F).nat_deg_exists_lem a = 0 → Q.nat_deg_exists_lem (algebraMap F E a) = 0 := by
    intro a ha h0
    have ha' : algebraMap F E a ≠ 0 := (map_ne_zero _).mpr ha
    have h1 : a ∈ (Q.IsPolynomialRingsLePred F).R := (hR k F _ a).mpr (Or.inr (by omega))
    have h2 : a⁻¹ ∈ (Q.IsPolynomialRingsLePred F).R :=
      (hR k F _ a⁻¹).mpr (Or.inr (by rw [(Q.IsPolynomialRingsLePred F).artin_galois_eq_lem_9850 hM ha]; omega))
    have g1 := ((hR k E Q _).mp (h_step_hyp_30336 a h1)).resolve_left ha'
    have g2 := ((hR k E Q _).mp (h_step_hyp_30336 _ h2)).resolve_left (by simpa using ha')
    rw [map_inv₀, Q.artin_galois_eq_lem_9850 hM ha'] at g2
    omega
  have h_abs_hyp_52 : 0 ≤ Q.nat_deg_exists_lem (algebraMap F E z) := by
    have h1 : z ∈ (Q.IsPolynomialRingsLePred F).R := (hR k F _ z).mpr (Or.inr (by omega))
    exact ((hR k E Q _).mp (h_step_hyp_30336 z h1)).resolve_left ((map_ne_zero _).mpr h_step_hyp_21172)
  have hfu : f = z ^ ((Q.IsPolynomialRingsLePred F).nat_deg_exists_lem f) * (f * z ^ (-(Q.IsPolynomialRingsLePred F).nat_deg_exists_lem f)) := by
    rw [← mul_assoc, mul_comm (z ^ _) f, mul_assoc, ← zpow_add₀ h_step_hyp_21172, add_neg_cancel, zpow_zero, mul_one]
  have hu0 : f * z ^ (-(Q.IsPolynomialRingsLePred F).nat_deg_exists_lem f) ≠ 0 := mul_ne_zero hf (zpow_ne_zero _ h_step_hyp_21172)
  have finrank_le_lem_38 : (Q.IsPolynomialRingsLePred F).nat_deg_exists_lem (f * z ^ (-(Q.IsPolynomialRingsLePred F).nat_deg_exists_lem f)) = 0 := by
    rw [hM k F _ _ _ hf (zpow_ne_zero _ h_step_hyp_21172), (Q.IsPolynomialRingsLePred F).artin_galois_eq_zero_lem_668 hM h_step_hyp_21172, hz]
    ring
  have h_step_hyp_4904 := h_ne_hyp_282 _ hu0 finrank_le_lem_38
  unfold Place.matrix_linear_ne_zero_lem_412
  rw [← h_step_hyp_5108, Int.toNat_of_nonneg h_abs_hyp_52]
  conv_lhs => rw [hfu]
  rw [map_mul, map_zpow₀, hM k E Q _ _ (zpow_ne_zero _ ((map_ne_zero _).mpr h_step_hyp_21172)) ((map_ne_zero _).mpr hu0),
    Q.artin_galois_eq_zero_lem_668 hM ((map_ne_zero _).mpr h_step_hyp_21172), h_step_hyp_4904]
  ring

end Arithmetic2.CoreArithmeticNs3662
