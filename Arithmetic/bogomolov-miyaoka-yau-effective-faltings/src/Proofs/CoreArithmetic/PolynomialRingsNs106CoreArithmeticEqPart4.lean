import Proofs.MatrixLinear.PolynomialRingsNs106PolynomialRingsNs74
import Proofs.MatrixLinear.PolynomialRingsNs106LinearMatrixLinearMem

namespace Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106

open Module TensorProduct
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_10204 : IsMatrixLinearEqPred960 := by
  intro hc hD k F _ _ _ _ X hg Q
  have hM := hc.val_eq_lem_308
  have hA := hc.artinGaloisDef_482
  have hC := hc.val_fld_270
  have hV := hc.val_fld_4816
  have matrix_inj_eq_lem_10 : Function.Injective Q.j := Q.j.toRingHom.injective
  have mvpoly_poly_matrix_exists_lem_12 : ∀ f : F, f ≠ 0 → Q.j f ≠ 0 := fun f hf h => hf (matrix_inj_eq_lem_10 (h.trans (map_zero Q.j).symm))
  have finrank_card_le_lem_54 : ∀ P' P, Q.WittSubspaceWeightNs2 P' P → Q.Y.K P' = X.K P ∧ ¬Q.PolynomialRingsNs910 P' ∧
      ∀ f, P.suppSumProdDef 0 f → P'.val (Q.j f) = algebraMap k Q.Φ (P.val f) := by
    intro P' P hab
    have hab' : ∀ f, P'.nat_deg_exists_lem (Q.j f) = P.nat_deg_exists_lem f := hab
    have hz := P.matrix_linear_exists_lem_1188 hc.val_fld_3306
    have h_step_hyp_21172 := P.matrix_linear_ne_zero_lem_230 hc.val_fld_3306
    have hz' : P'.nat_deg_exists_lem (Q.j P.polynomial_rings_exists_lem_18) = 1 := (hab' _).trans hz
    refine ⟨?_, ?_, ?_⟩
    · rw [hc.val_fld_2682 _ _ Q.Y P' _ hz', Q.frame.2, hab', hc.val_fld_2682 k F X P _ hz]
    · intro hm
      have hm' : ∀ f, P'.suppSumProdDef 0 (Q.j f) := hm
      have h1 := hm' P.polynomial_rings_exists_lem_18⁻¹
      have h2 : P'.nat_deg_exists_lem (Q.j P.polynomial_rings_exists_lem_18⁻¹) = -1 := by rw [hab', P.artin_galois_eq_lem_9850 hM h_step_hyp_21172, hz]
      rcases h1 with h1 | h1
      · exact mvpoly_poly_matrix_exists_lem_12 _ (inv_ne_zero h_step_hyp_21172) h1
      · omega
    · intro f hf
      apply P'.matrix_linear_eq_lem_226 hM hA hC hV
      have h1 := P.matrix_linear_prop_lem_254 hV hf
      have he : Q.j f - algebraMap Q.Φ Q.G (algebraMap k Q.Φ (P.val f)) =
          Q.j (f - algebraMap k F (P.val f)) := by
        rw [map_sub, AlgHom.commutes, IsScalarTower.algebraMap_apply k Q.Φ Q.G]
      rw [he]
      rcases h1 with h1 | h1
      · left; rw [h1, map_zero]
      · right; rw [hab']; exact h1
  have h_step_hyp_37938 : ∀ P', Q.PolynomialRingsNs910 P' → ∀ f, P'.nat_deg_exists_lem (Q.j f) = 0 := by
    intro P' hm f
    have hm' : ∀ f, P'.suppSumProdDef 0 (Q.j f) := hm
    by_cases hf : f = 0
    · rw [hf, map_zero, P'.artin_galois_eq_zero_lem_4]
    · have h1 := (P'.matrix_linear_iff_lem_570 (mvpoly_poly_matrix_exists_lem_12 f hf)).1 (hm' f)
      have h2 := (P'.matrix_linear_iff_lem_570 (mvpoly_poly_matrix_exists_lem_12 _ (inv_ne_zero hf))).1 (hm' f⁻¹)
      rw [map_inv₀, P'.artin_galois_eq_lem_9850 hM (mvpoly_poly_matrix_exists_lem_12 f hf)] at h2
      omega
  have h_le_hyp_11446 : ∀ P', Q.PolynomialRingsNs910 P' → 0 ≤ Q.Y.K P' := by
    intro P' hm
    have hm' : ∀ f, P'.suppSumProdDef 0 (Q.j f) := hm
    have hz := P'.matrix_linear_exists_lem_1188 hc.val_fld_3306
    have hDz := Frame.matrix_linear_ne_zero_lem_434 hC hc.val_fld_2444 hc.val_fld_2134 Q.Y P' hz
    have hx : P'.suppSumProdDef 0 Q.Y.x := by rw [Q.frame.1]; exact hm' X.x
    have h1 := ((hD Q.Φ Q.G Q.Y P' _ hz).2 Q.Y.x hx).1 1
    have h2 : ((Q.Y.D P'.polynomial_rings_exists_lem_18)⁻¹ • Q.Y.D)^[1] Q.Y.x = (Q.Y.D P'.polynomial_rings_exists_lem_18)⁻¹ := by
      rw [Function.iterate_one, Derivation.smul_apply, Q.Y.hD, smul_eq_mul, mul_one]
    rw [h2, P'.matrix_linear_iff_lem_570 (inv_ne_zero hDz), P'.artin_galois_eq_lem_9850 hM hDz] at h1
    rw [hc.val_fld_2682 _ _ Q.Y P' _ hz]
    omega
  obtain ⟨up, mvpoly_poly_ideal_exists_lem_42⟩ : ∃ up : Place k F → Place Q.Φ Q.G, ∀ P, Q.WittSubspaceWeightNs2 (up P) P :=
    ⟨fun P => Classical.choose (Q.above P).exists, fun P => Classical.choose_spec (Q.above P).exists⟩
  have linear_recurrence_eq_lem_154 : ∀ P P', Q.WittSubspaceWeightNs2 P' P → P' = up P := fun P P' h => (Q.above P).unique h (mvpoly_poly_ideal_exists_lem_42 P)
  have artin_galois_eq_lem_4704 : ∀ P' P₁ P₂, Q.WittSubspaceWeightNs2 P' P₁ → Q.WittSubspaceWeightNs2 P' P₂ → P₁ = P₂ := by
    intro P' P₁ P₂ h₁ h₂
    have h₁' : ∀ f, P'.nat_deg_exists_lem (Q.j f) = P₁.nat_deg_exists_lem f := h₁
    have h₂' : ∀ f, P'.nat_deg_exists_lem (Q.j f) = P₂.nat_deg_exists_lem f := h₂
    apply Place.matrix_linear_eq_lem_12806
    ext f
    rw [hc.val_fld_892 k F P₁ f, hc.val_fld_892 k F P₂ f]
    unfold Place.suppSumProdDef
    rw [← h₁' f, ← h₂' f]
  have h_step_hyp_50062 : ∀ P', Q.PolynomialRingsNs910 P' → Q.Y.K P' = 0 := by
    have IsPolyCoeffNatDegLePred6 : Q.Y.K.deg_ne_lem = X.K.deg_ne_lem := by
      rw [hc.val_fld_2456 _ _ Q.Y, hc.val_fld_2456 k F X, Q.finrank_mem_lem_8]
    have hsplit := Finset.sum_filter_add_sum_filter_not Q.Y.K.support (fun P' => ∃ P, Q.WittSubspaceWeightNs2 P' P)
      (fun P' => Q.Y.K P')
    have h_step_hyp_6472 : Q.Y.K.support.filter (fun P' => ∃ P, Q.WittSubspaceWeightNs2 P' P) = X.K.support.image up := by
      ext P'
      simp only [Finset.mem_filter, Finsupp.mem_support_iff, Finset.mem_image]
      constructor
      · rintro ⟨h0, P, hP⟩
        refine ⟨P, ?_, (linear_recurrence_eq_lem_154 P P' hP).symm⟩
        rwa [← (finrank_card_le_lem_54 P' P hP).1]
      · rintro ⟨P, hP, rfl⟩
        exact ⟨by rwa [(finrank_card_le_lem_54 _ P (mvpoly_poly_ideal_exists_lem_42 P)).1], P, mvpoly_poly_ideal_exists_lem_42 P⟩
    have h_step_hyp_19662 : X.K.deg_ne_lem = ∑ P ∈ X.K.support, X.K P := rfl
    have h_step_hyp_55956 : Q.Y.K.deg_ne_lem = ∑ P' ∈ Q.Y.K.support, Q.Y.K P' := rfl
    have hsum : ∑ P' ∈ X.K.support.image up, Q.Y.K P' = X.K.deg_ne_lem := by
      rw [Finset.sum_image (fun P₁ _ P₂ _ h => artin_galois_eq_lem_4704 _ P₁ P₂ (mvpoly_poly_ideal_exists_lem_42 P₁) (by rw [h]; exact mvpoly_poly_ideal_exists_lem_42 P₂)), h_step_hyp_19662]
      exact Finset.sum_congr rfl fun P _ => (finrank_card_le_lem_54 _ P (mvpoly_poly_ideal_exists_lem_42 P)).1
    have h_prod_mem_hyp_4 : ∑ P' ∈ Q.Y.K.support.filter (fun P' => ¬∃ P, Q.WittSubspaceWeightNs2 P' P), Q.Y.K P' = 0 := by
      rw [h_step_hyp_6472, hsum] at hsplit
      linarith
    have hnn : ∀ x ∈ Q.Y.K.support.filter (fun P' => ¬∃ P, Q.WittSubspaceWeightNs2 P' P), 0 ≤ Q.Y.K x := by
      intro x hx
      have hx' := (Finset.mem_filter.1 hx).2
      rcases Q.card_le_lem_860 x with ⟨P, hP⟩ | h
      · exact absurd ⟨P, hP⟩ hx'
      · exact h_le_hyp_11446 x h
    intro P' hm
    by_contra coeff_ne_zero_of_val_lem
    have hnot : ¬∃ P, Q.WittSubspaceWeightNs2 P' P := fun ⟨P, hP⟩ => (finrank_card_le_lem_54 P' P hP).2.1 hm
    have hmem : P' ∈ Q.Y.K.support.filter (fun P' => ¬∃ P, Q.WittSubspaceWeightNs2 P' P) :=
      Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 coeff_ne_zero_of_val_lem, hnot⟩
    exact coeff_ne_zero_of_val_lem ((Finset.sum_eq_zero_iff_of_nonneg hnn).1 h_prod_mem_hyp_4 P' hmem)
  refine ⟨finrank_card_le_lem_54, fun P' hm => ⟨h_step_hyp_50062 P' hm, ?_, h_step_hyp_37938 P' hm, ?_⟩⟩
  · have hm' : ∀ f, P'.suppSumProdDef 0 (Q.j f) := hm
    have hz := P'.matrix_linear_exists_lem_1188 hc.val_fld_3306
    have hDz := Frame.matrix_linear_ne_zero_lem_434 hC hc.val_fld_2444 hc.val_fld_2134 Q.Y P' hz
    have hx : P'.suppSumProdDef 0 Q.Y.x := by rw [Q.frame.1]; exact hm' X.x
    obtain ⟨w, hw⟩ : ∃ w, w = Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x) := ⟨_, rfl⟩
    rw [← hw]
    have hw1 : P'.suppSumProdDef 1 w := hw ▸ P'.matrix_linear_prop_lem_254 hV hx
    have h_le_hyp_2874 : Q.Y.D w = 1 := by rw [hw, map_sub, Q.Y.hD, Derivation.map_algebraMap, sub_zero]
    have hw0 : w ≠ 0 := fun h => by rw [h, map_zero] at h_le_hyp_2874; exact zero_ne_one h_le_hyp_2874
    have hwo : 1 ≤ P'.nat_deg_exists_lem w := (P'.matrix_linear_iff_lem_570 hw0).1 hw1
    have h_eventually_hyp_194 : (((Q.Y.D P'.polynomial_rings_exists_lem_18)⁻¹ • Q.Y.D).restrictScalars ℤ) P'.polynomial_rings_exists_lem_18 = 1 := by
      show (Q.Y.D P'.polynomial_rings_exists_lem_18)⁻¹ • Q.Y.D P'.polynomial_rings_exists_lem_18 = 1
      rw [smul_eq_mul, inv_mul_cancel₀ hDz]
    have haw : (((Q.Y.D P'.polynomial_rings_exists_lem_18)⁻¹ • Q.Y.D).restrictScalars ℤ) w = (Q.Y.D P'.polynomial_rings_exists_lem_18)⁻¹ := by
      show (Q.Y.D P'.polynomial_rings_exists_lem_18)⁻¹ • Q.Y.D w = _
      rw [h_le_hyp_2874, smul_eq_mul, mul_one]
    have h3 := (((hD Q.Φ Q.G Q.Y P' _ hz).1 0 _ (matrix_linear_eq_lem_294 _)).2.2 (by rw [h_eventually_hyp_194]; exact one_ne_zero)
      (by rw [h_eventually_hyp_194, P'.artin_galois_eq_zero_lem_10 hM]) w (by omega)).2
    rw [haw, P'.artin_galois_eq_lem_9850 hM hDz, ← hc.val_fld_2682 _ _ Q.Y P' _ hz, h_step_hyp_50062 P' hm] at h3
    omega
  · have hm' : ∀ f, P'.suppSumProdDef 0 (Q.j f) := hm
    refine ⟨{ toFun := fun f => P'.val (Q.j f)
              map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_, commutes' := ?_ },
      fun f => rfl⟩
    · show P'.val (Q.j 1) = 1
      rw [map_one, ← map_one (algebraMap Q.Φ Q.G), P'.val_iff_lem_102 hM hA hC hV]
    · intro a b
      show P'.val (Q.j (a * b)) = P'.val (Q.j a) * P'.val (Q.j b)
      rw [map_mul, P'.artin_galois_mem_lem_24 hM hA hC hV (hm' a) (hm' b)]
    · show P'.val (Q.j 0) = 0
      rw [map_zero, ← map_zero (algebraMap Q.Φ Q.G), P'.val_iff_lem_102 hM hA hC hV]
    · intro a b
      show P'.val (Q.j (a + b)) = P'.val (Q.j a) + P'.val (Q.j b)
      rw [map_add, P'.artin_galois_mem_lem_22 hM hA hC hV (hm' a) (hm' b)]
    · intro c
      show P'.val (Q.j (algebraMap k F c)) = algebraMap k Q.Φ c
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply k Q.Φ Q.G, P'.val_iff_lem_102 hM hA hC hV]

end Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106
