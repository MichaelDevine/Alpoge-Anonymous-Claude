module
public import Proofs.PolynomialRings.PolynomialRingsNs1762PolynomialRingsNe

@[expose] public section

noncomputable section
namespace Arithmetic2.ArtinGaloisNs1256.PolynomialRingsNs1762
open MvPolynomial

theorem poly_ideal_eq_of_mvpoly_lem {k σ ι : Type} [Field k] (V : Polynomial (MvPolynomial σ k)) (den : MvPolynomial σ k)
    (num : ι → Polynomial (MvPolynomial σ k)) (l : ι) :
    mvpolyPolyMvpolyDef_118 V den num (X l) =
      mvpolyPolyMvpolyDef_6 V den (num l) * IsLocalization.Away.invSelf (Ideal.Quotient.mk (Ideal.span {V}) (Polynomial.C den)) := by
  simp [mvpolyPolyMvpolyDef_118]

theorem mvpoly_poly_exists_lem_140 {K ι : Type} [CommRing K] {d : ℕ} (w : ι → K) (t : Fin d → K) (x : K)
    (den : MvPolynomial (Fin d) ℤ) (num : ι → Polynomial (MvPolynomial (Fin d) ℤ))
    (hnum : ∀ l, aeval t den * w l = (num l).eval₂ (aeval t).toRingHom x)
    (k : Type) [Field k] (V : Polynomial (MvPolynomial (Fin d) k)) (F : MvPolynomial ι ℤ) :
    ∃ (e : ℕ) (G : Polynomial (MvPolynomial (Fin d) ℤ)),
      aeval t den ^ e * aeval w F = G.eval₂ (aeval t).toRingHom x ∧
      mvpolyPolyMvpolyDef_118 V (mvpolyPolyIdealDef_42 k den) (fun l => (num l).map (mvpolyPolyIdealDef_42 k)) (mvpolyPolyIdealDef_42 k F) *
          mvpolyPolyMvpolyDef_6 V (mvpolyPolyIdealDef_42 k den) (Polynomial.C (mvpolyPolyIdealDef_42 k den)) ^ e =
        mvpolyPolyMvpolyDef_6 V (mvpolyPolyIdealDef_42 k den) (G.map (mvpolyPolyIdealDef_42 k)) := by
  set L := mvpolyPolyMvpolyDef_6 V (mvpolyPolyIdealDef_42 k den)
  set polynomial_rings_iff_lem_218 := mvpolyPolyMvpolyDef_118 V (mvpolyPolyIdealDef_42 k den) (fun l => (num l).map (mvpolyPolyIdealDef_42 k))
  induction F using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, Polynomial.C (C a), ?_, ?_⟩
    · rw [Polynomial.eval₂_C]
      simp
    · simp [polynomial_rings_iff_lem_218, L]
  | add p q hp hq =>
    obtain ⟨e1, CoreArithmeticNs3954, h1, h_eq_hyp_8490⟩ := hp
    obtain ⟨e2, G2, h2, h2'⟩ := hq
    refine ⟨e1 + e2, Polynomial.C den ^ e2 * CoreArithmeticNs3954 + Polynomial.C den ^ e1 * G2, ?_, ?_⟩
    · simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C, map_add,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h1 h2 ⊢
      linear_combination (aeval t den) ^ e2 * h1 + (aeval t den) ^ e1 * h2
    · simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, map_add, map_mul,
        map_pow] at h_eq_hyp_8490 h2' ⊢
      linear_combination L (Polynomial.C (mvpolyPolyIdealDef_42 k den)) ^ e2 * h_eq_hyp_8490 + L (Polynomial.C (mvpolyPolyIdealDef_42 k den)) ^ e1 * h2'
  | mul_X p l hp =>
    obtain ⟨e, G, h, h'⟩ := hp
    refine ⟨e + 1, G * num l, ?_, ?_⟩
    · simp only [Polynomial.eval₂_mul, map_mul, aeval_X] at h ⊢
      linear_combination (aeval t den * w l) * h + G.eval₂ (aeval t).toRingHom x * hnum l
    · have hinv : L (Polynomial.C (mvpolyPolyIdealDef_42 k den)) *
          IsLocalization.Away.invSelf (Ideal.Quotient.mk (Ideal.span {V}) (Polynomial.C (mvpolyPolyIdealDef_42 k den))) = 1 :=
        IsLocalization.Away.mul_invSelf (S := MvpolyPolyIdealStruct96 V (mvpolyPolyIdealDef_42 k den))
          (Ideal.Quotient.mk (Ideal.span {V}) (Polynomial.C (mvpolyPolyIdealDef_42 k den)))
      simp only [Polynomial.map_mul, map_mul, MvPolynomial.map_X, polynomial_rings_iff_lem_218, poly_ideal_eq_of_mvpoly_lem] at h' ⊢
      linear_combination (L ((num l).map (mvpolyPolyIdealDef_42 k)) *
          IsLocalization.Away.invSelf (Ideal.Quotient.mk (Ideal.span {V}) (Polynomial.C (mvpolyPolyIdealDef_42 k den))) *
          L (Polynomial.C (mvpolyPolyIdealDef_42 k den))) * h' + L (G.map (mvpolyPolyIdealDef_42 k)) * L ((num l).map (mvpolyPolyIdealDef_42 k)) * hinv

theorem polynomial_rings_prop_of_mvpoly_poly_lem_718 {K ι : Type} [CommRing K] {d : ℕ} (w : ι → K) (ζ : K) (t : Fin d → K) (x : K)
    (den : MvPolynomial (Fin d) ℤ) (num : ι → Polynomial (MvPolynomial (Fin d) ℤ))
    (W : Polynomial (MvPolynomial (Option (Fin d)) ℤ)) (hW : IsMvpolyPolyPropPred206 ζ t x W)
    (hnum : ∀ l, aeval t den * w l = (num l).eval₂ (aeval t).toRingHom x)
    (k : Type) [Field k] (ω : k) (hω : IsMvpolyPolyEqZeroPred44 ζ ω) (F : MvPolynomial ι ℤ)
    (Q : Polynomial (MvPolynomial (Option (Fin d)) ℤ)) (h_eq_hyp_1298 : aeval w F = abelianHeightsDef_36 ζ t x Q) :
    mvpolyPolyMvpolyDef_118 (W.map (spec k ω)) (mvpolyPolyIdealDef_42 k den) (fun l => (num l).map (mvpolyPolyIdealDef_42 k)) (mvpolyPolyIdealDef_42 k F) =
      mvpolyPolyMvpolyDef_6 (W.map (spec k ω)) (mvpolyPolyIdealDef_42 k den) (Q.map (spec k ω)) := by
  obtain ⟨e, G, hK, hL⟩ := mvpoly_poly_exists_lem_140 w t x den num hnum k (W.map (spec k ω)) F
  set V := W.map (spec k ω) with hV
  set L := mvpolyPolyMvpolyDef_6 V (mvpolyPolyIdealDef_42 k den)
  set H : Polynomial (MvPolynomial (Option (Fin d)) ℤ) :=
    G.map (rename some).toRingHom - (Polynomial.C den ^ e).map (rename some).toRingHom * Q with h_step_hyp_47006
  have hcomp : (aeval (R := ℤ) fun o : Option (Fin d) => o.elim ζ t).toRingHom.comp (rename some).toRingHom =
      (aeval t).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun j => ?_) <;> simp
  have hH : abelianHeightsDef_36 ζ t x H = 0 := by
    simp only [abelianHeightsDef_36] at h_eq_hyp_1298
    simp only [abelianHeightsDef_36, h_step_hyp_47006, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_map, hcomp,
      Polynomial.eval₂_pow, Polynomial.eval₂_C, ← h_eq_hyp_1298]
    linear_combination -hK
  have val_fld_3716 : W ≠ 1 := by
    intro h
    have := hW.2.1
    rw [h, Polynomial.natDegree_one] at this
    exact lt_irrefl 0 this
  have IsPolyCoeffNatDegLePred6 := Polynomial.natDegree_modByMonic_lt H hW.1 val_fld_3716
  have log_height_le_lem_26 := Polynomial.modByMonic_add_div H W
  have hR : abelianHeightsDef_36 ζ t x (H %ₘ W) = 0 := by
    have e1 : abelianHeightsDef_36 ζ t x H = abelianHeightsDef_36 ζ t x (H %ₘ W) + abelianHeightsDef_36 ζ t x W * abelianHeightsDef_36 ζ t x (H /ₘ W) := by
      conv_lhs => rw [← log_height_le_lem_26]
      simp only [abelianHeightsDef_36, Polynomial.eval₂_add, Polynomial.eval₂_mul]
    rw [hH, hW.2.2.1, zero_mul, add_zero] at e1
    exact e1.symm
  have h_mem_hyp_4110 := hW.2.2.2 (H %ₘ W) IsPolyCoeffNatDegLePred6 hR k ω hω
  have h_step_hyp_53104 : L V = 0 := by
    change algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {V}) V) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self V), map_zero]
  have h_step_hyp_7586 : L (H.map (spec k ω)) = 0 := by
    rw [← log_height_le_lem_26, Polynomial.map_add, h_mem_hyp_4110, zero_add, Polynomial.map_mul, map_mul, ← hV, h_step_hyp_53104, zero_mul]
  have h_step_hyp_62474 : H.map (spec k ω) =
      G.map (mvpolyPolyIdealDef_42 k) - Polynomial.C (mvpolyPolyIdealDef_42 k den) ^ e * Q.map (spec k ω) := by
    rw [h_step_hyp_47006, Polynomial.map_sub, Polynomial.map_mul, polynomial_rings_eq_of_mvpoly_poly_lem_994, polynomial_rings_eq_of_mvpoly_poly_lem_994,
      Polynomial.map_pow, Polynomial.map_C]
  rw [h_step_hyp_62474, map_sub, map_mul, map_pow, sub_eq_zero] at h_step_hyp_7586
  rw [h_step_hyp_7586, mul_comm (L (Polynomial.C (mvpolyPolyIdealDef_42 k den)) ^ e)] at hL
  have hu : IsUnit (L (Polynomial.C (mvpolyPolyIdealDef_42 k den)) ^ e) :=
    (IsLocalization.Away.algebraMap_isUnit (S := MvpolyPolyIdealStruct96 V (mvpolyPolyIdealDef_42 k den))
      (Ideal.Quotient.mk (Ideal.span {V}) (Polynomial.C (mvpolyPolyIdealDef_42 k den)))).pow e
  exact hu.mul_left_inj.mp hL

end Arithmetic2.ArtinGaloisNs1256.PolynomialRingsNs1762
