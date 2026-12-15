module
public import Proofs.CoreArithmetic.CoreArithmeticNs2408ConvexMeasureNs1966
public import Proofs.PolynomialRings.DualTowerMvpolyPolyCoeff

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408.MatrixLinearNs726
open Dual IsLocalRing Polynomial ArtinGaloisUnitsNs
open scoped NNReal

abbrev ValStruct22 (s : ArtinGaloisDefsNs6) : Type := ResidueField s.v.valuationSubring

theorem polynomial_rings_eq_lem_3664 (s : ArtinGaloisDefsNs6) : IsAlgClosed (ValStruct22 s) := by
  refine IsAlgClosed.of_exists_root _ fun p hp hirr => ?_
  obtain ⟨P, hPp, hPdeg, h_step_hyp_1450⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.mem_lifts p).2 (Polynomial.map_surjective _ residue_surjective p)) hp
  have hinj : Function.Injective (algebraMap s.v.valuationSubring ArtinGaloisStruct462) := Subtype.val_injective
  have IsPolyCoeffNatDegLePred6 : (P.map (algebraMap s.v.valuationSubring ArtinGaloisStruct462)).degree ≠ 0 := by
    refine (Polynomial.natDegree_pos_iff_degree_pos.1 ?_).ne'
    rw [Polynomial.natDegree_map_eq_of_injective hinj, hPdeg]
    exact Irreducible.natDegree_pos hirr
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ IsPolyCoeffNatDegLePred6
  have hint : IsIntegral s.v.valuationSubring r := ⟨P, h_step_hyp_1450, by rw [← Polynomial.eval_map]; exact hr⟩
  obtain ⟨r', rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  refine ⟨residue _ r', ?_⟩
  have h0 : P.eval r' = 0 := by
    apply hinj
    rw [map_zero, ← Polynomial.eval₂_hom, ← Polynomial.eval_map]
    exact hr
  rw [← hPp, Polynomial.eval_map, Polynomial.eval₂_hom, h0, map_zero]

theorem separable_prop_of_deriv_coeff_lem {K Y : Type} [Field K] [Field Y] [Algebra K Y] (L : IntermediateField K Y)
    (p : Y[X]) (hp : ∀ i, p.coeff i ∈ L) {t : Y} (h0 : p.eval t = 0) (h1 : p.derivative.eval t ≠ 0) :
    IsSeparable L t := by
  obtain ⟨contDef_4, mvpoly_poly_coeff_eq_lem_106⟩ := (Polynomial.mem_lifts p).1
    ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap L Y) p).2 fun n => ⟨⟨p.coeff n, hp n⟩, rfl⟩)
  have h_ne_zero_hyp_1854 : contDef_4 ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at mvpoly_poly_coeff_eq_lem_106
    rw [← mvpoly_poly_coeff_eq_lem_106] at h1
    simp at h1
  have h_poly_hyp_84 : aeval t contDef_4 = 0 := by rw [aeval_def, ← eval_map, mvpoly_poly_coeff_eq_lem_106, h0]
  have hint : IsIntegral L t := (isAlgebraic_iff_isIntegral).1 ⟨contDef_4, h_ne_zero_hyp_1854, h_poly_hyp_84⟩
  obtain ⟨r, hr⟩ := minpoly.dvd L t h_poly_hyp_84
  have hm0 : ((minpoly L t).map (algebraMap L Y)).eval t = 0 := by
    rw [eval_map, ← aeval_def, minpoly.aeval]
  have hd : ((minpoly L t).map (algebraMap L Y)).derivative.eval t ≠ 0 := by
    intro h
    apply h1
    rw [← mvpoly_poly_coeff_eq_lem_106, hr, Polynomial.map_mul, Polynomial.derivative_mul, eval_add, eval_mul, eval_mul, h, hm0,
      zero_mul, zero_mul, add_zero]
  have coeff_ne_zero_of_val_lem : (minpoly L t).derivative ≠ 0 := by
    intro h
    apply hd
    rw [Polynomial.derivative_map, h, Polynomial.map_zero, eval_zero]
  exact (Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hint)).2 coeff_ne_zero_of_val_lem

section Valued
variable {X : Type} [Field X] [Algebra ArtinGaloisStruct462 X] (s : ArtinGaloisDefsNs6) (v : Valuation X ℝ≥0)
  (hc : ∀ c, v (algebraMap ArtinGaloisStruct462 X c) = s.v c) {g : ℕ}

abbrev IsMvpolyPolyValLePred : Algebra (ValStruct22 s) (ResidueField v.valuationSubring) :=
  (ResidueField.map (IsValLePred s v hc)).toAlgebra

theorem polynomial_rings_prop_of_mvpoly_poly_lem_744 (U : Fin g → X) (hU : ∀ i, v (U i) ≤ 1) (P : MvPolynomial (Fin g) s.v.valuationSubring)
    (h : v (MvPolynomial.aeval U (P.map s.v.valuationSubring.subtype)) ≤ 1) :
    letI := IsMvpolyPolyValLePred s v hc
    residue v.valuationSubring ⟨_, h⟩ = MvPolynomial.aeval (IsMvpolyPolyValLePred2 v U hU) (P.map (residue _)) := by
  letI := IsMvpolyPolyValLePred s v hc
  have he : (⟨_, h⟩ : v.valuationSubring) =
      MvPolynomial.eval₂ (IsValLePred s v hc) (fun i => (⟨U i, hU i⟩ : v.valuationSubring)) P :=
    Subtype.ext (mvpoly_poly_val_eq_lem_4 s v hc U hU P).symm
  rw [he, MvPolynomial.eval₂_comp_left, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
  congr 1

theorem mvpoly_poly_val_eq_lem_2 (U : Fin g → X) (hG : ArtinGaloisNs1820 s.v v U) (P : MvPolynomial (Fin g) s.v.valuationSubring)
    {d} (hd : s.v (P.coeff d : ArtinGaloisStruct462) = 1) : v (MvPolynomial.aeval U (P.map s.v.valuationSubring.subtype)) = 1 := by
  rw [hG]
  refine le_antisymm (Finset.sup_le fun d' _ => ?_) (Finset.le_sup_of_le (b := d) ?_ ?_)
  · rw [MvPolynomial.coeff_map]; exact (P.coeff d').2
  · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
    intro h0
    rw [show (P.coeff d : ArtinGaloisStruct462) = s.v.valuationSubring.subtype (P.coeff d) from rfl, h0, map_zero] at hd
    exact zero_ne_one hd
  · rw [MvPolynomial.coeff_map]; exact hd.ge

theorem mvpoly_poly_val_eq_lem_14 (U : Fin g → X) (hG : ArtinGaloisNs1820 s.v v U) (P : MvPolynomial (Fin g) ArtinGaloisStruct462)
    (h : v (MvPolynomial.aeval U P) ≤ 1) :
    ∃ P' : MvPolynomial (Fin g) s.v.valuationSubring, P = P'.map s.v.valuationSubring.subtype := by
  have hmem : P ∈ Set.range (MvPolynomial.map s.v.valuationSubring.subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro a ha
    obtain ⟨d, hd, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 ha
    refine ⟨⟨_, ?_⟩, rfl⟩
    rw [hG] at h
    exact (Finset.le_sup (f := fun d => s.v (P.coeff d)) hd).trans h
  obtain ⟨P', hP'⟩ := hmem
  exact ⟨P', hP'.symm⟩

theorem polynomial_rings_prop_lem_1712 (U : Fin g → X) (hU : ∀ i, v (U i) ≤ 1) (hG : ArtinGaloisNs1820 s.v v U) {y : X}
    (hy : y ∈ IntermediateField.adjoin ArtinGaloisStruct462 (Set.range U)) (hy1 : v y ≤ 1) :
    letI := IsMvpolyPolyValLePred s v hc
    residue v.valuationSubring ⟨y, hy1⟩ ∈
      IntermediateField.adjoin (ValStruct22 s) (Set.range (IsMvpolyPolyValLePred2 v U hU)) := by
  letI := IsMvpolyPolyValLePred s v hc
  set L := IntermediateField.adjoin (ValStruct22 s) (Set.range (IsMvpolyPolyValLePred2 v U hU))
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : ∀ (P : MvPolynomial (Fin g) s.v.valuationSubring) h,
      residue v.valuationSubring ⟨MvPolynomial.aeval U (P.map s.v.valuationSubring.subtype), h⟩ ∈ L := by
    intro P h
    rw [polynomial_rings_prop_of_mvpoly_poly_lem_744 s v hc U hU P h]
    refine IntermediateField.algebra_adjoin_le_adjoin _ _ ?_
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨_, rfl⟩
  obtain ⟨r, hr, t, ht, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hy
  rw [Algebra.adjoin_range_eq_range_aeval] at hr ht
  obtain ⟨P, rfl⟩ := hr
  obtain ⟨Q, rfl⟩ := ht
  by_cases hQ : Q = 0
  · have : (⟨_, hy1⟩ : v.valuationSubring) = 0 := Subtype.ext (by simp [hQ])
    rw [this, map_zero]
    exact zero_mem L
  obtain ⟨c, Q', hc0, h_step_hyp_2524, d, hd⟩ := PolynomialRingsTowerNs.mvpoly_poly_coeff_exists_lem_54 s.v Q hQ
  have h_step_hyp_9322 := mvpoly_poly_val_eq_lem_2 s v U hG Q' hd
  have h_eq_hyp_6320 : MvPolynomial.aeval U Q = algebraMap ArtinGaloisStruct462 X c * MvPolynomial.aeval U (Q'.map s.v.valuationSubring.subtype) := by
    rw [h_step_hyp_2524, map_mul, MvPolynomial.aeval_C]
  have hvc : 0 < s.v c := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hc0)
  have h_eq_hyp_7032 : v (MvPolynomial.aeval U Q) = s.v c := by rw [h_eq_hyp_6320, map_mul, h_step_hyp_9322, mul_one, hc]
  have h_step_hyp_48448 : MvPolynomial.aeval U Q ≠ 0 := by
    intro h0; rw [h0, map_zero] at h_eq_hyp_7032; exact hvc.ne' h_eq_hyp_7032.symm
  have hP1 : v (MvPolynomial.aeval U (MvPolynomial.C c⁻¹ * P)) ≤ 1 := by
    have hy' : v (MvPolynomial.aeval U P) ≤ s.v c := by
      have h2 : v (MvPolynomial.aeval U P / MvPolynomial.aeval U Q) ≤ 1 := hy1
      rw [map_div₀, h_eq_hyp_7032, div_le_one hvc] at h2
      exact h2
    rw [map_mul, MvPolynomial.aeval_C, map_mul, hc, map_inv₀]
    exact (inv_mul_le_one₀ hvc).2 hy'
  obtain ⟨P', h_eq_hyp_7050⟩ := mvpoly_poly_val_eq_lem_14 s v U hG _ hP1
  have h_step_hyp_54798 : MvPolynomial.aeval U P = algebraMap ArtinGaloisStruct462 X c * MvPolynomial.aeval U (P'.map s.v.valuationSubring.subtype) := by
    rw [← h_eq_hyp_7050, map_mul, MvPolynomial.aeval_C, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul]
  have h_ne_zero_hyp_144 : algebraMap ArtinGaloisStruct462 X c ≠ 0 := (_root_.map_ne_zero _).2 hc0
  have h_step_hyp_25710 : v (MvPolynomial.aeval U (P'.map s.v.valuationSubring.subtype)) ≤ 1 := by
    rw [← h_eq_hyp_7050]; exact hP1
  have h_step_hyp_37808 : v (MvPolynomial.aeval U (Q'.map s.v.valuationSubring.subtype)) ≤ 1 := h_step_hyp_9322.le
  have hmul : (⟨_, hy1⟩ : v.valuationSubring) * ⟨_, h_step_hyp_37808⟩ = ⟨_, h_step_hyp_25710⟩ := by
    apply Subtype.ext
    change MvPolynomial.aeval U P / MvPolynomial.aeval U Q * _ = _
    rw [h_step_hyp_54798, h_eq_hyp_6320, mul_div_mul_left _ _ h_ne_zero_hyp_144, div_mul_cancel₀]
    intro h0
    rw [h0, map_zero] at h_step_hyp_9322
    exact zero_ne_one h_step_hyp_9322
  have hres := congrArg (residue v.valuationSubring) hmul
  rw [map_mul] at hres
  have coeff_ne_zero_of_val_lem : residue v.valuationSubring ⟨_, h_step_hyp_37808⟩ ≠ 0 := by
    rw [Ne, ArtinGaloisUnitsNs.val_iff_lem_16]
    exact fun h => (lt_irrefl _ (h_step_hyp_9322 ▸ h))
  rw [← eq_div_iff coeff_ne_zero_of_val_lem] at hres
  rw [hres]
  exact div_mem (matrix_linear_eq_of_mvpoly_poly_lem_444 P' h_step_hyp_25710) (matrix_linear_eq_of_mvpoly_poly_lem_444 Q' h_step_hyp_37808)

theorem polynomial_rings_prop_of_deriv_coeff_lem (U : Fin g → X) (hU : ∀ i, v (U i) ≤ 1) (hG : ArtinGaloisNs1820 s.v v U) {x : X}
    (hx : v x ≤ 1) (q : X[X]) (hq : ∀ i, q.coeff i ∈ IntermediateField.adjoin ArtinGaloisStruct462 (Set.range U))
    (polynomial_rings_eq_lem_774 : ∀ i, v (q.coeff i) ≤ 1) (h0 : v (q.eval x) < 1) (h1 : v (q.derivative.eval x) = 1) :
    letI := IsMvpolyPolyValLePred s v hc
    IsSeparable (IntermediateField.adjoin (ValStruct22 s) (Set.range (IsMvpolyPolyValLePred2 v U hU)))
      (residue v.valuationSubring ⟨x, hx⟩) := by
  letI := IsMvpolyPolyValLePred s v hc
  obtain ⟨q', hq'⟩ := (Polynomial.mem_lifts q).1
    ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap v.valuationSubring X) q).2
      fun n => ⟨⟨q.coeff n, polynomial_rings_eq_lem_774 n⟩, rfl⟩)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ (p : v.valuationSubring[X]) (z : v.valuationSubring),
      ((p.eval z : v.valuationSubring) : X) = (p.map (algebraMap v.valuationSubring X)).eval (z : X) := by
    intro p z
    rw [Polynomial.eval_map]
    exact (Polynomial.eval₂_hom (algebraMap v.valuationSubring X) z).symm
  refine separable_prop_of_deriv_coeff_lem _ (q'.map (residue _)) (fun i => ?_) ?_ ?_
  · rw [Polynomial.coeff_map]
    have h_step_hyp_40776 : ((q'.coeff i : v.valuationSubring) : X) = q.coeff i := by
      rw [← hq', Polynomial.coeff_map]; rfl
    have : q'.coeff i = ⟨q.coeff i, polynomial_rings_eq_lem_774 i⟩ := Subtype.ext h_step_hyp_40776
    rw [this]
    exact polynomial_rings_prop_lem_1712 s v hc U hU hG (hq i) (polynomial_rings_eq_lem_774 i)
  · rw [Polynomial.eval_map, Polynomial.eval₂_hom, ArtinGaloisUnitsNs.val_iff_lem_16, matrix_linear_eq_of_mvpoly_poly_lem_12, hq']
    exact h0
  · rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_hom, Ne, ArtinGaloisUnitsNs.val_iff_lem_16, matrix_linear_eq_of_mvpoly_poly_lem_12,
      ← Polynomial.derivative_map, hq', h1]
    exact lt_irrefl _

end Valued

section Embedding
variable {E Ω : Type} [Field E] [Field Ω] (w : Valuation Ω ℝ≥0) (f : E →+* Ω) {g : ℕ}

def valDef_10 : (w.comap f).valuationSubring →+* w.valuationSubring :=
  (f.comp (w.comap f).valuationSubring.subtype).codRestrict w.valuationSubring fun a => a.2

theorem val_eq_lem_392 (a : (w.comap f).valuationSubring) : ((valDef_10 w f a : w.valuationSubring) : Ω) = f a := rfl

instance : IsLocalHom (valDef_10 w f) :=
  ⟨fun a ha => (ArtinGaloisUnitsNs.val_iff_lem_2 (w.comap f) a).2 ((ArtinGaloisUnitsNs.val_iff_lem_2 w _).1 ha)⟩

abbrev IsValLePred6 : Algebra (ResidueField (w.comap f).valuationSubring) (ResidueField w.valuationSubring) :=
  (ResidueField.map (valDef_10 w f)).toAlgebra

theorem polynomial_rings_prop_lem_1774 (t : Fin g → Ω) (ht : ∀ i, w (t i) ≤ 1)
    (h : letI := f.toAlgebra; ArtinGaloisNs1820 (w.comap f) w t) :
    letI := IsValLePred6 w f
    AlgebraicIndependent (ResidueField (w.comap f).valuationSubring) (IsMvpolyPolyValLePred2 w t ht) := by
  letI := IsValLePred6 w f
  rw [algebraicIndependent_iff]
  intro Q hQ
  obtain ⟨P, rfl⟩ := MvPolynomial.map_surjective _ residue_surjective Q
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 coeff_ne_zero_of_val_lem
  rw [MvPolynomial.coeff_map, Ne, ArtinGaloisUnitsNs.val_iff_lem_16, not_lt] at hd
  have hcoe : ((MvPolynomial.eval₂ (valDef_10 w f) (fun i => (⟨t i, ht i⟩ : w.valuationSubring)) P :
      w.valuationSubring) : Ω) =
        (letI := f.toAlgebra; MvPolynomial.aeval t (P.map (w.comap f).valuationSubring.subtype)) := by
    letI := f.toAlgebra
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    exact MvPolynomial.eval₂_comp_left w.valuationSubring.subtype (valDef_10 w f) _ P
  have hres : residue _ (MvPolynomial.eval₂ (valDef_10 w f) (fun i => (⟨t i, ht i⟩ : w.valuationSubring)) P) =
      MvPolynomial.aeval (IsMvpolyPolyValLePred2 w t ht) (P.map (residue _)) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.eval₂_comp_left]
    congr 1
  rw [← hres, ArtinGaloisUnitsNs.val_iff_lem_16, hcoe] at hQ
  letI := f.toAlgebra
  rw [h] at hQ
  refine absurd hQ (not_lt.2 (le_trans hd (Finset.le_sup_of_le (b := d) ?_ ?_)))
  · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
    intro h0
    rw [show ((P.coeff d : (w.comap f).valuationSubring) : E) =
      (w.comap f).valuationSubring.subtype (P.coeff d) from rfl, h0, map_zero] at hd
    exact absurd hd (by simp)
  · rw [MvPolynomial.coeff_map]
    rfl

end Embedding

section Free
variable {F E Ω : Type} [Field F] [Field E] [Field Ω] [Algebra ArtinGaloisStruct462 F] [Algebra ArtinGaloisStruct462 E] [Algebra ArtinGaloisStruct462 Ω]
  (s : ArtinGaloisDefsNs6) (w : Valuation Ω ℝ≥0) (a : F →ₐ[ArtinGaloisStruct462] Ω) (b : E →ₐ[ArtinGaloisStruct462] Ω)

theorem sum_le_lem_1106 (hW : IsArtinGaloisExistsPred20 s w) (c : ArtinGaloisStruct462) : mvpolyPolyDerivDef_50 w a (algebraMap ArtinGaloisStruct462 F c) = s.v c := by
  show w (a (algebraMap ArtinGaloisStruct462 F c)) = _
  rw [a.commutes, hW.1]

theorem polynomial_rings_le_of_sum_lem {n : ℕ} (x : Fin n → F)
    (hx : ∀ c : Fin n → ArtinGaloisStruct462, w (a (∑ i, c i • x i)) = Finset.univ.sup fun i => s.v (c i)) (i : Fin n) :
    mvpolyPolyDerivDef_50 w a (x i) ≤ 1 := by
  have h := hx (Pi.single i 1)
  have hs : ∑ j, (Pi.single i (1 : ArtinGaloisStruct462) : Fin n → ArtinGaloisStruct462) j • x j = x i := by simp [Pi.single_apply]
  rw [hs] at h
  show w (a (x i)) ≤ 1
  rw [h]
  exact Finset.sup_le fun j _ => by by_cases hj : j = i <;> simp [hj]

theorem polynomial_rings_prop_of_sum_lem_26 (hW : IsArtinGaloisExistsPred20 s w) {n : ℕ} (x : Fin n → F)
    (hx : ∀ c : Fin n → ArtinGaloisStruct462, w (a (∑ i, c i • x i)) = Finset.univ.sup fun i => s.v (c i))
    (h1 : ∀ i, mvpolyPolyDerivDef_50 w a (x i) ≤ 1) :
    letI := IsMvpolyPolyValLePred s (mvpolyPolyDerivDef_50 w a) (sum_le_lem_1106 s w a hW)
    LinearIndependent (ValStruct22 s) (IsMvpolyPolyValLePred2 (mvpolyPolyDerivDef_50 w a) x h1) := by
  letI := IsMvpolyPolyValLePred s (mvpolyPolyDerivDef_50 w a) (sum_le_lem_1106 s w a hW)
  rw [Fintype.linearIndependent_iff]
  intro γ hγ i
  choose c hc using fun j => residue_surjective (γ j)
  have hsum : residue (mvpolyPolyDerivDef_50 w a).valuationSubring
      (∑ j, IsValLePred s (mvpolyPolyDerivDef_50 w a) (sum_le_lem_1106 s w a hW) (c j) * ⟨x j, h1 j⟩) = 0 := by
    rw [map_sum, ← hγ]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, Algebra.smul_def, ← hc j, RingHom.algebraMap_toAlgebra, ResidueField.map_residue]
  rw [ArtinGaloisUnitsNs.val_iff_lem_16] at hsum
  have hcoe : ((∑ j, IsValLePred s (mvpolyPolyDerivDef_50 w a) (sum_le_lem_1106 s w a hW) (c j) * ⟨x j, h1 j⟩ :
      (mvpolyPolyDerivDef_50 w a).valuationSubring) : F) = ∑ j, (c j : ArtinGaloisStruct462) • x j := by
    rw [AddSubmonoidClass.coe_finset_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Algebra.smul_def]; rfl
  rw [hcoe] at hsum
  have hlt : Finset.univ.sup (fun j => s.v (c j : ArtinGaloisStruct462)) < 1 := (hx fun j => (c j : ArtinGaloisStruct462)) ▸ hsum
  rw [← hc i]
  exact (ArtinGaloisUnitsNs.val_iff_lem_16 s.v (c i)).2
    (lt_of_le_of_lt (Finset.le_sup (f := fun j => s.v (c j : ArtinGaloisStruct462)) (Finset.mem_univ i)) hlt)

theorem polynomial_rings_prop_lem_184 (hW : IsArtinGaloisExistsPred20 s w) {n : ℕ} (x : Fin n → F) (h1 : ∀ i, w (a (x i)) ≤ 1)
    (H : letI := IsValLePred6 w (b : E →+* Ω)
      LinearIndependent (ResidueField (w.comap (b : E →+* Ω)).valuationSubring)
        (IsMvpolyPolyValLePred2 w (fun i => a (x i)) h1))
    (e : Fin n → E) : w (∑ i, a (x i) * b (e i)) = Finset.univ.sup fun i => w (b (e i)) := by
  letI := IsValLePred6 w (b : E →+* Ω)
  set M := Finset.univ.sup fun i => w (b (e i)) with hM
  by_cases prop_fld_1538 : M = 0
  · have he : ∀ i, b (e i) = 0 := fun i => by
      have h := Finset.le_sup (f := fun i => w (b (e i))) (Finset.mem_univ i)
      simp only [← hM, prop_fld_1538, nonpos_iff_eq_zero, Valuation.zero_iff] at h
      exact h
    simp [he, prop_fld_1538]
  have coeff_ne_zero_of_val_lem : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    exact prop_fld_1538 (by simp [hM, h])
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup _ coeff_ne_zero_of_val_lem fun i => w (b (e i))
  obtain ⟨c, hc⟩ := hW.2 (b (e j))
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, ← hj] at hc
    exact prop_fld_1538 hc
  have hvc : 0 < s.v c := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hc0)
  have h_ne_zero_hyp_806 : M = s.v c := hj.trans hc
  set e' : Fin n → E := fun i => algebraMap ArtinGaloisStruct462 E c⁻¹ * e i with matrix_linear_eq_zero_lem_1192
  have h_step_hyp_46502 : ∀ i, b (e' i) = algebraMap ArtinGaloisStruct462 Ω c⁻¹ * b (e i) := fun i => by rw [matrix_linear_eq_zero_lem_1192, map_mul, b.commutes]
  have h_eq_hyp_8490 : ∀ i, w.comap (b : E →+* Ω) (e' i) ≤ 1 := fun i => by
    show w (b (e' i)) ≤ 1
    rw [h_step_hyp_46502, map_mul, hW.1, map_inv₀]
    exact (inv_mul_le_one₀ hvc).2 (h_ne_zero_hyp_806 ▸ Finset.le_sup (f := fun i => w (b (e i))) (Finset.mem_univ i))
  have hj1 : w (b (e' j)) = 1 := by rw [h_step_hyp_46502, map_mul, hW.1, map_inv₀, hc, inv_mul_cancel₀ hvc.ne']
  have hle : w (∑ i, a (x i) * b (e' i)) ≤ 1 :=
    w.map_sum_le fun i _ => by rw [map_mul]; exact mul_le_one' (h1 i) (h_eq_hyp_8490 i)
  have IsSumExistsPred28 : ¬ w (∑ i, a (x i) * b (e' i)) < 1 := by
    intro hlt
    have h0 : residue w.valuationSubring ⟨_, hle⟩ = 0 := (ArtinGaloisUnitsNs.val_iff_lem_16 w _).2 hlt
    have hsum : (⟨_, hle⟩ : w.valuationSubring) =
        ∑ i, valDef_10 w (b : E →+* Ω) ⟨e' i, h_eq_hyp_8490 i⟩ * ⟨a (x i), h1 i⟩ := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finset_sum]
      show (∑ i, a (x i) * b (e' i)) = _
      exact Finset.sum_congr rfl fun i _ => mul_comm (a (x i)) (b (e' i))
    rw [hsum, map_sum] at h0
    have h2 := Fintype.linearIndependent_iff.1 H (fun i => residue _ ⟨e' i, h_eq_hyp_8490 i⟩)
      (Eq.trans (Finset.sum_congr rfl fun i _ => by
        rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, ResidueField.map_residue, map_mul]) h0) j
    rw [ArtinGaloisUnitsNs.val_iff_lem_16] at h2
    exact lt_irrefl _ (hj1 ▸ h2)
  have hcc : algebraMap ArtinGaloisStruct462 Ω c * algebraMap ArtinGaloisStruct462 Ω c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc0, map_one]
  have hsum : ∑ i, a (x i) * b (e i) = algebraMap ArtinGaloisStruct462 Ω c * ∑ i, a (x i) * b (e' i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h_step_hyp_46502]
    linear_combination -(a (x i) * b (e i)) * hcc
  rw [hsum, map_mul, hW.1, le_antisymm hle (not_lt.1 IsSumExistsPred28), mul_one, h_ne_zero_hyp_806]

theorem polynomial_rings_prop_lem_1178 (hW : IsArtinGaloisExistsPred20 s w)
    (H : ∀ (n : ℕ) (x : Fin n → F) (h1 : ∀ i, mvpolyPolyDerivDef_50 w a (x i) ≤ 1),
      (letI := IsMvpolyPolyValLePred s (mvpolyPolyDerivDef_50 w a) (sum_le_lem_1106 s w a hW);
        LinearIndependent (ValStruct22 s) (IsMvpolyPolyValLePred2 (mvpolyPolyDerivDef_50 w a) x h1)) →
      letI := IsValLePred6 w (b : E →+* Ω);
      LinearIndependent (ResidueField (w.comap (b : E →+* Ω)).valuationSubring)
        (IsMvpolyPolyValLePred2 w (fun i => a (x i)) h1)) :
    WittSubspaceNs64 s w a b := by
  intro n x hx e
  have h1 := polynomial_rings_le_of_sum_lem s w a x hx
  exact polynomial_rings_prop_lem_184 s w a b hW x h1
    (H n x h1 (polynomial_rings_prop_of_sum_lem_26 s w a hW x hx h1)) e

end Free

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408.MatrixLinearNs726
