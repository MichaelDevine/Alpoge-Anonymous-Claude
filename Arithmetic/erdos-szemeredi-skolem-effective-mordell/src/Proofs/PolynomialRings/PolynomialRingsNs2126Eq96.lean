module
public import Proofs.PolynomialRings.PolynomialRingsNs2126PolynomialRings1170

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408.PolynomialRingsNs2126
open MvPolynomial
open scoped NNReal

variable {Φ : Type} [Field Φ]

private theorem val_eq_lem_96 (w : Valuation Φ ℝ≥0) {x : Φ} (hx : w x ≤ 1) :
    polynomialRingsDef_1170 w x = IsLocalRing.residue w.valuationSubring ⟨x, (w.mem_valuationSubring_iff x).2 hx⟩ :=
  dif_pos hx

private theorem polynomial_rings_iff_lem_384 (w : Valuation Φ ℝ≥0) {x : Φ} (hx : w x ≤ 1) :
    polynomialRingsDef_1170 w x = 0 ↔ w x < 1 := by
  rw [val_eq_lem_96 w hx, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff,
    ← (Valuation.isEquiv_valuation_valuationSubring w).lt_one_iff_lt_one]

private theorem polynomial_rings_eq_zero_lem_162 (w : Valuation Φ ℝ≥0) : polynomialRingsDef_1170 w 0 = 0 :=
  (polynomial_rings_iff_lem_384 w (by simp)).2 (by simp)

private theorem polynomial_rings_le_lem_1108 (w : Valuation Φ ℝ≥0) : polynomialRingsDef_1170 w 1 = 1 := by
  rw [val_eq_lem_96 w (by simp)]
  exact map_one _

private theorem polynomial_rings_eq_lem_4900 (w : Valuation Φ ℝ≥0) {x y : Φ} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    polynomialRingsDef_1170 w (x + y) = polynomialRingsDef_1170 w x + polynomialRingsDef_1170 w y := by
  rw [val_eq_lem_96 w ((w.map_add x y).trans (max_le hx hy)), val_eq_lem_96 w hx, val_eq_lem_96 w hy,
    ← map_add (IsLocalRing.residue w.valuationSubring)]
  rfl

private theorem polynomial_rings_eq_lem_4084 (w : Valuation Φ ℝ≥0) {x y : Φ} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    polynomialRingsDef_1170 w (x * y) = polynomialRingsDef_1170 w x * polynomialRingsDef_1170 w y := by
  rw [val_eq_lem_96 w ((map_mul w x y).trans_le (mul_le_one' hx hy)), val_eq_lem_96 w hx, val_eq_lem_96 w hy,
    ← map_mul (IsLocalRing.residue w.valuationSubring)]
  rfl

private theorem polynomial_rings_eq_lem_1156 (w : Valuation Φ ℝ≥0) {x : Φ} (hx : w x ≤ 1) :
    polynomialRingsDef_1170 w (-x) = -polynomialRingsDef_1170 w x := by
  rw [val_eq_lem_96 w ((Valuation.map_neg w x).trans_le hx), val_eq_lem_96 w hx, ← map_neg (IsLocalRing.residue w.valuationSubring)]
  rfl

private def mvpolyPolyDef_2 {σ R S : Type} [CommSemiring R] [CommSemiring S] (f : R → S) (Q : MvPolynomial σ R) :
    MvPolynomial σ S :=
  ∑ d ∈ Q.support, monomial d (f (Q.coeff d))

private theorem coeff_eq_of_mvpoly_poly_lem {σ R S : Type} [CommSemiring R] [CommSemiring S] (f : R → S) (hf : f 0 = 0)
    (Q : MvPolynomial σ R) (d : σ →₀ ℕ) : (mvpolyPolyDef_2 f Q).coeff d = f (Q.coeff d) := by
  classical
  rw [mvpolyPolyDef_2, coeff_sum]
  simp only [coeff_monomial]
  first | rw [Finset.sum_ite_eq'] | rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, hf]

private theorem supp_coeff_mem_of_mvpoly_poly_lem_156 {σ R A : Type} [CommRing R] [CommRing A] [Algebra R A] (x : σ → A)
    (P : MvPolynomial σ R) {s : Finset (σ →₀ ℕ)} (hs : P.support ⊆ s) :
    aeval x P = ∑ d ∈ s, algebraMap R A (P.coeff d) * ∏ i ∈ d.support, x i ^ d i := by
  rw [aeval_def, eval₂_eq]
  refine Finset.sum_subset hs fun d _ hd => ?_
  rw [notMem_support_iff.1 hd, map_zero, zero_mul]

variable (E : Type) [Field E] [Algebra E Φ]

private theorem polynomial_rings_mem_lem_188 (w : Valuation Φ ℝ≥0) (c : E) :
    polynomialRingsDef_1170 w (algebraMap E Φ c) ∈ IsValAbsLePred2 w (Set.range (algebraMap E Φ)) := by
  by_cases h : w (algebraMap E Φ c) ≤ 1
  · exact Subfield.subset_closure ⟨algebraMap E Φ c, ⟨⟨c, rfl⟩, h⟩, rfl⟩
  · rw [polynomialRingsDef_1170, dif_neg h]
    exact zero_mem _

private def polynomialRingsDef_714 (w : Valuation Φ ℝ≥0) (c : E) : IsValAbsLePred2 w (Set.range (algebraMap E Φ)) :=
  ⟨polynomialRingsDef_1170 w (algebraMap E Φ c), polynomial_rings_mem_lem_188 E w c⟩

private theorem val_eq_zero_lem_6 (w : Valuation Φ ℝ≥0) : polynomialRingsDef_714 E w 0 = 0 :=
  Subtype.ext (show polynomialRingsDef_1170 w (algebraMap E Φ 0) = 0 by rw [map_zero, polynomial_rings_eq_zero_lem_162])

private def valDef_32 (w : Valuation Φ ℝ≥0) : Subfield (IsLocalRing.ResidueField w.valuationSubring) where
  carrier := {q | ∃ e : E, w (algebraMap E Φ e) ≤ 1 ∧ polynomialRingsDef_1170 w (algebraMap E Φ e) = q}
  mul_mem' := by
    rintro _ _ ⟨e, he, rfl⟩ ⟨f, hf, rfl⟩
    exact ⟨e * f, by rw [map_mul, map_mul]; exact mul_le_one' he hf, by rw [map_mul, polynomial_rings_eq_lem_4084 w he hf]⟩
  one_mem' := ⟨1, by simp, by rw [map_one, polynomial_rings_le_lem_1108]⟩
  add_mem' := by
    rintro _ _ ⟨e, he, rfl⟩ ⟨f, hf, rfl⟩
    exact ⟨e + f, by rw [map_add]; exact (w.map_add _ _).trans (max_le he hf),
      by rw [map_add, polynomial_rings_eq_lem_4900 w he hf]⟩
  zero_mem' := ⟨0, by simp, by rw [map_zero, polynomial_rings_eq_zero_lem_162]⟩
  neg_mem' := by
    rintro _ ⟨e, he, rfl⟩
    exact ⟨-e, by rw [map_neg, Valuation.map_neg]; exact he, by rw [map_neg, polynomial_rings_eq_lem_1156 w he]⟩
  inv_mem' := by
    rintro _ ⟨e, he, rfl⟩
    by_cases h0 : polynomialRingsDef_1170 w (algebraMap E Φ e) = 0
    · rw [h0, inv_zero]
      exact ⟨0, by simp, by rw [map_zero, polynomial_rings_eq_zero_lem_162]⟩
    have h1 : w (algebraMap E Φ e) = 1 :=
      le_antisymm he (not_lt.1 fun h => h0 ((polynomial_rings_iff_lem_384 w he).2 h))
    have coeff_ne_zero_of_val_lem : algebraMap E Φ e ≠ 0 := fun h => by simp [h] at h1
    have hi : w (algebraMap E Φ e⁻¹) = 1 := by rw [map_inv₀, map_inv₀, h1, inv_one]
    refine ⟨e⁻¹, hi.le, eq_inv_of_mul_eq_one_left ?_⟩
    rw [← polynomial_rings_eq_lem_4084 w hi.le he, map_inv₀, inv_mul_cancel₀ coeff_ne_zero_of_val_lem, polynomial_rings_le_lem_1108]

private theorem polynomial_rings_le_of_val_lem_4 (w : Valuation Φ ℝ≥0) {q : IsLocalRing.ResidueField w.valuationSubring}
    (hq : q ∈ IsValAbsLePred2 w (Set.range (algebraMap E Φ))) :
    ∃ e : E, w (algebraMap E Φ e) ≤ 1 ∧ polynomialRingsDef_1170 w (algebraMap E Φ e) = q := by
  refine (Subfield.closure_le.2 ?_ : IsValAbsLePred2 w (Set.range (algebraMap E Φ)) ≤ valDef_32 E w) hq
  rintro _ ⟨x, ⟨⟨e, rfl⟩, hx⟩, rfl⟩
  exact ⟨e, hx, rfl⟩

variable {E}

private theorem polynomial_rings_le_of_mvpoly_poly_lem_36 (w : Valuation Φ ℝ≥0) {g : ℕ} (t : Fin g → Φ) (ht : ∀ j, w (t j) ≤ 1)
    (P : MvPolynomial (Fin g) E) (hP : ∀ d, w (algebraMap E Φ (P.coeff d)) ≤ 1) :
    w (aeval t P) ≤ 1 ∧ polynomialRingsDef_1170 w (aeval t P) = aeval (polynomialRingsDef_1170 w ∘ t) (mvpolyPolyDef_2 (polynomialRingsDef_714 E w) P) := by
  have hm : ∀ x, w x ≤ 1 → x ∈ w.valuationSubring := fun x hx => (w.mem_valuationSubring_iff x).2 hx
  obtain ⟨y, h_step_hyp_12596⟩ : ∃ y : w.valuationSubring, y = ∑ d ∈ P.support,
      (⟨algebraMap E Φ (P.coeff d), hm _ (hP d)⟩ : w.valuationSubring) *
        ∏ i ∈ d.support, (⟨t i, hm _ (ht i)⟩ : w.valuationSubring) ^ d i := ⟨_, rfl⟩
  have hy : (y : Φ) = aeval t P := by
    rw [supp_coeff_mem_of_mvpoly_poly_lem_156 t P subset_rfl, h_step_hyp_12596]
    change w.valuationSubring.subtype _ = _
    simp only [map_sum, map_mul, map_prod, map_pow]
    rfl
  have hle : w (aeval t P) ≤ 1 := hy ▸ (w.mem_valuationSubring_iff _).1 y.2
  refine ⟨hle, ?_⟩
  calc polynomialRingsDef_1170 w (aeval t P) = IsLocalRing.residue w.valuationSubring y := by
        rw [val_eq_lem_96 w hle]
        exact congrArg _ (Subtype.ext hy.symm)
    _ = aeval (polynomialRingsDef_1170 w ∘ t) (mvpolyPolyDef_2 (polynomialRingsDef_714 E w) P) := by
        rw [supp_coeff_mem_of_mvpoly_poly_lem_156 _ _ (s := P.support) ?_, h_step_hyp_12596]
        · simp only [map_sum, map_mul, map_prod, map_pow]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [coeff_eq_of_mvpoly_poly_lem _ (val_eq_zero_lem_6 E w)]
          congr 1
          · change _ = polynomialRingsDef_1170 w (algebraMap E Φ (P.coeff d))
            rw [val_eq_lem_96 w (hP d)]
          · refine Finset.prod_congr rfl fun i _ => ?_
            rw [Function.comp_apply, val_eq_lem_96 w (ht i)]
        · intro d hd
          rw [mem_support_iff, coeff_eq_of_mvpoly_poly_lem _ (val_eq_zero_lem_6 E w)] at hd
          rw [mem_support_iff]
          intro h
          exact hd (by rw [h, val_eq_zero_lem_6])

private theorem polynomial_rings_prop_lem_1070 (w : Valuation Φ ℝ≥0) {g : ℕ} (t : Fin g → Φ) (ht : ∀ j, w (t j) ≤ 1)
    (hG : Dual.ArtinGaloisNs1820 (w.comap (algebraMap E Φ)) w t) :
    AlgebraicIndependent (IsValAbsLePred2 w (Set.range (algebraMap E Φ))) (polynomialRingsDef_1170 w ∘ t) := by
  rw [algebraicIndependent_iff]
  intro Q hQ
  by_contra coeff_ne_zero_of_val_lem
  have hex : ∀ q : IsValAbsLePred2 w (Set.range (algebraMap E Φ)),
      ∃ e : E, w (algebraMap E Φ e) ≤ 1 ∧ polynomialRingsDef_714 E w e = q ∧ (q = 0 → e = 0) := by
    intro q
    by_cases h : q = 0
    · exact ⟨0, by simp, by rw [h, val_eq_zero_lem_6], fun _ => rfl⟩
    · obtain ⟨e, he, hr⟩ := polynomial_rings_le_of_val_lem_4 E w q.2
      exact ⟨e, he, Subtype.ext hr, fun h' => absurd h' h⟩
  choose lift h_le_hyp_2820 h_step_hyp_33040 h_step_hyp_6554 using hex
  obtain ⟨P, h_step_hyp_50862⟩ : ∃ P, P = mvpolyPolyDef_2 lift Q := ⟨_, rfl⟩
  have hPc : ∀ d, P.coeff d = lift (Q.coeff d) := fun d => by
    rw [h_step_hyp_50862, coeff_eq_of_mvpoly_poly_lem lift (h_step_hyp_6554 0 rfl)]
  have hP : ∀ d, w (algebraMap E Φ (P.coeff d)) ≤ 1 := fun d => by rw [hPc]; exact h_le_hyp_2820 _
  obtain ⟨hle, hres⟩ := polynomial_rings_le_of_mvpoly_poly_lem_36 w t ht P hP
  have hQ' : mvpolyPolyDef_2 (polynomialRingsDef_714 E w) P = Q := by
    ext d
    rw [coeff_eq_of_mvpoly_poly_lem _ (val_eq_zero_lem_6 E w), hPc, h_step_hyp_33040]
  rw [hQ', hQ] at hres
  have hlt := (polynomial_rings_iff_lem_384 w hle).1 hres
  obtain ⟨d0, core_arithmetic_exists_lem_828⟩ := exists_coeff_ne_zero coeff_ne_zero_of_val_lem
  have hu : w (algebraMap E Φ (P.coeff d0)) = 1 := by
    refine le_antisymm (hP d0) (not_lt.1 fun h => core_arithmetic_exists_lem_828 ?_)
    rw [← h_step_hyp_33040 (Q.coeff d0), ← hPc d0]
    exact Subtype.ext ((polynomial_rings_iff_lem_384 w (hP d0)).2 h)
  have hmem : d0 ∈ P.support := by
    rw [mem_support_iff]
    intro h0
    rw [h0, map_zero, map_zero] at hu
    exact zero_ne_one hu
  rw [hG P] at hlt
  have h1 : (1 : ℝ≥0) ≤ P.support.sup fun d => (w.comap (algebraMap E Φ)) (P.coeff d) := by
    rw [← hu]
    exact Finset.le_sup (f := fun d => (w.comap (algebraMap E Φ)) (P.coeff d)) hmem
  exact lt_irrefl _ (h1.trans_lt hlt)

private theorem polynomial_rings_prop_lem_2016 (w : Valuation Φ ℝ≥0) {g : ℕ} (t : Fin g → Φ) (ht : ∀ j, w (t j) ≤ 1)
    (hI : AlgebraicIndependent (IsValAbsLePred2 w (Set.range (algebraMap E Φ))) (polynomialRingsDef_1170 w ∘ t)) :
    Dual.ArtinGaloisNs1820 (w.comap (algebraMap E Φ)) w t := by
  intro P
  rcases P.support.eq_empty_or_nonempty with he | coeff_ne_zero_of_val_lem
  · obtain rfl := support_eq_empty.1 he
    simp
  obtain ⟨d0, core_arithmetic_exists_lem_828, hmax⟩ :=
    Finset.exists_max_image P.support (fun d => w (algebraMap E Φ (P.coeff d))) coeff_ne_zero_of_val_lem
  have ha : P.coeff d0 ≠ 0 := mem_support_iff.1 core_arithmetic_exists_lem_828
  have hM : 0 < w (algebraMap E Φ (P.coeff d0)) := by
    rw [pos_iff_ne_zero, Valuation.ne_zero_iff]
    exact (map_ne_zero _).2 ha
  have hbound : ∀ d, w (algebraMap E Φ (P.coeff d)) ≤ w (algebraMap E Φ (P.coeff d0)) := by
    intro d
    by_cases hd : d ∈ P.support
    · exact hmax d hd
    · rw [notMem_support_iff.1 hd, map_zero, map_zero]
      exact zero_le
  have hsup : (P.support.sup fun d => (w.comap (algebraMap E Φ)) (P.coeff d)) =
      w (algebraMap E Φ (P.coeff d0)) :=
    le_antisymm (Finset.sup_le fun d _ => hbound d)
      (Finset.le_sup (f := fun d => (w.comap (algebraMap E Φ)) (P.coeff d)) core_arithmetic_exists_lem_828)
  rw [hsup]
  obtain ⟨P', h_step_hyp_4686⟩ : ∃ P', P' = C (P.coeff d0)⁻¹ * P := ⟨_, rfl⟩
  have hP' : ∀ d, w (algebraMap E Φ (P'.coeff d)) ≤ 1 := by
    intro d
    rw [h_step_hyp_4686, coeff_C_mul, map_mul, map_mul, map_inv₀, map_inv₀, inv_mul_le_iff₀ hM, mul_one]
    exact hbound d
  obtain ⟨hle, hres⟩ := polynomial_rings_le_of_mvpoly_poly_lem_36 w t ht P' hP'
  have h_step_hyp_11710 : mvpolyPolyDef_2 (polynomialRingsDef_714 E w) P' ≠ 0 := by
    intro h0
    have h1 := congrArg (fun p : MvPolynomial (Fin g) _ => p.coeff d0) h0
    rw [coeff_eq_of_mvpoly_poly_lem _ (val_eq_zero_lem_6 E w), h_step_hyp_4686, coeff_C_mul, inv_mul_cancel₀ ha, MvPolynomial.coeff_zero] at h1
    have h2 : polynomialRingsDef_1170 w (algebraMap E Φ 1) = 0 := congrArg Subtype.val h1
    rw [map_one, polynomial_rings_le_lem_1108] at h2
    exact one_ne_zero h2
  have zmodDef_48 : w (aeval t P') = 1 := by
    refine le_antisymm hle (not_lt.1 fun hlt => ?_)
    rw [(polynomial_rings_iff_lem_384 w hle).2 hlt] at hres
    exact h_step_hyp_11710 (algebraicIndependent_iff.1 hI _ hres.symm)
  rw [h_step_hyp_4686, map_mul, aeval_C, map_mul, map_inv₀, map_inv₀, inv_mul_eq_one₀ hM.ne'] at zmodDef_48
  exact zmodDef_48.symm

theorem polynomial_rings_eq_lem_5180 : PolynomialRingsStruct330 := by
  intro E Φ _ _ b w g t ht
  letI := b.toAlgebra
  exact ⟨polynomial_rings_prop_lem_1070 w t ht, polynomial_rings_prop_lem_2016 w t ht⟩

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408.PolynomialRingsNs2126
