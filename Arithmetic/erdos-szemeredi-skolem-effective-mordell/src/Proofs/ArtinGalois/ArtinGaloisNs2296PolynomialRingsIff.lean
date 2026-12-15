module
public import Proofs.ArtinGalois.ArtinGaloisNs2296CoreArithmeticNs2216

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual.ArtinGaloisNs2296
open Polynomial
open scoped NNReal

namespace ArtinGaloisNs1222

variable {F : Type} [Field F] {v : Valuation F ℝ≥0}

private lemma polynomial_rings_iff_lem_384 {x : F} (hx : v x ≤ 1) : polynomialRingsDef_1170 v x hx = 0 ↔ v x < 1 := by
  unfold polynomialRingsDef_1170
  rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]

private lemma polynomial_rings_eq_lem_4084 {x y : F} (hx : v x ≤ 1) (hy : v y ≤ 1) (hxy : v (x * y) ≤ 1) :
    polynomialRingsDef_1170 v (x * y) hxy = polynomialRingsDef_1170 v x hx * polynomialRingsDef_1170 v y hy :=
  map_mul (IsLocalRing.residue v.valuationSubring) ⟨x, hx⟩ ⟨y, hy⟩

private lemma artin_galois_eq_lem_4016 {x y : F} (e : x = y) (hx : v x ≤ 1) (hy : v y ≤ 1) :
    polynomialRingsDef_1170 v x hx = polynomialRingsDef_1170 v y hy := by
  subst e; rfl

private def IsMatrixLinearPropPred (v : Valuation F ℝ≥0) (K : Subfield (CoreArithmeticNs2216 v)) : Subring F :=
  (K.toSubring.comap (IsLocalRing.residue v.valuationSubring)).map v.valuationSubring.subtype

private lemma artin_galois_iff_lem_530 {K : Subfield (CoreArithmeticNs2216 v)} {x : F} (hx : v x ≤ 1) :
    x ∈ IsMatrixLinearPropPred v K ↔ polynomialRingsDef_1170 v x hx ∈ K := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact hw
  · intro h
    exact ⟨⟨x, hx⟩, h, rfl⟩

variable [Algebra ArtinGaloisStruct462 F]

private lemma artin_galois_mem_lem_718 (h_le_hyp_1434 : ArtinGaloisNs320) {s : ArtinGaloisDefsNs6} (matrix_linear_eq_lem_8968 : CoreArithmeticNs1794 s v) (K : Subfield (CoreArithmeticNs2216 v))
    (hK : ∀ y : CoreArithmeticNs2216 v, y ^ s.p ∈ K) (c : ArtinGaloisStruct462) (hc : s.v c ≤ 1) : algebraMap ArtinGaloisStruct462 F c ∈ IsMatrixLinearPropPred v K := by
  have hc' : v (algebraMap ArtinGaloisStruct462 F c) ≤ 1 := by rw [matrix_linear_eq_lem_8968.const]; exact hc
  rw [artin_galois_iff_lem_530 hc']
  obtain ⟨n, hn, hlt⟩ := (h_le_hyp_1434 s).2.1 c hc
  have h0 : IsLocalRing.residue v.valuationSubring
      ((⟨algebraMap ArtinGaloisStruct462 F c, hc'⟩ : v.valuationSubring) ^ s.p ^ n - ⟨algebraMap ArtinGaloisStruct462 F c, hc'⟩) = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
    have e1 : (((⟨algebraMap ArtinGaloisStruct462 F c, hc'⟩ : v.valuationSubring) ^ s.p ^ n - ⟨algebraMap ArtinGaloisStruct462 F c, hc'⟩ :
        v.valuationSubring) : F) = algebraMap ArtinGaloisStruct462 F (c ^ s.p ^ n - c) := by
      rw [map_sub, map_pow]; rfl
    rw [e1, matrix_linear_eq_lem_8968.const]
    exact hlt
  rw [map_sub, map_pow, sub_eq_zero] at h0
  have e : polynomialRingsDef_1170 v (algebraMap ArtinGaloisStruct462 F c) hc' = polynomialRingsDef_1170 v (algebraMap ArtinGaloisStruct462 F c) hc' ^ s.p ^ n := h0.symm
  rw [e]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ, pow_mul]
  exact hK _

private lemma artin_galois_mem_of_mvpoly_poly_lem_90 (h_le_hyp_1434 : ArtinGaloisNs320) {s : ArtinGaloisDefsNs6} (matrix_linear_eq_lem_8968 : CoreArithmeticNs1794 s v) {K : Subfield (CoreArithmeticNs2216 v)}
    (hK : ∀ y : CoreArithmeticNs2216 v, y ^ s.p ∈ K) {g : ℕ} (T : Fin g → F) (hT : ∀ i, T i ∈ IsMatrixLinearPropPred v K)
    (P : MvPolynomial (Fin g) ArtinGaloisStruct462) (hP : ∀ d, s.v (P.coeff d) ≤ 1) : MvPolynomial.aeval T P ∈ IsMatrixLinearPropPred v K := by
  rw [P.as_sum, map_sum]
  refine Subring.sum_mem _ fun d _ => ?_
  rw [MvPolynomial.aeval_monomial]
  exact mul_mem (artin_galois_mem_lem_718 h_le_hyp_1434 matrix_linear_eq_lem_8968 K hK _ (hP d)) (Subring.prod_mem _ fun i _ => pow_mem (hT i) _)

private lemma witt_poly_coeff_eq_lem_2 (s : ArtinGaloisDefsNs6) {g : ℕ} {T : Fin g → F} {y : F} (hy : y ∈ Subring.closure (Set.range T)) :
    ∃ P : MvPolynomial (Fin g) ArtinGaloisStruct462, (∀ d, s.v (P.coeff d) ≤ 1) ∧ MvPolynomial.aeval T P = y := by
  induction hy using Subring.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine ⟨MvPolynomial.X i, fun d => ?_, MvPolynomial.aeval_X _ _⟩
    rw [MvPolynomial.coeff_X']
    split_ifs <;> simp
  | zero => exact ⟨0, fun d => by simp, map_zero _⟩
  | one => exact ⟨1, fun d => by rw [MvPolynomial.coeff_one]; split_ifs <;> simp, map_one _⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    exact ⟨P + Q, fun d => by rw [MvPolynomial.coeff_add]; exact s.v.map_add_le (hP d) (hQ d), map_add _ _ _⟩
  | neg x _ hx =>
    obtain ⟨P, hP, rfl⟩ := hx
    exact ⟨-P, fun d => by rw [MvPolynomial.coeff_neg, Valuation.map_neg]; exact hP d, map_neg _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    refine ⟨P * Q, fun d => ?_, map_mul _ _ _⟩
    rw [MvPolynomial.coeff_mul]
    exact s.v.map_sum_le fun p _ => by rw [map_mul]; exact mul_le_one' (hP _) (hQ _)

private lemma artin_galois_mem_lem_1174 (h_le_hyp_1434 : ArtinGaloisNs320) {s : ArtinGaloisDefsNs6} (matrix_linear_eq_lem_8968 : CoreArithmeticNs1794 s v) {K : Subfield (CoreArithmeticNs2216 v)}
    (hK : ∀ y : CoreArithmeticNs2216 v, y ^ s.p ∈ K) {g : ℕ} {T : Fin g → F} (hT : ∀ i, T i ∈ IsMatrixLinearPropPred v K)
    (hG : ArtinGaloisNs1820 s.v v T) {y : F} (hy : y ∈ Subfield.closure (Set.range T)) (core_arithmetic_eq_lem_15176 : v y ≤ 1) :
    y ∈ IsMatrixLinearPropPred v K := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Subfield.mem_closure_iff.1 hy
  obtain ⟨P, -, rfl⟩ := witt_poly_coeff_eq_lem_2 s ha
  obtain ⟨Q, -, rfl⟩ := witt_poly_coeff_eq_lem_2 s hb
  by_cases h0 : MvPolynomial.aeval T Q = 0
  · rw [h0, div_zero]
    exact zero_mem _
  have h_ne_zero_hyp_604 : Q ≠ 0 := fun h => h0 (by rw [h, map_zero])
  obtain ⟨d₀, hd₀, hmax⟩ := Q.support.exists_max_image (fun d => s.v (Q.coeff d))
    (Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 h_ne_zero_hyp_604))
  have hc : Q.coeff d₀ ≠ 0 := MvPolynomial.mem_support_iff.1 hd₀
  have hle : ∀ d, s.v (Q.coeff d) ≤ s.v (Q.coeff d₀) := fun d => by
    by_cases hd : d ∈ Q.support
    · exact hmax d hd
    · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero]
      exact zero_le
  have zmodDef_48 : ∀ R : MvPolynomial (Fin g) ArtinGaloisStruct462, MvPolynomial.aeval T (MvPolynomial.C (Q.coeff d₀)⁻¹ * R) =
      algebraMap ArtinGaloisStruct462 F (Q.coeff d₀)⁻¹ * MvPolynomial.aeval T R := fun R => by
    rw [map_mul, MvPolynomial.aeval_C]
  have hQ' : ∀ d, s.v ((MvPolynomial.C (Q.coeff d₀)⁻¹ * Q).coeff d) ≤ 1 := fun d => by
    rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀, inv_mul_eq_div]
    exact div_le_one_of_le₀ (hle d) (zero_le)
  have h_eq_hyp_7032 : v (MvPolynomial.aeval T (MvPolynomial.C (Q.coeff d₀)⁻¹ * Q)) = 1 := by
    rw [hG]
    apply le_antisymm (Finset.sup_le fun d _ => hQ' d)
    have h_le_hyp_15118 : d₀ ∈ (MvPolynomial.C (Q.coeff d₀)⁻¹ * Q).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul]
      exact mul_ne_zero (inv_ne_zero hc) hc
    refine le_trans (le_of_eq ?_)
      (Finset.le_sup (f := fun d => s.v ((MvPolynomial.C (Q.coeff d₀)⁻¹ * Q).coeff d)) h_le_hyp_15118)
    rw [MvPolynomial.coeff_C_mul, inv_mul_cancel₀ hc, map_one]
  have hy' : MvPolynomial.aeval T P / MvPolynomial.aeval T Q =
      MvPolynomial.aeval T (MvPolynomial.C (Q.coeff d₀)⁻¹ * P) /
        MvPolynomial.aeval T (MvPolynomial.C (Q.coeff d₀)⁻¹ * Q) := by
    rw [zmodDef_48, zmodDef_48, mul_div_mul_left _ _ ((_root_.map_ne_zero _).2 (inv_ne_zero hc))]
  rw [hy'] at core_arithmetic_eq_lem_15176 ⊢
  set P' := MvPolynomial.C (Q.coeff d₀)⁻¹ * P
  set Q' := MvPolynomial.C (Q.coeff d₀)⁻¹ * Q
  have h_mvpoly_poly_ne_zero_hyp_24 : MvPolynomial.aeval T Q' ≠ 0 := fun h => by
    rw [h, map_zero] at h_eq_hyp_7032
    exact zero_ne_one h_eq_hyp_7032
  have h_step_hyp_25710 : v (MvPolynomial.aeval T P') ≤ 1 := by
    rw [← div_mul_cancel₀ (MvPolynomial.aeval T P') h_mvpoly_poly_ne_zero_hyp_24, map_mul, h_eq_hyp_7032, mul_one]
    exact core_arithmetic_eq_lem_15176
  have hP' : ∀ d, s.v (P'.coeff d) ≤ 1 := fun d => by
    by_cases hd : d ∈ P'.support
    · rw [hG] at h_step_hyp_25710
      exact le_trans (Finset.le_sup (f := fun d => s.v (P'.coeff d)) hd) h_step_hyp_25710
    · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero]
      exact zero_le
  have IsAbelianHeightsLePred110 := artin_galois_mem_of_mvpoly_poly_lem_90 h_le_hyp_1434 matrix_linear_eq_lem_8968 hK T hT P' hP'
  have matrixDetDef_12 := artin_galois_mem_of_mvpoly_poly_lem_90 h_le_hyp_1434 matrix_linear_eq_lem_8968 hK T hT Q' hQ'
  have h_step_hyp_9322 : v (MvPolynomial.aeval T Q') ≤ 1 := h_eq_hyp_7032.le
  rw [artin_galois_iff_lem_530 h_step_hyp_25710] at IsAbelianHeightsLePred110
  rw [artin_galois_iff_lem_530 h_step_hyp_9322] at matrixDetDef_12
  rw [artin_galois_iff_lem_530 core_arithmetic_eq_lem_15176]
  have hr : polynomialRingsDef_1170 v (MvPolynomial.aeval T Q') h_step_hyp_9322 ≠ 0 := by
    rw [Ne, polynomial_rings_iff_lem_384, h_eq_hyp_7032]
    exact lt_irrefl 1
  have hm := polynomial_rings_eq_lem_4084 core_arithmetic_eq_lem_15176 h_step_hyp_9322 (by rw [div_mul_cancel₀ _ h_mvpoly_poly_ne_zero_hyp_24]; exact h_step_hyp_25710)
  rw [artin_galois_eq_lem_4016 (div_mul_cancel₀ _ h_mvpoly_poly_ne_zero_hyp_24) _ h_step_hyp_25710] at hm
  rw [eq_div_of_mul_eq hr hm.symm]
  exact div_mem IsAbelianHeightsLePred110 matrixDetDef_12

end ArtinGaloisNs1222

open ArtinGaloisNs1222 in
public theorem artin_galois_eq_lem_570 : ArtinGaloisNs1222 := by
  intro h_le_hyp_1434 F _ _ s v g T h
  classical
  set K := Subfield.closure (Set.range (fun y : CoreArithmeticNs2216 v => y ^ s.p) ∪
    Set.range fun i => polynomialRingsDef_1170 v (T i) (h.frame.mem i)) with h_step_hyp_26958
  have hK : ∀ y : CoreArithmeticNs2216 v, y ^ s.p ∈ K := fun y => Subfield.subset_closure (Or.inl ⟨y, rfl⟩)
  have hT : ∀ i, T i ∈ IsMatrixLinearPropPred v K := fun i =>
    (artin_galois_iff_lem_530 (h.frame.mem i)).2 (Subfield.subset_closure (Or.inr ⟨i, rfl⟩))
  haveI : Fact s.p.Prime := ⟨s.prime⟩
  haveI : CharP (CoreArithmeticNs2216 v) s.p := by
    refine (CharP.charP_iff_prime_eq_zero s.prime).2 ?_
    have h1 : v ((s.p : ℕ) : F) < 1 := by
      rw [← map_natCast (algebraMap ArtinGaloisStruct462 F), h.place.const]
      exact s.lt
    have h2 : ((s.p : ℕ) : CoreArithmeticNs2216 v) = polynomialRingsDef_1170 v ((s.p : ℕ) : F) h1.le := by
      rw [← map_natCast (IsLocalRing.residue v.valuationSubring)]
      rfl
    rw [h2, polynomial_rings_iff_lem_384]
    exact h1
  rw [eq_top_iff]
  rintro z -
  obtain ⟨⟨x, hx⟩, rfl⟩ := IsLocalRing.residue_surjective z
  have hx' : v x ≤ 1 := hx
  change polynomialRingsDef_1170 v x hx' ∈ K
  obtain ⟨q, hq, h_ideal_hyp_46, h_step_hyp_21960⟩ := h.IsMvpolyPolyExistsPred114 x hx'
  obtain ⟨val_exists_lem_44, h_poly_hyp_98⟩ := (Polynomial.mem_lifts q).1
    ((Polynomial.lifts_iff_coeff_lifts q).2 fun n => ⟨⟨q.coeff n, (hq n).2⟩, rfl⟩ :
      q ∈ Polynomial.lifts v.valuationSubring.subtype)
  have h_step_hyp_40776 : ∀ n, IsLocalRing.residue v.valuationSubring (val_exists_lem_44.coeff n) ∈ K := fun n => by
    have e0 := congrArg (fun p => Polynomial.coeff p n) h_poly_hyp_98
    simp only [Polynomial.coeff_map] at e0
    have e : val_exists_lem_44.coeff n = ⟨q.coeff n, (hq n).2⟩ := Subtype.ext e0
    have mvpolyPolySuppDef_90 := artin_galois_mem_lem_1174 h_le_hyp_1434 h.place hK hT h.matrix_linear_dvd_of_ideal_prime_lem (hq n).1 (hq n).2
    rw [artin_galois_iff_lem_530 (hq n).2] at mvpolyPolySuppDef_90
    rw [e]
    exact mvpolyPolySuppDef_90
  obtain ⟨h_step_hyp_31210, h_step_hyp_29984⟩ := (Polynomial.mem_lifts _).1
    ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, h_step_hyp_40776 n⟩, by rw [Polynomial.coeff_map]; rfl⟩ :
      val_exists_lem_44.map (IsLocalRing.residue v.valuationSubring) ∈ Polynomial.lifts (algebraMap K (CoreArithmeticNs2216 v)))
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ r : (v.valuationSubring)[X],
      ((r.eval (⟨x, hx'⟩ : v.valuationSubring) : v.valuationSubring) : F) =
        (r.map v.valuationSubring.subtype).eval x := fun r => by
    rw [Polynomial.eval_map]
    exact (Polynomial.eval₂_hom v.valuationSubring.subtype (⟨x, hx'⟩ : v.valuationSubring)).symm
  set coreArithmeticDef_2134 := polynomialRingsDef_1170 v x hx' with hxb
  have h_poly_hyp_22 : Polynomial.aeval coreArithmeticDef_2134 h_step_hyp_31210 = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, h_step_hyp_29984, Polynomial.eval_map]
    change Polynomial.eval₂ (IsLocalRing.residue v.valuationSubring)
      (IsLocalRing.residue v.valuationSubring ⟨x, hx'⟩) val_exists_lem_44 = 0
    rw [Polynomial.eval₂_hom, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff, matrix_linear_eq_of_mvpoly_poly_lem_12, h_poly_hyp_98]
    exact h_ideal_hyp_46
  have diff_deriv_eq_lem_12 : Polynomial.aeval coreArithmeticDef_2134 (Polynomial.derivative h_step_hyp_31210) ≠ 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← Polynomial.derivative_map, h_step_hyp_29984,
      Polynomial.derivative_map, Polynomial.eval_map]
    change Polynomial.eval₂ (IsLocalRing.residue v.valuationSubring)
      (IsLocalRing.residue v.valuationSubring ⟨x, hx'⟩) (Polynomial.derivative val_exists_lem_44) ≠ 0
    rw [Polynomial.eval₂_hom, Ne, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff, matrix_linear_eq_of_mvpoly_poly_lem_12,
      ← Polynomial.derivative_map, h_poly_hyp_98, h_step_hyp_21960]
    exact lt_irrefl 1
  have hint : IsIntegral K coreArithmeticDef_2134 := ⟨Polynomial.X ^ s.p - Polynomial.C ⟨coreArithmeticDef_2134 ^ s.p, hK coreArithmeticDef_2134⟩,
    Polynomial.monic_X_pow_sub_C _ s.prime.ne_zero, by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero]
      rfl⟩
  have hsep : IsSeparable K coreArithmeticDef_2134 := by
    unfold IsSeparable
    rw [Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hint)]
    intro h0
    obtain ⟨r, hr⟩ := minpoly.dvd K coreArithmeticDef_2134 h_poly_hyp_22
    apply diff_deriv_eq_lem_12
    rw [hr, Polynomial.derivative_mul, h0, zero_mul, zero_add, map_mul, minpoly.aeval, zero_mul]
  have hpc : coreArithmeticDef_2134 ∈ perfectClosure K (CoreArithmeticNs2216 v) :=
    (mem_perfectClosure_iff_pow_mem s.p).2 ⟨1, by rw [pow_one]; exact ⟨⟨coreArithmeticDef_2134 ^ s.p, hK coreArithmeticDef_2134⟩, rfl⟩⟩
  have hmem : coreArithmeticDef_2134 ∈ separableClosure K (CoreArithmeticNs2216 v) ⊓ perfectClosure K (CoreArithmeticNs2216 v) :=
    ⟨mem_separableClosure_iff.2 hsep, hpc⟩
  rw [separableClosure_inf_perfectClosure] at hmem
  obtain ⟨k, hk⟩ := IntermediateField.mem_bot.1 hmem
  rw [← hk]
  exact k.2

end Arithmetic2.AbelianHeights.Dual.ArtinGaloisNs2296
