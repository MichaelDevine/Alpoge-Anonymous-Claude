import Mathlib
import Proofs.ArtinGalois.MRingMatrix336
import Proofs.CoreArithmetic.ArtinGaloisConvNsValCoreArithmeticNs16
import Proofs.WittSubspace.GMvpolyPolySupp
import Proofs.MatrixLinear.MatrixLinearLocNsLocMatrixLinearLe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.M.ArtinGaloisConvNs

open Polynomial IntermediateField

theorem artin_galois_prop_lem_942 {ackermannBound K : Type*} [Field ackermannBound] [CharZero ackermannBound] [Field K] [Algebra ackermannBound K]
    (mvpoly_poly_det_exists_lem_2 : Derivation ackermannBound K K) {x : K} (hx : mvpoly_poly_det_exists_lem_2 x ≠ 0) : Transcendental ackermannBound x := by
  intro halg
  have hint : IsIntegral ackermannBound x := halg.isIntegral
  have hsep : (minpoly ackermannBound x).Separable := (minpoly.irreducible hint).separable
  have h := mvpoly_poly_det_exists_lem_2.map_aeval (minpoly ackermannBound x) x
  rw [minpoly.aeval, map_zero] at h
  exact hx ((smul_eq_zero.1 h.symm).resolve_left
    (hsep.aeval_derivative_ne_zero (minpoly.aeval ackermannBound x)))

theorem artin_galois_finite_lem_70 {ackermannBound K : Type} [Field ackermannBound] [Field K] [Algebra ackermannBound K] {s x : K}
    (hs : Transcendental ackermannBound s) (hK : FiniteDimensional ackermannBound⟮s⟯ K) (hx : Transcendental ackermannBound x) :
    FiniteDimensional ackermannBound⟮x⟯ K := by
  have hbs : IsTranscendenceBasis ackermannBound (fun _ : Unit => s) := by
    rw [(algebraicIndependent_unique_type_iff.2 hs).isTranscendenceBasis_iff_isAlgebraic,
      Set.range_const]
    open IntermediateField.algebraAdjoinAdjoin in
    exact Algebra.IsAlgebraic.trans (R := Algebra.adjoin ackermannBound {s}) (S := ackermannBound⟮s⟯) (A := K)
  have hbx : IsTranscendenceBasis ackermannBound (fun _ : Unit => x) :=
    (algebraicIndependent_unique_type_iff.2 hx).isTranscendenceBasis_of_trdeg_le_of_finite
      (by rw [← hbs.cardinalMk_eq_trdeg])
  have halg := hbx.isAlgebraic_field
  rw [Set.range_const] at halg
  have h_step_hyp_59778 : IsIntegral ackermannBound⟮x⟯ s := (halg.isAlgebraic s).isIntegral
  set E := IntermediateField.adjoin ackermannBound⟮x⟯ {s}
  have h1 : FiniteDimensional ackermannBound⟮x⟯ E := IntermediateField.adjoin.finiteDimensional h_step_hyp_59778
  have hle : ackermannBound⟮s⟯ ≤ E.restrictScalars ackermannBound :=
    IntermediateField.adjoin_simple_le_iff.2 (IntermediateField.mem_adjoin_simple_self _ s)
  let _ := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower ackermannBound⟮s⟯ (E.restrictScalars ackermannBound) K := .of_algebraMap_eq' rfl
  have h2 : FiniteDimensional (E.restrictScalars ackermannBound) K :=
    Module.Finite.of_restrictScalars_finite ackermannBound⟮s⟯ _ K
  have h3 : FiniteDimensional E K := h2
  exact Module.Finite.trans E K

theorem artin_galois_eq_zero_lem_192 {ackermannBound K : Type*} [Field ackermannBound] [Field K] [Algebra ackermannBound K] {l : K}
    (hl : Transcendental ackermannBound l) (h_ne_zero_hyp_608 : l ≠ 0) {n : ℕ} (hn : 0 < n) (p q : ackermannBound[X])
    (h : l ^ n * aeval l p = aeval l⁻¹ q) : p = 0 := by
  letI : Invertible l⁻¹ := invertibleOfNonzero (inv_ne_zero h_ne_zero_hyp_608)
  set d := q.natDegree
  have hr := eval₂_reflect_mul_pow (algebraMap ackermannBound K) l⁻¹ d q le_rfl
  rw [invOf_eq_inv, inv_inv] at hr
  have key : aeval l (X ^ (n + d) * p) = aeval l (q.reflect d) := by
    have hr' : eval₂ (algebraMap ackermannBound K) l (q.reflect d) = l ^ d * aeval l⁻¹ q := by
      rw [aeval_def, ← hr, inv_pow]; field_simp
    rw [map_mul, map_pow, aeval_X, aeval_def (R := ackermannBound) l (q.reflect d), hr', ← h]
    ring
  have hinj := (transcendental_iff_injective.1 hl) key
  by_contra hp
  have h1 := congrArg natDegree hinj
  rw [natDegree_X_pow_mul (n + d) hp] at h1
  have h2 : (q.reflect d).natDegree ≤ d := by
    have := natDegree_reflect_le (N := d) (p := q); simpa [d] using this
  omega

end AbelianHeightsNs446.M.ArtinGaloisConvNs

namespace AbelianHeightsNs446.M.ArtinGaloisConvNs

open Polynomial IntermediateField

section Conv

variable {K : Type*} [Field K]

noncomputable def IsArtinGaloisEqZeroPred16 (w : Valuation K (WithZero (Multiplicative ℤ))) (z : K) : WithTop ℤ :=
  if w z = 0 then ⊤ else ((-(WithZero.log (w z)) : ℤ) : WithTop ℤ)

theorem artin_galois_ne_zero_lem_486 (w : Valuation K (WithZero (Multiplicative ℤ))) {a b : K} (h : w a ≤ w b) : IsArtinGaloisEqZeroPred16 w b ≤ IsArtinGaloisEqZeroPred16 w a := by
  unfold IsArtinGaloisEqZeroPred16
  by_cases ha : w a = 0
  · simp [ha]
  · have hb : w b ≠ 0 := fun hb => ha (le_antisymm (hb ▸ h) zero_le)
    simp only [ha, hb, if_false, WithTop.coe_le_coe, neg_le_neg_iff]
    exact (WithZero.log_le_log ha hb).2 h

noncomputable def absDef_22 (w : Valuation K (WithZero (Multiplicative ℤ))) : AddValuation K (WithTop ℤ) :=
  AddValuation.of (IsArtinGaloisEqZeroPred16 w) (by simp [IsArtinGaloisEqZeroPred16]) (by simp [IsArtinGaloisEqZeroPred16])
    (fun x y => by
      rcases le_total (w x) (w y) with h | h
      · exact le_trans (min_le_right _ _)
          (artin_galois_ne_zero_lem_486 w (le_trans (w.map_add x y) (max_le h le_rfl)))
      · exact le_trans (min_le_left _ _)
          (artin_galois_ne_zero_lem_486 w (le_trans (w.map_add x y) (max_le le_rfl h))))
    (fun x y => by
      unfold IsArtinGaloisEqZeroPred16
      by_cases hx : w x = 0
      · simp [hx]
      by_cases hy : w y = 0
      · simp [hy]
      simp only [map_mul, mul_eq_zero, hx, hy, or_self, if_false]
      rw [WithZero.log_mul hx hy, neg_add, WithTop.coe_add])

theorem artin_galois_iff_lem_800 (w : Valuation K (WithZero (Multiplicative ℤ))) (z : K) : absDef_22 w z = IsArtinGaloisEqZeroPred16 w z := rfl

theorem artin_galois_iff_lem_498 (w : Valuation K (WithZero (Multiplicative ℤ))) (z : K) : 0 ≤ absDef_22 w z ↔ w z ≤ 1 := by
  rw [artin_galois_iff_lem_800]; unfold IsArtinGaloisEqZeroPred16
  by_cases hz : w z = 0
  · simp [hz]
  · rw [if_neg hz, WithTop.coe_nonneg, ← WithZero.exp_zero, ← WithZero.log_le_iff_le_exp hz]
    omega

end Conv

open scoped IntermediateField.algebraAdjoinAdjoin in
open IsDedekindDomain in
theorem artin_galois_prop_lem_2122 {ackermannBound K : Type} [Field ackermannBound] [CharZero ackermannBound] [Field K] [Algebra ackermannBound K] {s : K}
    (hK : FiniteDimensional ackermannBound⟮s⟯ K) {y : K}
    (hy : ∀ (v : AddValuation K (WithTop ℤ)) (π : K), AbelianHeightsNs446.G.IsWittSubspacePropPred56 (κ := ackermannBound) s v π →
      0 ≤ v y) :
    ∃ p : ackermannBound[X], ((Algebra.norm ackermannBound⟮s⟯ y : ackermannBound⟮s⟯) : K) = aeval s p := by
  classical
  let A := Algebra.adjoin ackermannBound {s}
  have hsurj : Function.Surjective
      (aeval (⟨s, Algebra.self_mem_adjoin_singleton ackermannBound s⟩ : A) : ackermannBound[X] →ₐ[ackermannBound] A) := by
    rintro ⟨a, ha⟩
    have ha' : a ∈ Algebra.adjoin ackermannBound {s} := ha
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha'
    obtain ⟨p, rfl⟩ := ha'
    exact ⟨p, Subtype.ext (by simp [Polynomial.aeval_subalgebra_coe])⟩
  have h_step_hyp_56742 : True := by
    trivial
  haveI : IsPrincipalIdealRing A := IsPrincipalIdealRing.of_surjective _ hsurj
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap ackermannBound K).injective
  haveI : IsDedekindDomain (integralClosure A K) := integralClosure.isDedekindDomain A ackermannBound⟮s⟯ K
  haveI : IsFractionRing (integralClosure A K) K :=
    integralClosure.isFractionRing_of_finite_extension ackermannBound⟮s⟯ K
  have h_eq_hyp_76 : ∀ (P : HeightOneSpectrum (integralClosure A K)) (a : A),
      P.valuation K (a : K) ≤ 1 := fun P a =>
    P.valuation_le_one (K := K) (⟨(a : K), isIntegral_algebraMap (R := A) (x := a)⟩ :
      integralClosure A K)
  have hmem : y ∈ (algebraMap (integralClosure A K) K).range := by
    refine HeightOneSpectrum.mem_integers_of_valuation_le_one (R := integralClosure A K) K y fun P => ?_
    obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer K
    rw [← artin_galois_iff_lem_498]
    refine hy (absDef_22 (P.valuation K)) π ⟨fun c hc => ?_, ?_, ?_⟩
    · have h1 := h_eq_hyp_76 P (algebraMap ackermannBound A c)
      have h2 := h_eq_hyp_76 P (algebraMap ackermannBound A c⁻¹)
      simp only [Subalgebra.coe_algebraMap] at h1 h2
      have hm : P.valuation K (algebraMap ackermannBound K c) * P.valuation K (algebraMap ackermannBound K c⁻¹) = 1 := by
        rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
      have : P.valuation K (algebraMap ackermannBound K c) = 1 :=
        le_antisymm h1 (hm ▸ mul_le_of_le_one_right' h2)
      rw [artin_galois_iff_lem_800, IsArtinGaloisEqZeroPred16, this]; simp
    · rw [artin_galois_iff_lem_498]
      exact h_eq_hyp_76 P ⟨s, Algebra.self_mem_adjoin_singleton ackermannBound s⟩
    · rw [artin_galois_iff_lem_800, IsArtinGaloisEqZeroPred16, hπ]; simp
  obtain ⟨r, hr⟩ := hmem
  have hint : IsIntegral A y := hr ▸ r.2
  have hn := Algebra.isIntegral_norm ackermannBound⟮s⟯ hint
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 hn
  have h_mem_hyp_2806 : (a : K) ∈ Algebra.adjoin ackermannBound {s} := a.2
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h_mem_hyp_2806
  obtain ⟨p, hp⟩ := h_mem_hyp_2806
  exact ⟨p, by rw [← ha]; exact hp.symm⟩

end AbelianHeightsNs446.M.ArtinGaloisConvNs

namespace AbelianHeightsNs446.M.ArtinGaloisConvNs

open Polynomial IntermediateField

theorem artin_galois_le_lem_674 {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)} {a b : K}
    (ha : v a ≤ 0) (h : 0 ≤ v (a * b)) : 0 ≤ v b :=
  le_trans h (by rw [AddValuation.map_mul]; exact add_le_of_nonpos_left ha)

theorem artin_galois_le_lem_3586 {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ)) (x : K) :
    v (artinGaloisDef_1432 v x 0) ≤ 0 := by
  unfold artinGaloisDef_1432; split_ifs with h
  · exact h.le
  · simp

theorem artin_galois_eq_lem_4292 (hG : AbelianHeightsNs446.G.WittSubspaceStruct156) : AbelianHeightsNs446.M.CoreArithmeticNs180 := by
  intro ackermannBound K _ _ _ _ s mvpoly_poly_det_exists_lem_2 l l' h_closed_hyp_32 h_ne_zero_hyp_656 h_ne_hyp_340 Ψ hΨ
  obtain ⟨hs, hfin, hdl, h_ne_zero_hyp_608, val_fld_1682⟩ := h_closed_hyp_32
  have h_prod_hyp_16 : FiniteDimensional ackermannBound⟮s⟯ K := hfin
  have core_arithmetic_prop_lem_1342 : Transcendental ackermannBound l := artin_galois_prop_lem_942 mvpoly_poly_det_exists_lem_2 hdl
  have h_lin_indep_hyp_16 : mvpoly_poly_det_exists_lem_2 l⁻¹ ≠ 0 := by
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_ne_zero (neg_ne_zero.2 (pow_ne_zero _ (inv_ne_zero h_ne_zero_hyp_608))) hdl
  have h_eq_hyp_8232 := artin_galois_prop_lem_942 mvpoly_poly_det_exists_lem_2 h_lin_indep_hyp_16
  have h_finite_hyp_214 : FiniteDimensional ackermannBound⟮l⟯ K := artin_galois_finite_lem_70 hs h_prod_hyp_16 core_arithmetic_prop_lem_1342
  have h_finite_hyp_32 : FiniteDimensional ackermannBound⟮l⁻¹⟯ K := artin_galois_finite_lem_70 hs h_prod_hyp_16 h_eq_hyp_8232
  have loc : ∀ t : K, Transcendental ackermannBound t → FiniteDimensional ackermannBound⟮t⟯ K →
      ∀ (v : AddValuation K (WithTop ℤ)) (π : K), AbelianHeightsNs446.G.IsWittSubspacePropPred56 (κ := ackermannBound) t v π →
        0 ≤ v (artinGaloisDef_1432 v l' 0 * Ψ 0 2 * (artinGaloisDef_1432 v l 2)⁻¹) := by
    intro t ht cardSumDef_10 v π core_arithmetic_eq_lem_15176
    obtain ⟨h1, h2⟩ := hG ackermannBound K t ht cardSumDef_10 v π core_arithmetic_eq_lem_15176 (mvpoly_poly_det_exists_lem_2.restrictScalars ℤ)
      (fun c => by simp [Derivation.coe_restrictScalars])
      (fun h => hdl (by simpa [Derivation.coe_restrictScalars] using DFunLike.congr_fun h l))
    simp only [Derivation.coe_restrictScalars] at h1 h2
    refine core_arithmetic_le_of_matrix_lem_20 ((π / mvpoly_poly_det_exists_lem_2 π) • mvpoly_poly_det_exists_lem_2) (v := v) (π := π) ?_ core_arithmetic_eq_lem_15176.2.2 ?_ ?_ h_ne_zero_hyp_608 val_fld_1682 h_ne_zero_hyp_656 h_ne_hyp_340
      Ψ ?_
    · simpa using h1
    · intro g hg; simpa using h2 g hg
    · intro n hn
      have := core_arithmetic_eq_lem_15176.1 (n : ackermannBound) (Nat.cast_ne_zero.2 hn)
      simpa using this
    · ext i j
      have := congrFun (congrFun hΨ i) j
      simp only [Matrix.map_apply, Derivation.smul_apply, smul_eq_mul, Matrix.sub_apply,
        Matrix.smul_apply] at this ⊢
      rw [this]; ring
  have hA : ∀ (v : AddValuation K (WithTop ℤ)) (π : K), AbelianHeightsNs446.G.IsWittSubspacePropPred56 (κ := ackermannBound) l v π →
      0 ≤ v (Ψ 0 2) := by
    intro v π core_arithmetic_eq_lem_15176
    have h := loc l core_arithmetic_prop_lem_1342 h_finite_hyp_214 v π core_arithmetic_eq_lem_15176
    have hl : ¬ v l < 0 := not_lt.2 core_arithmetic_eq_lem_15176.2.1
    have e : artinGaloisDef_1432 v l 2 = 1 := by simp [artinGaloisDef_1432, hl]
    rw [e, inv_one, mul_one] at h
    exact artin_galois_le_lem_674 (artin_galois_le_lem_3586 v l') h
  have hB : ∀ (v : AddValuation K (WithTop ℤ)) (π : K), AbelianHeightsNs446.G.IsWittSubspacePropPred56 (κ := ackermannBound) l⁻¹ v π →
      0 ≤ v (l * Ψ 0 2) := by
    intro v π core_arithmetic_eq_lem_15176
    have h := loc l⁻¹ h_eq_hyp_8232 h_finite_hyp_32 v π core_arithmetic_eq_lem_15176
    by_cases hl : v l < 0
    · have e : artinGaloisDef_1432 v l 2 = l⁻¹ := by simp [artinGaloisDef_1432, hl]
      rw [e, inv_inv, show artinGaloisDef_1432 v l' 0 * Ψ 0 2 * l = artinGaloisDef_1432 v l' 0 * (l * Ψ 0 2) by ring] at h
      exact artin_galois_le_lem_674 (artin_galois_le_lem_3586              v l') h
    · have e : artinGaloisDef_1432 v l 2 = 1 := by simp [artinGaloisDef_1432, hl]
      rw [e, inv_one, mul_one] at h
      rw [AddValuation.map_mul]
      exact add_nonneg (not_lt.1 hl)    (artin_galois_le_lem_674 (artin_galois_le_lem_3586 v l') h)
  obtain ⟨p, hp⟩ := artin_galois_prop_lem_2122 h_finite_hyp_214 hA
  obtain ⟨q, hq⟩ := artin_galois_prop_lem_2122 h_finite_hyp_32 hB
  have h_step_hyp_51576 : ackermannBound⟮l⁻¹⟯ = ackermannBound⟮l⟯ := le_antisymm
    (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self ackermannBound l)))
    (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self ackermannBound l⁻¹)))
  have h_step_hyp_30598 : ∀ (PolynomialRingsNs1186 MatrixLinearNs1124 : IntermediateField ackermannBound K), PolynomialRingsNs1186 = MatrixLinearNs1124 → ∀ z : K,
      ((Algebra.norm PolynomialRingsNs1186 z : PolynomialRingsNs1186) : K) = ((Algebra.norm MatrixLinearNs1124 z : MatrixLinearNs1124) : K) := by
    rintro PolynomialRingsNs1186 MatrixLinearNs1124 rfl z; rfl
  rw [h_step_hyp_30598 _ _ h_step_hyp_51576] at hq
  have hmul : ((Algebra.norm ackermannBound⟮l⟯ (l * Ψ 0 2) : ackermannBound⟮l⟯) : K) =
      l ^ Module.finrank ackermannBound⟮l⟯ K * aeval l p := by
    rw [show l * Ψ 0 2 = algebraMap ackermannBound⟮l⟯ K (AdjoinSimple.gen ackermannBound l) * Ψ 0 2 from rfl, map_mul,
      Algebra.norm_algebraMap, IntermediateField.coe_mul, IntermediateField.coe_pow,
      AdjoinSimple.coe_gen, hp]
  rw [hmul] at hq
  have hp0 := artin_galois_eq_zero_lem_192 core_arithmetic_prop_lem_1342 h_ne_zero_hyp_608 Module.finrank_pos p q hq
  rw [hp0, map_zero] at hp
  have core_arithmetic_le_lem_1142 : Algebra.norm ackermannBound⟮l⟯ (Ψ 0 2) = 0 := by exact_mod_cast hp
  exact Algebra.norm_eq_zero_iff.1 core_arithmetic_le_lem_1142

end AbelianHeightsNs446.M.ArtinGaloisConvNs

namespace AbelianHeightsNs446.M

theorem artin_galois_eq_lem_9748 : AbelianHeightsNs446.M.CoreArithmeticNs180 := ArtinGaloisConvNs.artin_galois_eq_lem_4292 AbelianHeightsNs446.G.matrix_linear_eq_lem_4368

end AbelianHeightsNs446.M
