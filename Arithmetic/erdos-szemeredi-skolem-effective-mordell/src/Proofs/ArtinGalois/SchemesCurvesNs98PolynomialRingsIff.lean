module
public import Proofs.CoreArithmetic.CoreArithmeticNs2408ConvexMeasureNs1966

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408.SchemesCurvesNs98
open Dual Polynomial
open scoped NNReal

private lemma polynomial_rings_iff_of_val_lem {K : Type*} [Field K] (w : Valuation K ℝ≥0)
    (a : w.valuationSubring) : IsUnit a ↔ w a = 1 := by
  have ha : w a ≤ 1 := a.2
  constructor
  · rintro ha'
    obtain ⟨b, hb⟩ := ha'.exists_right_inv
    have hK : (a : K) * (b : K) = 1 := by
      have := congrArg (fun x : w.valuationSubring => (x : K)) hb
      simpa using this
    have hb1 : w b ≤ 1 := b.2
    by_contra coeff_ne_zero_of_val_lem
    have hlt := mul_lt_one_of_nonneg_of_lt_one_left zero_le (lt_of_le_of_ne ha coeff_ne_zero_of_val_lem) hb1
    rw [← map_mul, hK, map_one] at hlt
    exact lt_irrefl _ hlt
  · intro h
    have coeff_ne_zero_of_val_lem : (a : K) ≠ 0 := fun h0 => by rw [h0, map_zero] at h; exact zero_ne_one h
    let b : w.valuationSubring := ⟨(a : K)⁻¹, by
      show w (a : K)⁻¹ ≤ 1
      rw [map_inv₀, h, inv_one]⟩
    have hab : a * b = 1 := Subtype.ext (by simp [b, mul_inv_cancel₀ coeff_ne_zero_of_val_lem])
    exact ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, rfl⟩

private lemma combinatorics_graph_iff_of_val_lem {K : Type*} [Field K] (w : Valuation K ℝ≥0) (a : w.valuationSubring) :
    IsLocalRing.residue _ a = 0 ↔ w a < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    polynomial_rings_iff_of_val_lem]
  exact ⟨fun h => lt_of_le_of_ne a.2 h, ne_of_lt⟩

private lemma polynomial_rings_iff_of_val_lem_4 {K : Type*} [Field K] (w : Valuation K ℝ≥0) (a : w.valuationSubring) :
    IsLocalRing.residue _ a ≠ 0 ↔ w a = 1 := by
  rw [Ne, combinatorics_graph_iff_of_val_lem]
  exact ⟨fun h => le_antisymm a.2 (not_lt.1 h), fun h => by rw [h]; exact lt_irrefl 1⟩

private lemma polynomial_rings_eq_lem_3898 {K : Type*} [Field K] [IsAlgClosed K] (A : ValuationSubring K)
    (q : A[X]) (hq : q.Monic) : ∃ s : Multiset A, q = (s.map fun a => X - C a).prod := by
  classical
  set p := q.map (algebraMap A K) with hp
  have pm : p.Monic := hq.map _
  have hroots : ∀ α ∈ p.roots, ∃ a : A, algebraMap A K a = α := by
    intro α hα
    have hint : IsIntegral A α :=
      ⟨q, hq, by rw [← Polynomial.eval_map]; exact (Polynomial.mem_roots pm.ne_zero).1 hα⟩
    exact IsIntegrallyClosed.isIntegral_iff.1 hint
  let lift : K → A := fun α => if h : ∃ a : A, algebraMap A K a = α then h.choose else 0
  obtain ⟨coreArithmeticDef_2880, hs⟩ : ∃ coreArithmeticDef_2880 : Multiset A, coreArithmeticDef_2880.map (algebraMap A K) = p.roots := by
    refine ⟨p.roots.map lift, ?_⟩
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id p.roots]
    refine Multiset.map_congr rfl fun α hα => ?_
    simp only [Function.comp_apply, lift, dif_pos (hroots α hα), id]
    exact (hroots α hα).choose_spec
  refine ⟨coreArithmeticDef_2880, Polynomial.map_injective (algebraMap A K) (fun a b h => Subtype.ext h) ?_⟩
  calc q.map (algebraMap A K) = (p.roots.map fun a => X - C a).prod :=
        (prod_multiset_X_sub_C_of_monic_of_roots_card_eq pm IsAlgClosed.card_roots_eq_natDegree).symm
    _ = _ := by
        rw [← hs, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
        congr 1
        refine Multiset.map_congr rfl fun a _ => ?_
        simp

private lemma polynomial_rings_exists_lem_24 {K : Type*} [Field K] [IsAlgClosed K] (A : ValuationSubring K)
    (q : A[X]) (hq : IsUnit q.leadingCoeff) (e : A) (he : IsLocalRing.residue A (q.eval e) = 0) :
    ∃ z, q.eval z = 0 ∧ IsLocalRing.residue A z = IsLocalRing.residue A e := by
  obtain ⟨u, hu⟩ := hq
  have hm : (C ((u⁻¹ : Aˣ) : A) * q).Monic :=
    monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu]; exact u.inv_mul)
  obtain ⟨s, hs⟩ := polynomial_rings_eq_lem_3898 A _ hm
  have key : ∀ x, (C ((u⁻¹ : Aˣ) : A) * q).eval x = (s.map fun a => x - a).prod := by
    intro x
    rw [hs, eval_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun a _ => ?_
    simp
  have h0 : IsLocalRing.residue A ((s.map fun a => e - a).prod) = 0 := by
    rw [← key, eval_mul, eval_C, map_mul, he, mul_zero]
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map, Multiset.mem_map] at h0
  obtain ⟨a, ha, hae⟩ := h0
  refine ⟨a, ?_, ?_⟩
  · have h := key a
    rw [eval_mul, eval_C, Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨a, ha, sub_self a⟩)] at h
    exact (mul_eq_zero.1 h).resolve_left (Units.ne_zero _)
  · simp only [Function.comp_apply, map_sub] at hae
    exact (sub_eq_zero.1 hae).symm

variable {F Ω : Type} [Field F] [Field Ω] [Algebra ArtinGaloisStruct462 F] [Algebra ArtinGaloisStruct462 Ω] {g : ℕ} {s : ArtinGaloisDefsNs6}
  {v : Valuation F ℝ≥0} {w : Valuation Ω ℝ≥0} {ι : v.valuationSubring →+* IsLocalRing.ResidueField w.valuationSubring}
  {T : Fin g → F} {t : Fin g → Ω}

private structure ArtinGaloisNs2124 (s : ArtinGaloisDefsNs6) (v : Valuation F ℝ≥0) (w : Valuation Ω ℝ≥0)
    (ι : v.valuationSubring →+* IsLocalRing.ResidueField w.valuationSubring) (T : Fin g → F) (t : Fin g → Ω) :
    Prop where
  prop_fld_52 : ∀ c, v (algebraMap ArtinGaloisStruct462 F c) = s.v c
  prop_fld_1936 : ∀ c, w (algebraMap ArtinGaloisStruct462 Ω c) = s.v c
  prop_fld_1354 : ∀ i, v (T i) ≤ 1
  prop_fld_702 : ∀ i, w (t i) ≤ 1
  res_const : ∀ c h h', ι ⟨algebraMap ArtinGaloisStruct462 F c, h⟩ = IsLocalRing.residue _ ⟨algebraMap ArtinGaloisStruct462 Ω c, h'⟩
  prop_fld_690 : ∀ i h h', ι ⟨T i, h⟩ = IsLocalRing.residue _ ⟨t i, h'⟩
  zero_iff : ∀ x, ι x = 0 ↔ v x < 1
  matrix_linear_dvd_of_ideal_prime_lem : ArtinGaloisNs1820 s.v v T

private lemma convex_measure_prop_lem_20 (P : MvPolynomial (Fin g) ArtinGaloisStruct462) (hP : ∀ d, s.v (P.coeff d) ≤ 1) :
    ∃ P' : MvPolynomial (Fin g) s.v.valuationSubring, MvPolynomial.map s.v.valuationSubring.subtype P' = P := by
  classical
  refine ⟨∑ d ∈ P.support, MvPolynomial.monomial d ⟨P.coeff d, (Valuation.mem_valuationSubring_iff _ _).2 (hP d)⟩,
    ?_⟩
  rw [map_sum]
  conv_rhs => rw [P.as_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.map_monomial]
  rfl

private lemma ArtinGaloisNs2124.witt_subspace_eq_lem_48 (D : ArtinGaloisNs2124 s v w ι T t) (P : MvPolynomial (Fin g) ArtinGaloisStruct462)
    (hP : ∀ d, s.v (P.coeff d) ≤ 1) :
    ∃ h h', ι ⟨MvPolynomial.aeval T P, h⟩ = IsLocalRing.residue _ ⟨MvPolynomial.aeval t P, h'⟩ := by
  obtain ⟨P', rfl⟩ := convex_measure_prop_lem_20 P hP
  let φv : s.v.valuationSubring →+* v.valuationSubring := (algebraMap ArtinGaloisStruct462 F).restrict _ _ fun c hc => by
    rw [Valuation.mem_valuationSubring_iff] at hc ⊢; rw [D.prop_fld_52]; exact hc
  let h_val_hyp_230 : s.v.valuationSubring →+* w.valuationSubring := (algebraMap ArtinGaloisStruct462 Ω).restrict _ _ fun c hc => by
    rw [Valuation.mem_valuationSubring_iff] at hc ⊢; rw [D.prop_fld_1936]; exact hc
  let zmodDef_386 : Fin g → v.valuationSubring := fun i => ⟨T i, D.prop_fld_1354 i⟩
  let absDef_436 : Fin g → w.valuationSubring := fun i => ⟨t i, D.prop_fld_702 i⟩
  have eT : ((MvPolynomial.eval₂ φv zmodDef_386 P' : v.valuationSubring) : F) =
      MvPolynomial.aeval T (MvPolynomial.map s.v.valuationSubring.subtype P') := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    exact MvPolynomial.eval₂_comp_left v.valuationSubring.subtype φv zmodDef_386 P'
  have measurableDef_2 : ((MvPolynomial.eval₂ h_val_hyp_230 absDef_436 P' : w.valuationSubring) : Ω) =
      MvPolynomial.aeval t (MvPolynomial.map s.v.valuationSubring.subtype P') := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    exact MvPolynomial.eval₂_comp_left w.valuationSubring.subtype h_val_hyp_230 absDef_436 P'
  have core_arithmetic_eq_lem_15176 : MvPolynomial.aeval T (MvPolynomial.map s.v.valuationSubring.subtype P') ∈ v.valuationSubring :=
    eT ▸ (MvPolynomial.eval₂ φv zmodDef_386 P').2
  have hw : MvPolynomial.aeval t (MvPolynomial.map s.v.valuationSubring.subtype P') ∈ w.valuationSubring :=
    measurableDef_2 ▸ (MvPolynomial.eval₂ h_val_hyp_230 absDef_436 P').2
  refine ⟨core_arithmetic_eq_lem_15176, hw, ?_⟩
  have convexMeasureDef_372 : (⟨_, core_arithmetic_eq_lem_15176⟩ : v.valuationSubring) = MvPolynomial.eval₂ φv zmodDef_386 P' := Subtype.ext eT.symm
  have kw : (⟨_, hw⟩ : w.valuationSubring) = MvPolynomial.eval₂ h_val_hyp_230 absDef_436 P' := Subtype.ext measurableDef_2.symm
  rw [convexMeasureDef_372, kw, MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_comp_left]
  congr 1
  · exact RingHom.ext fun c => D.res_const c.1 _ _
  · funext i
    exact D.prop_fld_690 i _ _

private lemma ArtinGaloisNs2124.tensor_liouville_prop_lem_2 (D : ArtinGaloisNs2124 s v w ι T t) (P : MvPolynomial (Fin g) ArtinGaloisStruct462)
    (hP : ∀ d, s.v (P.coeff d) ≤ 1) (h1 : v (MvPolynomial.aeval T P) = 1) :
    w (MvPolynomial.aeval t P) = 1 ∧
      ∃ h h', ι ⟨MvPolynomial.aeval T P, h⟩ = IsLocalRing.residue _ ⟨MvPolynomial.aeval t P, h'⟩ := by
  obtain ⟨h, h', e⟩ := D.witt_subspace_eq_lem_48 P hP
  refine ⟨?_, h, h', e⟩
  have coeff_ne_zero_of_val_lem : ι ⟨_, h⟩ ≠ 0 := fun h0 => (ne_of_lt ((D.zero_iff _).1 h0)) h1
  rw [e] at coeff_ne_zero_of_val_lem
  exact (polynomial_rings_iff_of_val_lem_4 w _).1 coeff_ne_zero_of_val_lem

private lemma tensorLiouvilleDef_6 (hG : ArtinGaloisNs1820 s.v v T) (P : MvPolynomial (Fin g) ArtinGaloisStruct462) (hP : P ≠ 0) :
    ∃ c : ArtinGaloisStruct462, c ≠ 0 ∧ (∀ d, s.v ((MvPolynomial.C c⁻¹ * P).coeff d) ≤ 1) ∧
      v (MvPolynomial.aeval T (MvPolynomial.C c⁻¹ * P)) = 1 := by
  classical
  obtain ⟨d₀, hd₀, hmax⟩ := Finset.exists_max_image P.support (fun d => s.v (P.coeff d))
    (MvPolynomial.support_nonempty.2 hP)
  have hc : P.coeff d₀ ≠ 0 := MvPolynomial.mem_support_iff.1 hd₀
  have mvpoly_poly_supp_mem_lem_114 : s.v (P.coeff d₀) ≠ 0 := (Valuation.ne_zero_iff _).2 hc
  have matrix_linear_eq_lem_10524 : ∀ d, s.v ((MvPolynomial.C (P.coeff d₀)⁻¹ * P).coeff d) ≤ 1 := by
    intro d
    rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀]
    by_cases hd : d ∈ P.support
    · rw [inv_mul_le_iff₀ (pos_iff_ne_zero.2 mvpoly_poly_supp_mem_lem_114), mul_one]
      exact hmax d hd
    · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero, mul_zero]
      exact zero_le_one
  refine ⟨P.coeff d₀, hc, matrix_linear_eq_lem_10524, ?_⟩
  rw [hG]
  refine le_antisymm (Finset.sup_le fun d _ => matrix_linear_eq_lem_10524 d) ?_
  have h1 : (MvPolynomial.C (P.coeff d₀)⁻¹ * P).coeff d₀ = 1 := by
    rw [MvPolynomial.coeff_C_mul, inv_mul_cancel₀ hc]
  have hm : d₀ ∈ (MvPolynomial.C (P.coeff d₀)⁻¹ * P).support := by
    rw [MvPolynomial.mem_support_iff, h1]
    exact one_ne_zero
  calc (1 : ℝ≥0) = s.v ((MvPolynomial.C (P.coeff d₀)⁻¹ * P).coeff d₀) := by rw [h1, map_one]
    _ ≤ _ := Finset.le_sup (f := fun d => s.v ((MvPolynomial.C (P.coeff d₀)⁻¹ * P).coeff d)) hm

private lemma coeff_abs_le_of_finrank_lem (hG : ArtinGaloisNs1820 s.v v T) (P : MvPolynomial (Fin g) ArtinGaloisStruct462) (hP : v (MvPolynomial.aeval T P) ≤ 1)
    (d) : s.v (P.coeff d) ≤ 1 := by
  classical
  by_cases hd : d ∈ P.support
  · rw [hG] at hP
    exact le_trans (Finset.le_sup (f := fun d => s.v (P.coeff d)) hd) hP
  · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero]
    exact zero_le_one

private lemma ArtinGaloisNs2124.mvpoly_poly_exists_lem_126 (D : ArtinGaloisNs2124 s v w ι T t) (p q : MvPolynomial (Fin g) ArtinGaloisStruct462) (hq : q ≠ 0) {x : F} {z : Ω}
    (hx : x * MvPolynomial.aeval T q = MvPolynomial.aeval T p) (hxv : v x ≤ 1)
    (hz : z * MvPolynomial.aeval t q = MvPolynomial.aeval t p) :
    w z ≤ 1 ∧ ∀ h h', ι ⟨x, h⟩ = IsLocalRing.residue _ ⟨z, h'⟩ := by
  obtain ⟨c, -, polynomial_rings_eq_lem_774, hv1⟩ := tensorLiouvilleDef_6 D.matrix_linear_dvd_of_ideal_prime_lem q hq
  have hx1 : x * MvPolynomial.aeval T (MvPolynomial.C c⁻¹ * q) =
      MvPolynomial.aeval T (MvPolynomial.C c⁻¹ * p) := by
    rw [map_mul, map_mul, MvPolynomial.aeval_C, ← hx]
    ring
  have matrix_linear_eq_lem_13028 : z * MvPolynomial.aeval t (MvPolynomial.C c⁻¹ * q) =
      MvPolynomial.aeval t (MvPolynomial.C c⁻¹ * p) := by
    rw [map_mul, map_mul, MvPolynomial.aeval_C, ← hz]
    ring
  have hp1 : ∀ d, s.v ((MvPolynomial.C c⁻¹ * p).coeff d) ≤ 1 :=
    coeff_abs_le_of_finrank_lem D.matrix_linear_dvd_of_ideal_prime_lem _ (by rw [← hx1, map_mul, hv1, mul_one]; exact hxv)
  obtain ⟨hw1, hqv, hqw, eq⟩ := D.tensor_liouville_prop_lem_2 _ polynomial_rings_eq_lem_774 hv1
  obtain ⟨h_step_hyp_45388, h_eq_hyp_6708, tensor_liouville_eq_lem⟩ := D.witt_subspace_eq_lem_48 _ hp1
  have hzw : w z ≤ 1 := by
    have h := congrArg w matrix_linear_eq_lem_13028
    rw [map_mul, hw1, mul_one] at h
    rw [h]
    exact (Valuation.mem_valuationSubring_iff _ _).1 h_eq_hyp_6708
  refine ⟨hzw, fun h h' => ?_⟩
  have ev : (⟨x, h⟩ : v.valuationSubring) * ⟨_, hqv⟩ = ⟨_, h_step_hyp_45388⟩ := Subtype.ext hx1
  have primeSpectrumIdealPrimeSpectrumDef_10 : (⟨z, h'⟩ : w.valuationSubring) * ⟨_, hqw⟩ = ⟨_, h_eq_hyp_6708⟩ := Subtype.ext matrix_linear_eq_lem_13028
  have coeff_ne_zero_of_val_lem : IsLocalRing.residue _ (⟨_, hqw⟩ : w.valuationSubring) ≠ 0 := (polynomial_rings_iff_of_val_lem_4 w _).2 hw1
  apply mul_right_cancel₀ coeff_ne_zero_of_val_lem
  calc ι ⟨x, h⟩ * IsLocalRing.residue _ ⟨_, hqw⟩ = ι (⟨x, h⟩ * ⟨_, hqv⟩) := by rw [map_mul ι, eq]
    _ = IsLocalRing.residue _ (⟨z, h'⟩ * ⟨_, hqw⟩) := by rw [ev, tensor_liouville_eq_lem, primeSpectrumIdealPrimeSpectrumDef_10]
    _ = _ := map_mul _ _ _

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408.SchemesCurvesNs98

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408
open Dual Polynomial SchemesCurvesNs98
open scoped NNReal

public theorem artin_galois_le_lem_1192 : IsCoreArithmeticEqPred142 := by
  intro _ h_le_hyp_1800 zmodDef_324 F _ _ s v g Ω _ _ _ w ι ⟨T, hch⟩ hw h_lt_hyp_2068 h_step_hyp_53436
  have hT : ∀ i, v (T i) ≤ 1 := hch.frame.mem
  have hind : AlgebraicIndependent ArtinGaloisStruct462 T := hch.frame.basis.1
  have hvw : IsArtinGaloisExistsPred20 s v := (zmodDef_324 F s v).1 hch.place
  choose t' ht' using fun i => IsLocalRing.residue_surjective (ι ⟨T i, hT i⟩)
  let t : Fin g → Ω := fun i => (t' i : Ω)
  have D : ArtinGaloisNs2124 s v w ι T t :=
    { prop_fld_52 := hch.place.const
      prop_fld_1936 := hw.1
      prop_fld_1354 := hT
      prop_fld_702 := fun i => (t' i).2
      res_const := h_step_hyp_53436
      prop_fld_690 := fun i _ _ => (ht' i).symm
      zero_iff := h_lt_hyp_2068
      matrix_linear_dvd_of_ideal_prime_lem := hch.matrix_linear_dvd_of_ideal_prime_lem }
  have h_step_hyp_59332 : AlgebraicIndependent ArtinGaloisStruct462 t := by
    rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
    intro P hP0
    by_contra hP
    obtain ⟨c, -, matrix_linear_eq_lem_10524, hv1⟩ := tensorLiouvilleDef_6 D.matrix_linear_dvd_of_ideal_prime_lem P hP
    have h := (D.tensor_liouville_prop_lem_2 _ matrix_linear_eq_lem_10524 hv1).1
    rw [map_mul, MvPolynomial.aeval_C, hP0, mul_zero, map_zero] at h
    exact zero_ne_one h
  have h_inj_hyp_76 := algebraicIndependent_iff_injective_aeval.1 hind
  have h_inj_hyp_230 := algebraicIndependent_iff_injective_aeval.1 h_step_hyp_59332
  set K := IntermediateField.adjoin ArtinGaloisStruct462 (Set.range T)
  let a₀ : K →ₐ[ArtinGaloisStruct462] Ω :=
    (IsFractionRing.liftAlgHom (K := FractionRing (MvPolynomial (Fin g) ArtinGaloisStruct462)) h_inj_hyp_230).comp hind.reprField
  have hK : ∀ k : K, v (k : F) ≤ 1 →
      w (a₀ k) ≤ 1 ∧ ∀ h h', ι ⟨(k : F), h⟩ = IsLocalRing.residue _ ⟨a₀ k, h'⟩ := by
    intro k hk
    obtain ⟨p, q, hq, hf⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin g) ArtinGaloisStruct462) (hind.reprField k)
    have polynomial_rings_eq_lem_1442 : q ≠ 0 := nonZeroDivisors.ne_zero hq
    have h_step_hyp_11646 : (k : F) = MvPolynomial.aeval T p / MvPolynomial.aeval T q := by
      have hk' : k = hind.aevalEquivField (hind.reprField k) := (hind.aevalEquivField.apply_symm_apply k).symm
      rw [hk', AlgebraicIndependent.aevalEquivField_apply_coe, ← hf, map_div₀]
      erw [IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap]
      rfl
    have h_step_hyp_41054 : a₀ k = MvPolynomial.aeval t p / MvPolynomial.aeval t q := by
      show IsFractionRing.liftAlgHom h_inj_hyp_230 (hind.reprField k) = _
      rw [← hf, map_div₀, IsFractionRing.liftAlgHom_apply, IsFractionRing.liftAlgHom_apply]
      erw [IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap]
      rfl
    refine D.mvpoly_poly_exists_lem_126 p q polynomial_rings_eq_lem_1442 ?_ hk ?_
    · rw [h_step_hyp_11646]
      exact div_mul_cancel₀ _ fun h => polynomial_rings_eq_lem_1442 (h_inj_hyp_76 (h.trans (map_zero _).symm))
    · rw [h_step_hyp_41054]
      exact div_mul_cancel₀ _ fun h => polynomial_rings_eq_lem_1442 (h_inj_hyp_230 (h.trans (map_zero _).symm))
  obtain ⟨y, hy⟩ := hch.etale
  obtain ⟨h_step_hyp_7018, h_step_hyp_60118, h_step_hyp_32304, -⟩ := id hy
  have hqm : (minpoly K y).Monic := minpoly.monic h_step_hyp_7018
  have h_step_hyp_25724 : (minpoly K y).map (algebraMap K F) ∈ Polynomial.lifts (algebraMap v.valuationSubring F) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    exact ⟨⟨_, (Valuation.mem_valuationSubring_iff _ _).2 (h_step_hyp_32304 n)⟩, rfl⟩
  obtain ⟨sumDef_204, h_mem_hyp_18, -, h_step_hyp_39798⟩ := Polynomial.lifts_and_natDegree_eq_and_monic h_step_hyp_25724 (hqm.map _)
  have h_step_hyp_37882 : v y ≤ 1 := by
    have hint : IsIntegral v.valuationSubring y := ⟨sumDef_204, h_step_hyp_39798, by
      rw [← Polynomial.eval_map, h_mem_hyp_18, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]⟩
    obtain ⟨mvpolyPolyDef_1426, hyA⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
    rw [← hyA]
    exact mvpolyPolyDef_1426.2
  let artinGaloisDef_864 : v.valuationSubring := ⟨y, h_step_hyp_37882⟩
  have h_step_hyp_498 : sumDef_204.eval artinGaloisDef_864 = 0 := by
    apply Subtype.ext
    change algebraMap v.valuationSubring F (sumDef_204.eval artinGaloisDef_864) = 0
    rw [← Polynomial.eval₂_hom, ← Polynomial.eval_map, h_mem_hyp_18, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact minpoly.aeval K y
  have h_log_le_hyp_1098 : (minpoly K y).map (a₀ : K →+* Ω) ∈ Polynomial.lifts (algebraMap w.valuationSubring Ω) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    exact ⟨⟨_, (Valuation.mem_valuationSubring_iff _ _).2 (hK _ (h_step_hyp_32304 n)).1⟩, rfl⟩
  obtain ⟨MatrixLinearNs1976, h_step_hyp_18422, -, h_step_hyp_3486⟩ := Polynomial.lifts_and_natDegree_eq_and_monic h_log_le_hyp_1098 (hqm.map _)
  obtain ⟨e, he⟩ := IsLocalRing.residue_surjective (ι artinGaloisDef_864)
  have h_step_hyp_40776 : MatrixLinearNs1976.map (IsLocalRing.residue w.valuationSubring) = sumDef_204.map ι := by
    ext n
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    have h1 := congrArg (fun p => p.coeff n) h_step_hyp_18422
    have h2 := congrArg (fun p => p.coeff n) h_mem_hyp_18
    simp only [Polynomial.coeff_map] at h1 h2
    have e1 : MatrixLinearNs1976.coeff n = ⟨a₀ ((minpoly K y).coeff n),
        (Valuation.mem_valuationSubring_iff _ _).2 (hK _ (h_step_hyp_32304 n)).1⟩ := Subtype.ext h1
    have e2 : sumDef_204.coeff n = ⟨algebraMap K F ((minpoly K y).coeff n),
        (Valuation.mem_valuationSubring_iff _ _).2 (h_step_hyp_32304 n)⟩ := Subtype.ext h2
    rw [e1, e2]
    exact ((hK _ (h_step_hyp_32304 n)).2 _ _).symm
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : IsLocalRing.residue _ (MatrixLinearNs1976.eval e) = 0 := by
    rw [← Polynomial.eval₂_hom, ← Polynomial.eval_map, h_step_hyp_40776, he, Polynomial.eval_map, Polynomial.eval₂_hom, h_step_hyp_498,
      map_zero]
  obtain ⟨z, h_step_hyp_21172, hzr⟩ :=
    polynomial_rings_exists_lem_24 w.valuationSubring MatrixLinearNs1976 (by rw [h_step_hyp_3486.leadingCoeff]; exact isUnit_one) e witt_subspace_prop_of_mvpoly_poly_lem_138
  have h_eq_zero_hyp_72 : (minpoly K y).eval₂ (a₀ : K →+* Ω) (z : Ω) = 0 := by
    rw [← Polynomial.eval_map, ← h_step_hyp_18422, Polynomial.eval_map]
    change MatrixLinearNs1976.eval₂ (algebraMap w.valuationSubring Ω) (algebraMap w.valuationSubring Ω z) = 0
    rw [Polynomial.eval₂_hom, h_step_hyp_21172, map_zero]
  letI : Algebra K Ω := (a₀ : K →+* Ω).toAlgebra
  let pb := IntermediateField.adjoin.powerBasis h_step_hyp_7018
  have hgen : Polynomial.aeval (z : Ω) (minpoly K pb.gen) = 0 := by
    rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen, Polynomial.aeval_def]
    exact h_eq_zero_hyp_72
  let IsArtinGaloisLtPred82 : F ≃ₐ[K] IntermediateField.adjoin K {y} :=
    IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq h_step_hyp_60118.symm)
  let polynomial_rings_eq_lem_4016 : F →ₐ[K] Ω := (pb.lift _ hgen).comp IsArtinGaloisLtPred82.toAlgHom
  have h_step_hyp_50392 : ∀ k : K, polynomial_rings_eq_lem_4016 (algebraMap K F k) = a₀ k := fun k => polynomial_rings_eq_lem_4016.commutes k
  have hby : polynomial_rings_eq_lem_4016 y = z := by
    have h : IsArtinGaloisLtPred82 y = pb.gen := by
      apply Subtype.ext
      simp [IsArtinGaloisLtPred82, pb]
    show pb.lift _ hgen (IsArtinGaloisLtPred82 y) = z
    rw [h, PowerBasis.lift_gen]
  let a : F →ₐ[ArtinGaloisStruct462] Ω :=
    { polynomial_rings_eq_lem_4016.toRingHom with
      commutes' := fun c => by
        show polynomial_rings_eq_lem_4016 (algebraMap ArtinGaloisStruct462 F c) = algebraMap ArtinGaloisStruct462 Ω c
        rw [IsScalarTower.algebraMap_apply ArtinGaloisStruct462 K F c, h_step_hyp_50392]
        exact a₀.commutes c }
  have haK : ∀ k : K, a (algebraMap K F k) = a₀ k := h_step_hyp_50392
  have hay : a y = z := hby
  have h_eq_hyp_6194 : ∀ x ∈ Subring.closure (insert y {x ∈ Set.range (algebraMap K F) | v x ≤ 1}),
      ∃ (convexMeasureDef_152 : v.valuationSubring) (tensorLiouvilleDef_118 : w.valuationSubring), (convexMeasureDef_152 : F) = x ∧ (tensorLiouvilleDef_118 : Ω) = a x ∧
        ι convexMeasureDef_152 = IsLocalRing.residue _ tensorLiouvilleDef_118 := by
    intro x hx
    induction hx using Subring.closure_induction with
    | mem x hx =>
      rcases hx with hxy | ⟨⟨k, rfl⟩, hk⟩
      · rw [hxy]
        exact ⟨artinGaloisDef_864, z, rfl, hay.symm, by rw [hzr, he]⟩
      · exact ⟨⟨_, (Valuation.mem_valuationSubring_iff _ _).2 hk⟩,
          ⟨a₀ k, (Valuation.mem_valuationSubring_iff _ _).2 (hK k hk).1⟩, rfl, (haK k).symm, (hK k hk).2 _ _⟩
    | zero => exact ⟨0, 0, by simp, by simp, by rw [map_zero, map_zero]⟩
    | one => exact ⟨1, 1, by simp, by simp, by rw [map_one, map_one]⟩
    | add x₁ x₂ _ _ h₁ h₂ =>
      obtain ⟨v₁, w₁, hv₁, hw₁, e₁⟩ := h₁
      obtain ⟨v₂, w₂, hv₂, hw₂, e₂⟩ := h₂
      exact ⟨v₁ + v₂, w₁ + w₂, by simp [hv₁, hv₂], by simp [hw₁, hw₂], by rw [map_add, map_add, e₁, e₂]⟩
    | neg x₁ _ h₁ =>
      obtain ⟨v₁, w₁, hv₁, hw₁, e₁⟩ := h₁
      exact ⟨-v₁, -w₁, by simp [hv₁], by simp [hw₁], by rw [map_neg, map_neg, e₁]⟩
    | mul x₁ x₂ _ _ h₁ h₂ =>
      obtain ⟨v₁, w₁, hv₁, hw₁, e₁⟩ := h₁
      obtain ⟨v₂, w₂, hv₂, hw₂, e₂⟩ := h₂
      exact ⟨v₁ * v₂, w₁ * w₂, by simp [hv₁, hv₂], by simp [hw₁, hw₂], by rw [map_mul, map_mul, e₁, e₂]⟩
  have hF : ∀ x, v x ≤ 1 → w (a x) ≤ 1 ∧ ∀ h h', ι ⟨x, h⟩ = IsLocalRing.residue _ ⟨a x, h'⟩ := by
    intro x hx
    obtain ⟨p, hp, d, hd, core_arithmetic_eq_lem_3242, hxd⟩ := h_le_hyp_1800 K F v y hy x hx
    obtain ⟨coreArithmeticDef_584, tensorPower, h_step_hyp_45388, h_eq_hyp_6708, tensor_liouville_eq_lem⟩ := h_eq_hyp_6194 p hp
    obtain ⟨val_iff_lem_160, abs_lt_lem_58, h_step_hyp_42908, h_deg_hyp_22, core_arithmetic_exists_lem_920⟩ := h_eq_hyp_6194 d hd
    have coeff_ne_zero_of_val_lem : ι val_iff_lem_160 ≠ 0 := fun h0 => (ne_of_lt ((h_lt_hyp_2068 _).1 h0)) (by rw [h_step_hyp_42908]; exact core_arithmetic_eq_lem_3242)
    rw [core_arithmetic_exists_lem_920] at coeff_ne_zero_of_val_lem
    have h_deriv_hyp_20 : w (abs_lt_lem_58 : Ω) = 1 := (polynomial_rings_iff_of_val_lem_4 w _).1 coeff_ne_zero_of_val_lem
    have hax : a x * (abs_lt_lem_58 : Ω) = tensorPower := by rw [h_deg_hyp_22, h_eq_hyp_6708, ← map_mul, hxd]
    have hwx : w (a x) ≤ 1 := by
      have h := congrArg w hax
      rw [map_mul, h_deriv_hyp_20, mul_one] at h
      rw [h]
      exact tensorPower.2
    refine ⟨hwx, fun h h' => ?_⟩
    have ev : (⟨x, h⟩ : v.valuationSubring) * val_iff_lem_160 = coreArithmeticDef_584 := Subtype.ext (by simp [h_step_hyp_42908, h_step_hyp_45388, hxd])
    have primeSpectrumIdealPrimeSpectrumDef_10 : (⟨a x, h'⟩ : w.valuationSubring) * abs_lt_lem_58 = tensorPower := Subtype.ext (by simp [hax])
    apply mul_right_cancel₀ coeff_ne_zero_of_val_lem
    calc ι ⟨x, h⟩ * IsLocalRing.residue _ abs_lt_lem_58 = ι (⟨x, h⟩ * val_iff_lem_160) := by rw [map_mul ι, core_arithmetic_exists_lem_920]
      _ = IsLocalRing.residue _ (⟨a x, h'⟩ * abs_lt_lem_58) := by rw [ev, tensor_liouville_eq_lem, primeSpectrumIdealPrimeSpectrumDef_10]
      _ = _ := map_mul _ _ _
  refine ⟨a, ?_, fun x h h' => (hF x h).2 h h'⟩
  refine Valuation.ext fun x => ?_
  change w (a x) = v x
  by_cases hx0 : x = 0
  · rw [hx0, map_zero, map_zero, map_zero]
  obtain ⟨c, hc⟩ := hvw.2 x
  have hvx : v x ≠ 0 := (Valuation.ne_zero_iff v).2 hx0
  have hc0 : c ≠ 0 := fun h => hvx (by rw [hc, h, map_zero])
  have hcF : algebraMap ArtinGaloisStruct462 F c ≠ 0 := (_root_.map_ne_zero _).2 hc0
  have mvpoly_poly_supp_mem_lem_114 : s.v c ≠ 0 := (Valuation.ne_zero_iff _).2 hc0
  have hu1 : v (x / algebraMap ArtinGaloisStruct462 F c) = 1 := by rw [map_div₀, hc, D.prop_fld_52, div_self mvpoly_poly_supp_mem_lem_114]
  obtain ⟨hwu, hres⟩ := hF _ (le_of_eq hu1)
  have coeff_ne_zero_of_val_lem : ι ⟨x / algebraMap ArtinGaloisStruct462 F c, (Valuation.mem_valuationSubring_iff _ _).2 (le_of_eq hu1)⟩ ≠ 0 := fun h0 => (ne_of_lt ((h_lt_hyp_2068 _).1 h0)) hu1
  rw [hres _ hwu] at coeff_ne_zero_of_val_lem
  have h_step_hyp_57722 : w (a (x / algebraMap ArtinGaloisStruct462 F c)) = 1 := (polynomial_rings_iff_of_val_lem_4 w _).1 coeff_ne_zero_of_val_lem
  calc w (a x) = w (a (x / algebraMap ArtinGaloisStruct462 F c * algebraMap ArtinGaloisStruct462 F c)) := by rw [div_mul_cancel₀ x hcF]
    _ = v x := by rw [map_mul, map_mul, h_step_hyp_57722, a.commutes, D.prop_fld_1936, one_mul,    ← hc]

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408
