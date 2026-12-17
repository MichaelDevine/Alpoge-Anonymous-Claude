module
public import Proofs.General.AuxDefs20

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4104.AuxNs792
open Dual Polynomial
open scoped NNReal

private lemma iff_of_valuation_nnreal_lem {K : Type*} [Field K] (w : Valuation K ℝ≥0)
    (a : w.valuationSubring) : IsUnit a ↔ w a = 1 := by
  have ha : w a ≤ 1 := a.2
  constructor
  · rintro ha'
    obtain ⟨b, hb⟩ := ha'.exists_right_inv
    have hK : (a : K) * (b : K) = 1 := by
      have := congrArg (fun x : w.valuationSubring => (x : K)) hb
      simpa using this
    have hb1 : w b ≤ 1 := b.2
    by_contra aux_sym_8036
    have hlt := mul_lt_one_of_nonneg_of_lt_one_left zero_le (lt_of_le_of_ne ha aux_sym_8036) hb1
    rw [← map_mul, hK, map_one] at hlt
    exact lt_irrefl _ hlt
  · intro h
    have aux_sym_8036 : (a : K) ≠ 0 := fun h0 => by rw [h0, map_zero] at h; exact zero_ne_one h
    let b : w.valuationSubring := ⟨(a : K)⁻¹, by
      show w (a : K)⁻¹ ≤ 1
      rw [map_inv₀, h, inv_one]⟩
    have hab : a * b = 1 := Subtype.ext (by simp [b, mul_inv_cancel₀ aux_sym_8036])
    exact ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, rfl⟩

private lemma local_ring_iff_of_valuation_nnreal_lem {K : Type*} [Field K] (w : Valuation K ℝ≥0) (a : w.valuationSubring) :
    IsLocalRing.residue _ a = 0 ↔ w a < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    iff_of_valuation_nnreal_lem]
  exact ⟨fun h => lt_of_le_of_ne a.2 h, ne_of_lt⟩

private lemma aux_iff_lem_649 {K : Type*} [Field K] (w : Valuation K ℝ≥0) (a : w.valuationSubring) :
    IsLocalRing.residue _ a ≠ 0 ↔ w a = 1 := by
  rw [Ne, local_ring_iff_of_valuation_nnreal_lem]
  exact ⟨fun h => le_antisymm a.2 (not_lt.1 h), fun h => by rw [h]; exact lt_irrefl 1⟩

private lemma multiset_prod_eq_of_poly_lem {K : Type*} [Field K] [IsAlgClosed K] (A : ValuationSubring K)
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
  obtain ⟨aux_sym_10768, hs⟩ : ∃ aux_sym_10768 : Multiset A, aux_sym_10768.map (algebraMap A K) = p.roots := by
    refine ⟨p.roots.map lift, ?_⟩
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id p.roots]
    refine Multiset.map_congr rfl fun α hα => ?_
    simp only [Function.comp_apply, lift, dif_pos (hroots α hα), id]
    exact (hroots α hα).choose_spec
  refine ⟨aux_sym_10768, Polynomial.map_injective (algebraMap A K) (fun a b h => Subtype.ext h) ?_⟩
  calc q.map (algebraMap A K) = (p.roots.map fun a => X - C a).prod :=
        (prod_multiset_X_sub_C_of_monic_of_roots_card_eq pm IsAlgClosed.card_roots_eq_natDegree).symm
    _ = _ := by
        rw [← hs, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
        congr 1
        refine Multiset.map_congr rfl fun a _ => ?_
        simp

private lemma local_ring_eval_eq_zero_of_poly_lem {K : Type*} [Field K] [IsAlgClosed K] (A : ValuationSubring K)
    (q : A[X]) (hq : IsUnit q.leadingCoeff) (e : A) (he : IsLocalRing.residue A (q.eval e) = 0) :
    ∃ z, q.eval z = 0 ∧ IsLocalRing.residue A z = IsLocalRing.residue A e := by
  obtain ⟨u, hu⟩ := hq
  have hm : (C ((u⁻¹ : Aˣ) : A) * q).Monic :=
    monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu]; exact u.inv_mul)
  obtain ⟨s, hs⟩ := multiset_prod_eq_of_poly_lem A _ hm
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

variable {F Ω : Type} [Field F] [Field Ω] [Algebra aux_sym_7787 F] [Algebra aux_sym_7787 Ω] {g : ℕ} {s : aux_sym_3292}
  {v : Valuation F ℝ≥0} {w : Valuation Ω ℝ≥0} {ι : v.valuationSubring →+* IsLocalRing.ResidueField w.valuationSubring}
  {T : Fin g → F} {t : Fin g → Ω}

private structure AuxNs4599 (s : aux_sym_3292) (v : Valuation F ℝ≥0) (w : Valuation Ω ℝ≥0)
    (ι : v.valuationSubring →+* IsLocalRing.ResidueField w.valuationSubring) (T : Fin g → F) (t : Fin g → Ω) :
    Prop where
  alg_hom_fld : ∀ c, v (algebraMap aux_sym_7787 F c) = s.v c
  alg_hom_fld_33 : ∀ c, w (algebraMap aux_sym_7787 Ω c) = s.v c
  fld_1717 : ∀ i, v (T i) ≤ 1
  fld_941 : ∀ i, w (t i) ≤ 1
  res_const : ∀ c h h', ι ⟨algebraMap aux_sym_7787 F c, h⟩ = IsLocalRing.residue _ ⟨algebraMap aux_sym_7787 Ω c, h'⟩
  local_ring_fld : ∀ i h h', ι ⟨T i, h⟩ = IsLocalRing.residue _ ⟨t i, h'⟩
  zero_iff : ∀ x, ι x = 0 ↔ v x < 1
  aux_sym_3533 : AuxNs4021 s.v v T

private lemma aux_lem_477 (P : MvPolynomial (Fin g) aux_sym_7787) (hP : ∀ d, s.v (P.coeff d) ≤ 1) :
    ∃ P' : MvPolynomial (Fin g) s.v.valuationSubring, MvPolynomial.map s.v.valuationSubring.subtype P' = P := by
  classical
  refine ⟨∑ d ∈ P.support, MvPolynomial.monomial d ⟨P.coeff d, (Valuation.mem_valuationSubring_iff _ _).2 (hP d)⟩,
    ?_⟩
  rw [map_sum]
  conv_rhs => rw [P.as_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.map_monomial]
  rfl

private lemma AuxNs4599.aux_decl_440 (D : AuxNs4599 s v w ι T t) (P : MvPolynomial (Fin g) aux_sym_7787)
    (hP : ∀ d, s.v (P.coeff d) ≤ 1) :
    ∃ h h', ι ⟨MvPolynomial.aeval T P, h⟩ = IsLocalRing.residue _ ⟨MvPolynomial.aeval t P, h'⟩ := by
  obtain ⟨P', rfl⟩ := aux_lem_477 P hP
  let φv : s.v.valuationSubring →+* v.valuationSubring := (algebraMap aux_sym_7787 F).restrict _ _ fun c hc => by
    rw [Valuation.mem_valuationSubring_iff] at hc ⊢; rw [D.alg_hom_fld]; exact hc
  let h_step_39435 : s.v.valuationSubring →+* w.valuationSubring := (algebraMap aux_sym_7787 Ω).restrict _ _ fun c hc => by
    rw [Valuation.mem_valuationSubring_iff] at hc ⊢; rw [D.alg_hom_fld_33]; exact hc
  let aux_sym_10369 : Fin g → v.valuationSubring := fun i => ⟨T i, D.fld_1717 i⟩
  let aux_sym_8248 : Fin g → w.valuationSubring := fun i => ⟨t i, D.fld_941 i⟩
  have eT : ((MvPolynomial.eval₂ φv aux_sym_10369 P' : v.valuationSubring) : F) =
      MvPolynomial.aeval T (MvPolynomial.map s.v.valuationSubring.subtype P') := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    exact MvPolynomial.eval₂_comp_left v.valuationSubring.subtype φv aux_sym_10369 P'
  have aux_sym_4369 : ((MvPolynomial.eval₂ h_step_39435 aux_sym_8248 P' : w.valuationSubring) : Ω) =
      MvPolynomial.aeval t (MvPolynomial.map s.v.valuationSubring.subtype P') := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    exact MvPolynomial.eval₂_comp_left w.valuationSubring.subtype h_step_39435 aux_sym_8248 P'
  have aux_sym_6589 : MvPolynomial.aeval T (MvPolynomial.map s.v.valuationSubring.subtype P') ∈ v.valuationSubring :=
    eT ▸ (MvPolynomial.eval₂ φv aux_sym_10369 P').2
  have hw : MvPolynomial.aeval t (MvPolynomial.map s.v.valuationSubring.subtype P') ∈ w.valuationSubring :=
    aux_sym_4369 ▸ (MvPolynomial.eval₂ h_step_39435 aux_sym_8248 P').2
  refine ⟨aux_sym_6589, hw, ?_⟩
  have aux_sym_4640 : (⟨_, aux_sym_6589⟩ : v.valuationSubring) = MvPolynomial.eval₂ φv aux_sym_10369 P' := Subtype.ext eT.symm
  have kw : (⟨_, hw⟩ : w.valuationSubring) = MvPolynomial.eval₂ h_step_39435 aux_sym_8248 P' := Subtype.ext aux_sym_4369.symm
  rw [aux_sym_4640, kw, MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_comp_left]
  congr 1
  · exact RingHom.ext fun c => D.res_const c.1 _ _
  · funext i
    exact D.local_ring_fld i _ _

private lemma AuxNs4599.aux_sym_303 (D : AuxNs4599 s v w ι T t) (P : MvPolynomial (Fin g) aux_sym_7787)
    (hP : ∀ d, s.v (P.coeff d) ≤ 1) (h1 : v (MvPolynomial.aeval T P) = 1) :
    w (MvPolynomial.aeval t P) = 1 ∧
      ∃ h h', ι ⟨MvPolynomial.aeval T P, h⟩ = IsLocalRing.residue _ ⟨MvPolynomial.aeval t P, h'⟩ := by
  obtain ⟨h, h', e⟩ := D.aux_decl_440 P hP
  refine ⟨?_, h, h', e⟩
  have aux_sym_8036 : ι ⟨_, h⟩ ≠ 0 := fun h0 => (ne_of_lt ((D.zero_iff _).1 h0)) h1
  rw [e] at aux_sym_8036
  exact (aux_iff_lem_649 w _).1 aux_sym_8036

private lemma aux_sym_226 (hG : AuxNs4021 s.v v T) (P : MvPolynomial (Fin g) aux_sym_7787) (hP : P ≠ 0) :
    ∃ c : aux_sym_7787, c ≠ 0 ∧ (∀ d, s.v ((MvPolynomial.C c⁻¹ * P).coeff d) ≤ 1) ∧
      v (MvPolynomial.aeval T (MvPolynomial.C c⁻¹ * P)) = 1 := by
  classical
  obtain ⟨d₀, hd₀, hmax⟩ := Finset.exists_max_image P.support (fun d => s.v (P.coeff d))
    (MvPolynomial.support_nonempty.2 hP)
  have hc : P.coeff d₀ ≠ 0 := MvPolynomial.mem_support_iff.1 hd₀
  have aux_sym_9897 : s.v (P.coeff d₀) ≠ 0 := (Valuation.ne_zero_iff _).2 hc
  have aux_sym_8282 : ∀ d, s.v ((MvPolynomial.C (P.coeff d₀)⁻¹ * P).coeff d) ≤ 1 := by
    intro d
    rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀]
    by_cases hd : d ∈ P.support
    · rw [inv_mul_le_iff₀ (pos_iff_ne_zero.2 aux_sym_9897), mul_one]
      exact hmax d hd
    · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero, mul_zero]
      exact zero_le_one
  refine ⟨P.coeff d₀, hc, aux_sym_8282, ?_⟩
  rw [hG]
  refine le_antisymm (Finset.sup_le fun d _ => aux_sym_8282 d) ?_
  have h1 : (MvPolynomial.C (P.coeff d₀)⁻¹ * P).coeff d₀ = 1 := by
    rw [MvPolynomial.coeff_C_mul, inv_mul_cancel₀ hc]
  have hm : d₀ ∈ (MvPolynomial.C (P.coeff d₀)⁻¹ * P).support := by
    rw [MvPolynomial.mem_support_iff, h1]
    exact one_ne_zero
  calc (1 : ℝ≥0) = s.v ((MvPolynomial.C (P.coeff d₀)⁻¹ * P).coeff d₀) := by rw [h1, map_one]
    _ ≤ _ := Finset.le_sup (f := fun d => s.v ((MvPolynomial.C (P.coeff d₀)⁻¹ * P).coeff d)) hm

private lemma aux_le_lem_10105 (hG : AuxNs4021 s.v v T) (P : MvPolynomial (Fin g) aux_sym_7787) (hP : v (MvPolynomial.aeval T P) ≤ 1)
    (d) : s.v (P.coeff d) ≤ 1 := by
  classical
  by_cases hd : d ∈ P.support
  · rw [hG] at hP
    exact le_trans (Finset.le_sup (f := fun d => s.v (P.coeff d)) hd) hP
  · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero]
    exact zero_le_one

private lemma AuxNs4599.aux_sym_4111 (D : AuxNs4599 s v w ι T t) (p q : MvPolynomial (Fin g) aux_sym_7787) (hq : q ≠ 0) {x : F} {z : Ω}
    (hx : x * MvPolynomial.aeval T q = MvPolynomial.aeval T p) (hxv : v x ≤ 1)
    (hz : z * MvPolynomial.aeval t q = MvPolynomial.aeval t p) :
    w z ≤ 1 ∧ ∀ h h', ι ⟨x, h⟩ = IsLocalRing.residue _ ⟨z, h'⟩ := by
  obtain ⟨c, -, aux_sym_1386, hv1⟩ := aux_sym_226 D.aux_sym_3533 q hq
  have hx1 : x * MvPolynomial.aeval T (MvPolynomial.C c⁻¹ * q) =
      MvPolynomial.aeval T (MvPolynomial.C c⁻¹ * p) := by
    rw [map_mul, map_mul, MvPolynomial.aeval_C, ← hx]
    ring
  have aux_sym_10234 : z * MvPolynomial.aeval t (MvPolynomial.C c⁻¹ * q) =
      MvPolynomial.aeval t (MvPolynomial.C c⁻¹ * p) := by
    rw [map_mul, map_mul, MvPolynomial.aeval_C, ← hz]
    ring
  have hp1 : ∀ d, s.v ((MvPolynomial.C c⁻¹ * p).coeff d) ≤ 1 :=
    aux_le_lem_10105 D.aux_sym_3533 _ (by rw [← hx1, map_mul, hv1, mul_one]; exact hxv)
  obtain ⟨hw1, hqv, hqw, eq⟩ := D.aux_sym_303 _ aux_sym_1386 hv1
  obtain ⟨h_step_40064, h_step_38512, aux_sym_2⟩ := D.aux_decl_440 _ hp1
  have hzw : w z ≤ 1 := by
    have h := congrArg w aux_sym_10234
    rw [map_mul, hw1, mul_one] at h
    rw [h]
    exact (Valuation.mem_valuationSubring_iff _ _).1 h_step_38512
  refine ⟨hzw, fun h h' => ?_⟩
  have ev : (⟨x, h⟩ : v.valuationSubring) * ⟨_, hqv⟩ = ⟨_, h_step_40064⟩ := Subtype.ext hx1
  have aux_sym_8790 : (⟨z, h'⟩ : w.valuationSubring) * ⟨_, hqw⟩ = ⟨_, h_step_38512⟩ := Subtype.ext aux_sym_10234
  have aux_sym_8036 : IsLocalRing.residue _ (⟨_, hqw⟩ : w.valuationSubring) ≠ 0 := (aux_iff_lem_649 w _).2 hw1
  apply mul_right_cancel₀ aux_sym_8036
  calc ι ⟨x, h⟩ * IsLocalRing.residue _ ⟨_, hqw⟩ = ι (⟨x, h⟩ * ⟨_, hqv⟩) := by rw [map_mul ι, eq]
    _ = IsLocalRing.residue _ (⟨z, h'⟩ * ⟨_, hqw⟩) := by rw [ev, aux_sym_2, aux_sym_8790]
    _ = _ := map_mul _ _ _

end aux_sym_5167.aux_sym_6953.AuxNs4104.AuxNs792

namespace aux_sym_5167.aux_sym_6953.AuxNs4104
open Dual Polynomial AuxNs792
open scoped NNReal

public theorem aux_lem_11057 : auxDef_834 := by
  intro _ h_step_6700 aux_sym_8794 F _ _ s v g Ω _ _ _ w ι ⟨T, hch⟩ hw h_step_49950 h_step_47313
  have hT : ∀ i, v (T i) ≤ 1 := hch.frame.mem
  have hind : AlgebraicIndependent aux_sym_7787 T := hch.frame.basis.1
  have hvw : valuationAlgHomNnrealDef s v := (aux_sym_8794 F s v).1 hch.place
  choose t' ht' using fun i => IsLocalRing.residue_surjective (ι ⟨T i, hT i⟩)
  let t : Fin g → Ω := fun i => (t' i : Ω)
  have D : AuxNs4599 s v w ι T t :=
    { alg_hom_fld := hch.place.const
      alg_hom_fld_33 := hw.1
      fld_1717 := hT
      fld_941 := fun i => (t' i).2
      res_const := h_step_47313
      local_ring_fld := fun i _ _ => (ht' i).symm
      zero_iff := h_step_49950
      aux_sym_3533 := hch.aux_sym_3533 }
  have h_step_52496 : AlgebraicIndependent aux_sym_7787 t := by
    rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
    intro P hP0
    by_contra hP
    obtain ⟨c, -, aux_sym_8282, hv1⟩ := aux_sym_226 D.aux_sym_3533 P hP
    have h := (D.aux_sym_303 _ aux_sym_8282 hv1).1
    rw [map_mul, MvPolynomial.aeval_C, hP0, mul_zero, map_zero] at h
    exact zero_ne_one h
  have h_step_13983 := algebraicIndependent_iff_injective_aeval.1 hind
  have h_step_38620 := algebraicIndependent_iff_injective_aeval.1 h_step_52496
  set K := IntermediateField.adjoin aux_sym_7787 (Set.range T)
  let a₀ : K →ₐ[aux_sym_7787] Ω :=
    (IsFractionRing.liftAlgHom (K := FractionRing (MvPolynomial (Fin g) aux_sym_7787)) h_step_38620).comp hind.reprField
  have hK : ∀ k : K, v (k : F) ≤ 1 →
      w (a₀ k) ≤ 1 ∧ ∀ h h', ι ⟨(k : F), h⟩ = IsLocalRing.residue _ ⟨a₀ k, h'⟩ := by
    intro k hk
    obtain ⟨p, q, hq, hf⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin g) aux_sym_7787) (hind.reprField k)
    have aux_sym_2439 : q ≠ 0 := nonZeroDivisors.ne_zero hq
    have h_step_10240 : (k : F) = MvPolynomial.aeval T p / MvPolynomial.aeval T q := by
      have hk' : k = hind.aevalEquivField (hind.reprField k) := (hind.aevalEquivField.apply_symm_apply k).symm
      rw [hk', AlgebraicIndependent.aevalEquivField_apply_coe, ← hf, map_div₀]
      erw [IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap]
      rfl
    have h_step_36253 : a₀ k = MvPolynomial.aeval t p / MvPolynomial.aeval t q := by
      show IsFractionRing.liftAlgHom h_step_38620 (hind.reprField k) = _
      rw [← hf, map_div₀, IsFractionRing.liftAlgHom_apply, IsFractionRing.liftAlgHom_apply]
      erw [IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap]
      rfl
    refine D.aux_sym_4111 p q aux_sym_2439 ?_ hk ?_
    · rw [h_step_10240]
      exact div_mul_cancel₀ _ fun h => aux_sym_2439 (h_step_13983 (h.trans (map_zero _).symm))
    · rw [h_step_36253]
      exact div_mul_cancel₀ _ fun h => aux_sym_2439 (h_step_38620 (h.trans (map_zero _).symm))
  obtain ⟨y, hy⟩ := hch.etale
  obtain ⟨h_step_6147, h_step_53221, h_step_28478, -⟩ := id hy
  have hqm : (minpoly K y).Monic := minpoly.monic h_step_6147
  have h_step_22731 : (minpoly K y).map (algebraMap K F) ∈ Polynomial.lifts (algebraMap v.valuationSubring F) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    exact ⟨⟨_, (Valuation.mem_valuationSubring_iff _ _).2 (h_step_28478 n)⟩, rfl⟩
  obtain ⟨aux_sym_3147, h_step_290, -, h_step_35143⟩ := Polynomial.lifts_and_natDegree_eq_and_monic h_step_22731 (hqm.map _)
  have h_step_33460 : v y ≤ 1 := by
    have hint : IsIntegral v.valuationSubring y := ⟨aux_sym_3147, h_step_35143, by
      rw [← Polynomial.eval_map, h_step_290, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]⟩
    obtain ⟨aux_sym_10926, hyA⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
    rw [← hyA]
    exact aux_sym_10926.2
  let aux_sym_5721 : v.valuationSubring := ⟨y, h_step_33460⟩
  have h_step_401 : aux_sym_3147.eval aux_sym_5721 = 0 := by
    apply Subtype.ext
    change algebraMap v.valuationSubring F (aux_sym_3147.eval aux_sym_5721) = 0
    rw [← Polynomial.eval₂_hom, ← Polynomial.eval_map, h_step_290, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact minpoly.aeval K y
  have h_step_50404 : (minpoly K y).map (a₀ : K →+* Ω) ∈ Polynomial.lifts (algebraMap w.valuationSubring Ω) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    exact ⟨⟨_, (Valuation.mem_valuationSubring_iff _ _).2 (hK _ (h_step_28478 n)).1⟩, rfl⟩
  obtain ⟨aux_sym_7717, h_step_16276, -, h_step_3049⟩ := Polynomial.lifts_and_natDegree_eq_and_monic h_step_50404 (hqm.map _)
  obtain ⟨e, he⟩ := IsLocalRing.residue_surjective (ι aux_sym_5721)
  have h_step_36023 : aux_sym_7717.map (IsLocalRing.residue w.valuationSubring) = aux_sym_3147.map ι := by
    ext n
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    have h1 := congrArg (fun p => p.coeff n) h_step_16276
    have h2 := congrArg (fun p => p.coeff n) h_step_290
    simp only [Polynomial.coeff_map] at h1 h2
    have e1 : aux_sym_7717.coeff n = ⟨a₀ ((minpoly K y).coeff n),
        (Valuation.mem_valuationSubring_iff _ _).2 (hK _ (h_step_28478 n)).1⟩ := Subtype.ext h1
    have e2 : aux_sym_3147.coeff n = ⟨algebraMap K F ((minpoly K y).coeff n),
        (Valuation.mem_valuationSubring_iff _ _).2 (h_step_28478 n)⟩ := Subtype.ext h2
    rw [e1, e2]
    exact ((hK _ (h_step_28478 n)).2 _ _).symm
  have aux_sym_5102 : IsLocalRing.residue _ (aux_sym_7717.eval e) = 0 := by
    rw [← Polynomial.eval₂_hom, ← Polynomial.eval_map, h_step_36023, he, Polynomial.eval_map, Polynomial.eval₂_hom, h_step_401,
      map_zero]
  obtain ⟨z, h_step_18726, hzr⟩ :=
    local_ring_eval_eq_zero_of_poly_lem w.valuationSubring aux_sym_7717 (by rw [h_step_3049.leadingCoeff]; exact isUnit_one) e aux_sym_5102
  have h_step_23053 : (minpoly K y).eval₂ (a₀ : K →+* Ω) (z : Ω) = 0 := by
    rw [← Polynomial.eval_map, ← h_step_16276, Polynomial.eval_map]
    change aux_sym_7717.eval₂ (algebraMap w.valuationSubring Ω) (algebraMap w.valuationSubring Ω z) = 0
    rw [Polynomial.eval₂_hom, h_step_18726, map_zero]
  letI : Algebra K Ω := (a₀ : K →+* Ω).toAlgebra
  let pb := IntermediateField.adjoin.powerBasis h_step_6147
  have hgen : Polynomial.aeval (z : Ω) (minpoly K pb.gen) = 0 := by
    rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen, Polynomial.aeval_def]
    exact h_step_23053
  let aux_sym_8653 : F ≃ₐ[K] IntermediateField.adjoin K {y} :=
    IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq h_step_53221.symm)
  let aux_sym_6110 : F →ₐ[K] Ω := (pb.lift _ hgen).comp aux_sym_8653.toAlgHom
  have h_step_44602 : ∀ k : K, aux_sym_6110 (algebraMap K F k) = a₀ k := fun k => aux_sym_6110.commutes k
  have hby : aux_sym_6110 y = z := by
    have h : aux_sym_8653 y = pb.gen := by
      apply Subtype.ext
      simp [aux_sym_8653, pb]
    show pb.lift _ hgen (aux_sym_8653 y) = z
    rw [h, PowerBasis.lift_gen]
  let a : F →ₐ[aux_sym_7787] Ω :=
    { aux_sym_6110.toRingHom with
      commutes' := fun c => by
        show aux_sym_6110 (algebraMap aux_sym_7787 F c) = algebraMap aux_sym_7787 Ω c
        rw [IsScalarTower.algebraMap_apply aux_sym_7787 K F c, h_step_44602]
        exact a₀.commutes c }
  have haK : ∀ k : K, a (algebraMap K F k) = a₀ k := h_step_44602
  have hay : a y = z := hby
  have h_step_35653 : ∀ x ∈ Subring.closure (insert y {x ∈ Set.range (algebraMap K F) | v x ≤ 1}),
      ∃ (aux_sym_1878 : v.valuationSubring) (aux_sym_5634 : w.valuationSubring), (aux_sym_1878 : F) = x ∧ (aux_sym_5634 : Ω) = a x ∧
        ι aux_sym_1878 = IsLocalRing.residue _ aux_sym_5634 := by
    intro x hx
    induction hx using Subring.closure_induction with
    | mem x hx =>
      rcases hx with hxy | ⟨⟨k, rfl⟩, hk⟩
      · rw [hxy]
        exact ⟨aux_sym_5721, z, rfl, hay.symm, by rw [hzr, he]⟩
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
    obtain ⟨p, hp, d, hd, aux_sym_1538, hxd⟩ := h_step_6700 K F v y hy x hx
    obtain ⟨aux_sym_2167, aux_sym_9569, h_step_40064, h_step_38512, aux_sym_2⟩ := h_step_35653 p hp
    obtain ⟨aux_sym_3308, aux_sym_1254, h_step_37899, h_step_54001, aux_sym_7311⟩ := h_step_35653 d hd
    have aux_sym_8036 : ι aux_sym_3308 ≠ 0 := fun h0 => (ne_of_lt ((h_step_49950 _).1 h0)) (by rw [h_step_37899]; exact aux_sym_1538)
    rw [aux_sym_7311] at aux_sym_8036
    have h_step_40688 : w (aux_sym_1254 : Ω) = 1 := (aux_iff_lem_649 w _).1 aux_sym_8036
    have hax : a x * (aux_sym_1254 : Ω) = aux_sym_9569 := by rw [h_step_54001, h_step_38512, ← map_mul, hxd]
    have hwx : w (a x) ≤ 1 := by
      have h := congrArg w hax
      rw [map_mul, h_step_40688, mul_one] at h
      rw [h]
      exact aux_sym_9569.2
    refine ⟨hwx, fun h h' => ?_⟩
    have ev : (⟨x, h⟩ : v.valuationSubring) * aux_sym_3308 = aux_sym_2167 := Subtype.ext (by simp [h_step_37899, h_step_40064, hxd])
    have aux_sym_8790 : (⟨a x, h'⟩ : w.valuationSubring) * aux_sym_1254 = aux_sym_9569 := Subtype.ext (by simp [hax])
    apply mul_right_cancel₀ aux_sym_8036
    calc ι ⟨x, h⟩ * IsLocalRing.residue _ aux_sym_1254 = ι (⟨x, h⟩ * aux_sym_3308) := by rw [map_mul ι, aux_sym_7311]
      _ = IsLocalRing.residue _ (⟨a x, h'⟩ * aux_sym_1254) := by rw [ev, aux_sym_2, aux_sym_8790]
      _ = _ := map_mul _ _ _
  refine ⟨a, ?_, fun x h h' => (hF x h).2 h h'⟩
  refine Valuation.ext fun x => ?_
  change w (a x) = v x
  by_cases hx0 : x = 0
  · rw [hx0, map_zero, map_zero, map_zero]
  obtain ⟨c, hc⟩ := hvw.2 x
  have hvx : v x ≠ 0 := (Valuation.ne_zero_iff v).2 hx0
  have hc0 : c ≠ 0 := fun h => hvx (by rw [hc, h, map_zero])
  have hcF : algebraMap aux_sym_7787 F c ≠ 0 := (_root_.map_ne_zero _).2 hc0
  have aux_sym_9897 : s.v c ≠ 0 := (Valuation.ne_zero_iff _).2 hc0
  have hu1 : v (x / algebraMap aux_sym_7787 F c) = 1 := by rw [map_div₀, hc, D.alg_hom_fld, div_self aux_sym_9897]
  obtain ⟨hwu, hres⟩ := hF _ (le_of_eq hu1)
  have aux_sym_8036 : ι ⟨x / algebraMap aux_sym_7787 F c, (Valuation.mem_valuationSubring_iff _ _).2 (le_of_eq hu1)⟩ ≠ 0 := fun h0 => (ne_of_lt ((h_step_49950 _).1 h0)) hu1
  rw [hres _ hwu] at aux_sym_8036
  have h_step_51087 : w (a (x / algebraMap aux_sym_7787 F c)) = 1 := (aux_iff_lem_649 w _).1 aux_sym_8036
  calc w (a x) = w (a (x / algebraMap aux_sym_7787 F c * algebraMap aux_sym_7787 F c)) := by rw [div_mul_cancel₀ x hcF]
    _ = v x := by rw [map_mul, map_mul, h_step_51087, a.commutes, D.alg_hom_fld_33, one_mul,    ← hc]

end aux_sym_5167.aux_sym_6953.AuxNs4104
