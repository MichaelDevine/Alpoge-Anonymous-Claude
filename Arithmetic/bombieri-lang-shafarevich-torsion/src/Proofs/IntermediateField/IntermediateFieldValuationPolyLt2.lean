module
public import Proofs.IntermediateField.IntermediateFieldValuationDerivationEq2

public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

variable {L' K : Type} [Field L'] [Field K] [Algebra L' K]

private theorem aux_lt_lem_373 (O : ValuationSubring K) {x : K} (hx : x ≠ 0)
    (h : x⁻¹ ∉ O) : O.valuation x < 1 := by
  rw [← O.valuation_le_one_iff, map_inv₀, not_le] at h
  have hpos : 0 < O.valuation x := by
    rw [zero_lt_iff]
    exact (Valuation.ne_zero_iff _).2 hx
  exact (one_lt_inv₀ hpos).1 h


private theorem IntermediateFieldValuationNs.aux_eq_lem_10 {F' : Type} [Field F']
    {A W : ValuationSubring F'} [IsDiscreteValuationRing A] (h : A ≤ W) (hW : W ≠ ⊤) :
    W = A := by
  by_contra aux_sym_8036
  obtain ⟨x, hxW, hxA⟩ := SetLike.exists_of_lt (lt_of_le_of_ne h (Ne.symm aux_sym_8036))
  apply hW
  rw [eq_top_iff]
  intro y _
  by_cases hyA : y ∈ A
  · exact h hyA
  have hx0 : x ≠ 0 := fun e => hxA (e ▸ A.zero_mem)
  have hy0 : y ≠ 0 := fun e => hyA (e ▸ A.zero_mem)
  have ha : x⁻¹ ∈ A := (A.mem_or_inv_mem x).resolve_left hxA
  have hb : y⁻¹ ∈ A := (A.mem_or_inv_mem y).resolve_left hyA
  have hamax : (⟨x⁻¹, ha⟩ : A) ∈ IsLocalRing.maximalIdeal A := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    obtain ⟨v, aux_sym_6589⟩ := isUnit_iff_exists_inv.1 hu
    apply hxA
    have hv' : x⁻¹ * (v : F') = 1 := congrArg Subtype.val aux_sym_6589
    have : x = v := by
      field_simp at hv'
      exact hv'.symm
    rw [this]
    exact v.2
  have aux_sym_989 : (⟨y⁻¹, hb⟩ : A) ≠ 0 := fun e => inv_ne_zero hy0 (congrArg Subtype.val e)
  have h_step_3470 : (⟨x⁻¹, ha⟩ : A) ∈ (Ideal.span {(⟨y⁻¹, hb⟩ : A)}).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro P ⟨hPb, hP⟩
    have hP0 : P ≠ ⊥ := fun e => aux_sym_989 (by
      have := hPb (Ideal.mem_span_singleton_self _)
      rwa [e, Ideal.mem_bot] at this)
    rw [IsLocalRing.eq_maximalIdeal (hP.isMaximal hP0)]
    exact hamax
  obtain ⟨n, hn⟩ := h_step_3470
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hn
  have hc' : (c : F') * y⁻¹ = x⁻¹ ^ n := congrArg Subtype.val hc
  have hy : y = c * x ^ n := by
    rw [inv_pow] at hc'
    field_simp at hc'
    linear_combination (exp := 1) -hc'
  rw [hy]
  exact W.mul_mem _ _ (h c.2) (W.pow_mem hxW n)


private theorem aux_lem_20216 (O : ValuationSubring K) {x : K} (hx : x ≠ 0)
    (h : O.valuation x < 1) : x⁻¹ ∉ O := by
  rw [← O.valuation_le_one_iff, map_inv₀, not_le]
  have hpos : 0 < O.valuation x := by
    rw [zero_lt_iff]
    exact (Valuation.ne_zero_iff _).2 hx
  exact (one_lt_inv₀ hpos).2 h

open Polynomial IntermediateField in
private theorem norm_mem_of_intermediate_field_coeff_lem (F M : IntermediateField L' K)
    (O : ValuationSubring K) (h_step_35481 : F ≤ M) [FiniteDimensional F (extendScalars h_step_35481)]
    (z : extendScalars h_step_35481) (hI : ∀ i, ((minpoly F z).coeff i : K) ∈ O) (hz : (z : K) ∈ O) :
    ((Algebra.norm F z : F) : K) ∈ O ∧
      ((z : K)⁻¹ ∉ O → ((Algebra.norm F z : F) : K)⁻¹ ∉ O) := by
  have hint : IsIntegral F z := .of_finite F z
  set g := minpoly F z with h_step_45057
  have hN : Algebra.norm F z = ((-1) ^ g.natDegree * g.coeff 0) ^
      Module.finrank F⟮z⟯ (extendScalars h_step_35481) := by
    rw [Algebra.norm_eq_norm_adjoin, ← adjoin.powerBasis_gen hint,
      Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, adjoin.powerBasis_gen,
      minpoly_gen, adjoin.powerBasis_dim]
  set k := Module.finrank F⟮z⟯ (extendScalars h_step_35481) with h_step_4589
  have hcoe : ((Algebra.norm F z : F) : K) = ((-1) ^ g.natDegree * (g.coeff 0 : K)) ^ k := by
    rw [hN]
    push_cast
    rfl
  have hm1 : (-1 : K) ^ g.natDegree ∈ O := pow_mem (neg_mem (one_mem O)) _
  refine ⟨?_, fun hz' => ?_⟩
  · rw [hcoe]
    exact pow_mem (O.mul_mem _ _ hm1 (hI 0)) k
  have h_step_18726 : (z : K) ≠ 0 := fun h => hz' (by rw [h, inv_zero]; exact O.zero_mem)
  have h_step_27208 := aux_lt_lem_373 O h_step_18726 hz'
  have hg : aeval (z : K) g = 0 := by
    have h2 := congrArg (IntermediateField.val (extendScalars h_step_35481)) (minpoly.aeval F z)
    rwa [← Polynomial.aeval_algHom_apply, map_zero] at h2
  have hq : aeval (z : K) g.divX ∈ O := by
    rw [aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact O.mul_mem _ _ (by rw [coeff_divX]; exact hI (i + 1)) (pow_mem hz i)
  have hg0 : (g.coeff 0 : K) = -(aeval (z : K) g.divX * z) := by
    have h3 := congrArg (aeval (z : K)) (divX_mul_X_add g)
    rw [map_add, map_mul, aeval_X, aeval_C, hg] at h3
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact h3
  have aux_sym_10642 : O.valuation (g.coeff 0 : K) < 1 := by
    rw [hg0, Valuation.map_neg, map_mul]
    calc _ ≤ 1 * O.valuation (z : K) := mul_le_mul' ((O.valuation_le_one_iff _).2 hq) le_rfl
      _ < 1 := by rwa [one_mul]
  have hk : k ≠ 0 := Module.finrank_pos.ne'
  have h_step_19906 : z ≠ 0 := fun h => h_step_18726 (by rw [h]; rfl)
  have : Module.Free F (extendScalars h_step_35481) := Module.Free.of_divisionRing _ _
  have aux_sym_6804 : ((Algebra.norm F z : F) : K) ≠ 0 := fun h =>
    (Algebra.norm_ne_zero_iff.2 h_step_19906) (Subtype.val_injective (h.trans rfl))
  refine aux_lem_20216 O aux_sym_6804 ?_
  rw [hcoe, map_pow, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul]
  exact pow_lt_one₀ zero_le aux_sym_10642 hk


open IntermediateField in
private theorem coeff_lem_48 (hU : algHomComapDef_3)
    (F M : IntermediateField L' K) (O : ValuationSubring K) (h_step_35481 : F ≤ M)
    [IsDiscreteValuationRing (O.comap (algebraMap F K))]
    (h_step_26846 : HenselianLocalRing (O.comap (algebraMap F K)))
    [FiniteDimensional F (extendScalars h_step_35481)] (z : extendScalars h_step_35481) (hz : (z : K) ∈ O)
    (i : ℕ) :
    ((minpoly F z).coeff i : K) ∈ O := by
  set A := O.comap (algebraMap F K) with h_step_53407
  let : Algebra A (extendScalars h_step_35481) :=
    ((algebraMap F (extendScalars h_step_35481)).comp (algebraMap A F)).toAlgebra
  have : IsScalarTower A F (extendScalars h_step_35481) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  set W₁ := O.comap (algebraMap (extendScalars h_step_35481) K) with hW₁
  have h_step_626 : W₁.comap (algebraMap F (extendScalars h_step_35481)) = A := by
    ext x
    rfl
  have hzi : IsIntegral A z := by
    by_contra hni
    have h_step_7875 : IsIntegrallyClosedIn (integralClosure A (extendScalars h_step_35481)).toSubring
        (extendScalars h_step_35481) :=
      inferInstanceAs (IsIntegrallyClosedIn (integralClosure A (extendScalars h_step_35481)) _)
    obtain ⟨V, h_step_23143, hzV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
      (R := (integralClosure A (extendScalars h_step_35481)).toSubring) (x := z) hni
    have h_step_1720 : A ≤ V.comap (algebraMap F (extendScalars h_step_35481)) := fun a ha =>
      h_step_23143 (isIntegral_algebraMap (x := (⟨a, ha⟩ : A)))
    have h_step_11698 : V.comap (algebraMap F (extendScalars h_step_35481)) ≠ ⊤ := by
      intro htop
      apply hzV
      have h_step_41594 : ∀ x : F, algebraMap F (extendScalars h_step_35481) x ∈ V := fun x => by
        have : x ∈ V.comap (algebraMap F (extendScalars h_step_35481)) := htop ▸ trivial
        exact this
      let φ : F →+* V := (algebraMap F (extendScalars h_step_35481)).codRestrict V.toSubring h_step_41594
      have hint : IsIntegral F z := .of_finite F z
      have h_step_25410 : IsIntegral V z := by
        refine ⟨(minpoly F z).map φ, (minpoly.monic hint).map φ, ?_⟩
        rw [Polynomial.eval₂_map]
        exact minpoly.aeval F z
      obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V)
        (K := extendScalars h_step_35481)).1 h_step_25410
      rw [← hy]
      exact y.2
    have h_step_17920 := IntermediateFieldValuationNs.aux_eq_lem_10 h_step_1720 h_step_11698
    have halg : Algebra.IsAlgebraic F (extendScalars h_step_35481) := Algebra.IsAlgebraic.of_finite _ _
    have h_step_50251 : HenselianLocalRing (W₁.comap (algebraMap F (extendScalars h_step_35481))) := by
      rw [h_step_626]
      exact h_step_26846
    have hWV := hU F (extendScalars h_step_35481) halg W₁ V h_step_50251 (h_step_626.trans h_step_17920.symm)
    apply hzV
    rw [← hWV]
    exact hz
  have aux_sym_2099 := minpoly.isIntegrallyClosed_eq_field_fractions' F hzi
  rw [aux_sym_2099, Polynomial.coeff_map]
  exact ((minpoly A z).coeff i).2


theorem aux_lem_19759 : auxDef_11690 := by
  unfold auxDef_11690 intermediateFieldAlgHomNormDef
  intro hU L' K _ _ _ F M O h_step_35481 h_step_14422 h_step_26846 hfd z
  have hI : ∀ w : IntermediateField.extendScalars h_step_35481, (w : K) ∈ O →
      ∀ i, ((minpoly F w).coeff i : K) ∈ O := fun w hw i =>
    coeff_lem_48 hU F M O h_step_35481 h_step_26846 w hw i
  constructor
  · intro hz
    exact (norm_mem_of_intermediate_field_coeff_lem F M O h_step_35481 z (hI z hz) hz).1
  · intro hN
    by_contra hz
    have h_step_18726 : z ≠ 0 := fun e => hz (by rw [e]; exact O.zero_mem)
    have hw : ((z⁻¹ : IntermediateField.extendScalars h_step_35481) : K) ∈ O := by
      rw [IntermediateField.coe_inv]
      exact (O.mem_or_inv_mem _).resolve_left hz
    have hw' : ((z⁻¹ : IntermediateField.extendScalars h_step_35481) : K)⁻¹ ∉ O := by
      rw [IntermediateField.coe_inv, inv_inv]
      exact hz
    have h2 := (norm_mem_of_intermediate_field_coeff_lem F M O h_step_35481 z⁻¹ (hI _ hw) hw).2 hw'
    apply h2
    have h_step_7920 : Algebra.norm F z⁻¹ = (Algebra.norm F z)⁻¹ := by
      have : Algebra.norm F z⁻¹ * Algebra.norm F z = 1 := by
        rw [← map_mul, inv_mul_cancel₀ h_step_18726, map_one]
      exact eq_inv_of_mul_eq_one_left this
    rw [h_step_7920, IntermediateField.coe_inv, inv_inv]
    exact hN


end aux_sym_5167.aux_sym_6953
