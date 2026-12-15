module
public import Proofs.ArtinGalois.AbelianHeightsArtinGaloisEq

public section

noncomputable section

namespace Arithmetic2.AbelianHeights

variable {L' K : Type} [Field L'] [Field K] [Algebra L' K]

private theorem val_lt_lem_86 (O : ValuationSubring K) {x : K} (hx : x ≠ 0)
    (h : x⁻¹ ∉ O) : O.valuation x < 1 := by
  rw [← O.valuation_le_one_iff, map_inv₀, not_le] at h
  have hpos : 0 < O.valuation x := by
    rw [zero_lt_iff]
    exact (Valuation.ne_zero_iff _).2 hx
  exact (one_lt_inv₀ hpos).1 h


private theorem ArtinGaloisNs18.artin_galois_eq_lem_2 {F' : Type} [Field F']
    {A W : ValuationSubring F'} [IsDiscreteValuationRing A] (h : A ≤ W) (hW : W ≠ ⊤) :
    W = A := by
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨x, hxW, hxA⟩ := SetLike.exists_of_lt (lt_of_le_of_ne h (Ne.symm coeff_ne_zero_of_val_lem))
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
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := isUnit_iff_exists_inv.1 hu
    apply hxA
    have hv' : x⁻¹ * (v : F') = 1 := congrArg Subtype.val core_arithmetic_eq_lem_15176
    have : x = v := by
      field_simp at hv'
      exact hv'.symm
    rw [this]
    exact v.2
  have polynomial_rings_eq_lem_496 : (⟨y⁻¹, hb⟩ : A) ≠ 0 := fun e => inv_ne_zero hy0 (congrArg Subtype.val e)
  have h_integral_hyp_2 : (⟨x⁻¹, ha⟩ : A) ∈ (Ideal.span {(⟨y⁻¹, hb⟩ : A)}).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro P ⟨hPb, hP⟩
    have hP0 : P ≠ ⊥ := fun e => polynomial_rings_eq_lem_496 (by
      have := hPb (Ideal.mem_span_singleton_self _)
      rwa [e, Ideal.mem_bot] at this)
    rw [IsLocalRing.eq_maximalIdeal (hP.isMaximal hP0)]
    exact hamax
  obtain ⟨n, hn⟩ := h_integral_hyp_2
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hn
  have hc' : (c : F') * y⁻¹ = x⁻¹ ^ n := congrArg Subtype.val hc
  have hy : y = c * x ^ n := by
    rw [inv_pow] at hc'
    field_simp at hc'
    linear_combination (exp := 1) -hc'
  rw [hy]
  exact W.mul_mem _ _ (h c.2) (W.pow_mem hxW n)


private theorem artin_galois_prop_of_val_lem_32 (O : ValuationSubring K) {x : K} (hx : x ≠ 0)
    (h : O.valuation x < 1) : x⁻¹ ∉ O := by
  rw [← O.valuation_le_one_iff, map_inv₀, not_le]
  have hpos : 0 < O.valuation x := by
    rw [zero_lt_iff]
    exact (Valuation.ne_zero_iff _).2 hx
  exact (one_lt_inv₀ hpos).2 h

open Polynomial IntermediateField in
private theorem artin_galois_mem_of_coeff_lem_16 (F M : IntermediateField L' K)
    (O : ValuationSubring K) (h_le_hyp_9956 : F ≤ M) [FiniteDimensional F (extendScalars h_le_hyp_9956)]
    (z : extendScalars h_le_hyp_9956) (hI : ∀ i, ((minpoly F z).coeff i : K) ∈ O) (hz : (z : K) ∈ O) :
    ((Algebra.norm F z : F) : K) ∈ O ∧
      ((z : K)⁻¹ ∉ O → ((Algebra.norm F z : F) : K)⁻¹ ∉ O) := by
  have hint : IsIntegral F z := .of_finite F z
  set g := minpoly F z with h_step_hyp_50890
  have hN : Algebra.norm F z = ((-1) ^ g.natDegree * g.coeff 0) ^
      Module.finrank F⟮z⟯ (extendScalars h_le_hyp_9956) := by
    rw [Algebra.norm_eq_norm_adjoin, ← adjoin.powerBasis_gen hint,
      Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, adjoin.powerBasis_gen,
      minpoly_gen, adjoin.powerBasis_dim]
  set k := Module.finrank F⟮z⟯ (extendScalars h_le_hyp_9956) with h_step_hyp_5224
  have hcoe : ((Algebra.norm F z : F) : K) = ((-1) ^ g.natDegree * (g.coeff 0 : K)) ^ k := by
    rw [hN]
    push_cast
    rfl
  have hm1 : (-1 : K) ^ g.natDegree ∈ O := pow_mem (neg_mem (one_mem O)) _
  refine ⟨?_, fun hz' => ?_⟩
  · rw [hcoe]
    exact pow_mem (O.mul_mem _ _ hm1 (hI 0)) k
  have h_step_hyp_21172 : (z : K) ≠ 0 := fun h => hz' (by rw [h, inv_zero]; exact O.zero_mem)
  have h_step_hyp_30824 := val_lt_lem_86 O h_step_hyp_21172 hz'
  have hg : aeval (z : K) g = 0 := by
    have h2 := congrArg (IntermediateField.val (extendScalars h_le_hyp_9956)) (minpoly.aeval F z)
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
  have abs_sum_le_lem_246 : O.valuation (g.coeff 0 : K) < 1 := by
    rw [hg0, Valuation.map_neg, map_mul]
    calc _ ≤ 1 * O.valuation (z : K) := mul_le_mul' ((O.valuation_le_one_iff _).2 hq) le_rfl
      _ < 1 := by rwa [one_mul]
  have hk : k ≠ 0 := Module.finrank_pos.ne'
  have h_log_hyp_186 : z ≠ 0 := fun h => h_step_hyp_21172 (by rw [h]; rfl)
  have : Module.Free F (extendScalars h_le_hyp_9956) := Module.Free.of_divisionRing _ _
  have val_fld_4070 : ((Algebra.norm F z : F) : K) ≠ 0 := fun h =>
    (Algebra.norm_ne_zero_iff.2 h_log_hyp_186) (Subtype.val_injective (h.trans rfl))
  refine artin_galois_prop_of_val_lem_32 O val_fld_4070 ?_
  rw [hcoe, map_pow, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul]
  exact pow_lt_one₀ zero_le abs_sum_le_lem_246 hk


open IntermediateField in
private theorem coeff_mem_lem_166 (hU : ArtinGaloisStruct186)
    (F M : IntermediateField L' K) (O : ValuationSubring K) (h_le_hyp_9956 : F ≤ M)
    [IsDiscreteValuationRing (O.comap (algebraMap F K))]
    (h_step_hyp_30418 : HenselianLocalRing (O.comap (algebraMap F K)))
    [FiniteDimensional F (extendScalars h_le_hyp_9956)] (z : extendScalars h_le_hyp_9956) (hz : (z : K) ∈ O)
    (i : ℕ) :
    ((minpoly F z).coeff i : K) ∈ O := by
  set A := O.comap (algebraMap F K) with h_step_hyp_60346
  let : Algebra A (extendScalars h_le_hyp_9956) :=
    ((algebraMap F (extendScalars h_le_hyp_9956)).comp (algebraMap A F)).toAlgebra
  have : IsScalarTower A F (extendScalars h_le_hyp_9956) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  set W₁ := O.comap (algebraMap (extendScalars h_le_hyp_9956) K) with hW₁
  have h_step_hyp_754 : W₁.comap (algebraMap F (extendScalars h_le_hyp_9956)) = A := by
    ext x
    rfl
  have hzi : IsIntegral A z := by
    by_contra hni
    have h_le_hyp_2146 : IsIntegrallyClosedIn (integralClosure A (extendScalars h_le_hyp_9956)).toSubring
        (extendScalars h_le_hyp_9956) :=
      inferInstanceAs (IsIntegrallyClosedIn (integralClosure A (extendScalars h_le_hyp_9956)) _)
    obtain ⟨V, h_subset_hyp_124, hzV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
      (R := (integralClosure A (extendScalars h_le_hyp_9956)).toSubring) (x := z) hni
    have h_step_hyp_1986 : A ≤ V.comap (algebraMap F (extendScalars h_le_hyp_9956)) := fun a ha =>
      h_subset_hyp_124 (isIntegral_algebraMap (x := (⟨a, ha⟩ : A)))
    have h_step_hyp_13262 : V.comap (algebraMap F (extendScalars h_le_hyp_9956)) ≠ ⊤ := by
      intro htop
      apply hzV
      have h_step_hyp_47076 : ∀ x : F, algebraMap F (extendScalars h_le_hyp_9956) x ∈ V := fun x => by
        have : x ∈ V.comap (algebraMap F (extendScalars h_le_hyp_9956)) := htop ▸ trivial
        exact this
      let φ : F →+* V := (algebraMap F (extendScalars h_le_hyp_9956)).codRestrict V.toSubring h_step_hyp_47076
      have hint : IsIntegral F z := .of_finite F z
      have h_mem_hyp_1980 : IsIntegral V z := by
        refine ⟨(minpoly F z).map φ, (minpoly.monic hint).map φ, ?_⟩
        rw [Polynomial.eval₂_map]
        exact minpoly.aeval F z
      obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V)
        (K := extendScalars h_le_hyp_9956)).1 h_mem_hyp_1980
      rw [← hy]
      exact y.2
    have h_le_hyp_4984 := ArtinGaloisNs18.artin_galois_eq_lem_2 h_step_hyp_1986 h_step_hyp_13262
    have halg : Algebra.IsAlgebraic F (extendScalars h_le_hyp_9956) := Algebra.IsAlgebraic.of_finite _ _
    have h_step_hyp_56762 : HenselianLocalRing (W₁.comap (algebraMap F (extendScalars h_le_hyp_9956))) := by
      rw [h_step_hyp_754]
      exact h_step_hyp_30418
    have hWV := hU F (extendScalars h_le_hyp_9956) halg W₁ V h_step_hyp_56762 (h_step_hyp_754.trans h_le_hyp_4984.symm)
    apply hzV
    rw [← hWV]
    exact hz
  have artin_galois_exists_of_submodule_matrix_lem := minpoly.isIntegrallyClosed_eq_field_fractions' F hzi
  rw [artin_galois_exists_of_submodule_matrix_lem, Polynomial.coeff_map]
  exact ((minpoly A z).coeff i).2


theorem coeff_mem_lem_126 : IsArtinGaloisEqPred1842 := by
  unfold IsArtinGaloisEqPred1842 IsArtinGaloisIffPred88
  intro hU L' K _ _ _ F M O h_le_hyp_9956 h_step_hyp_16378 h_step_hyp_30418 hfd z
  have hI : ∀ w : IntermediateField.extendScalars h_le_hyp_9956, (w : K) ∈ O →
      ∀ i, ((minpoly F w).coeff i : K) ∈ O := fun w hw i =>
    coeff_mem_lem_166 hU F M O h_le_hyp_9956 h_step_hyp_30418 w hw i
  constructor
  · intro hz
    exact (artin_galois_mem_of_coeff_lem_16 F M O h_le_hyp_9956 z (hI z hz) hz).1
  · intro hN
    by_contra hz
    have h_step_hyp_21172 : z ≠ 0 := fun e => hz (by rw [e]; exact O.zero_mem)
    have hw : ((z⁻¹ : IntermediateField.extendScalars h_le_hyp_9956) : K) ∈ O := by
      rw [IntermediateField.coe_inv]
      exact (O.mem_or_inv_mem _).resolve_left hz
    have hw' : ((z⁻¹ : IntermediateField.extendScalars h_le_hyp_9956) : K)⁻¹ ∉ O := by
      rw [IntermediateField.coe_inv, inv_inv]
      exact hz
    have h2 := (artin_galois_mem_of_coeff_lem_16 F M O h_le_hyp_9956 z⁻¹ (hI _ hw) hw).2 hw'
    apply h2
    have h_step_hyp_8998 : Algebra.norm F z⁻¹ = (Algebra.norm F z)⁻¹ := by
      have : Algebra.norm F z⁻¹ * Algebra.norm F z = 1 := by
        rw [← map_mul, inv_mul_cancel₀ h_step_hyp_21172, map_one]
      exact eq_inv_of_mul_eq_one_left this
    rw [h_step_hyp_8998, IntermediateField.coe_inv, inv_inv]
    exact hN


end Arithmetic2.AbelianHeights
