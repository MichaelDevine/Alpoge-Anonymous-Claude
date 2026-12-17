module
public import Proofs.IntermediateField.IntermediateFieldValuationDerivation21

@[expose] public section

namespace aux_sym_5167.V.AuxNs5957

open MvPolynomial IsLocalRing

section Fractions

variable {K : Type} [Field K] [CharZero K] {κ : IntermediateField ℚ K} {s : ℕ} (T : Fin s → K) {q : MvPolynomial (Fin s) κ}

def mvpolyAlgHomSubalgebraDef_2 (hq : Prime q) : Subalgebra ℚ K where
  carrier := {x | ∃ a b : MvPolynomial (Fin s) κ, ¬ q ∣ b ∧ aeval T b ≠ 0 ∧ x * aeval T b = aeval T a}
  mul_mem' := by
    rintro x y ⟨a, b, hb, aux_sym_989, hx⟩ ⟨c, d, hd, aux_sym_6653, hy⟩
    refine ⟨a * c, b * d, fun h => (hq.dvd_or_dvd h).elim hb hd, by rw [map_mul]; exact mul_ne_zero aux_sym_989 aux_sym_6653, ?_⟩
    simp only [map_mul]
    rw [← hx, ← hy]
    ring
  add_mem' := by
    rintro x y ⟨a, b, hb, aux_sym_989, hx⟩ ⟨c, d, hd, aux_sym_6653, hy⟩
    refine ⟨a * d + b * c, b * d, fun h => (hq.dvd_or_dvd h).elim hb hd, by rw [map_mul]; exact mul_ne_zero aux_sym_989 aux_sym_6653, ?_⟩
    simp only [map_mul, map_add]
    rw [← hx, ← hy]
    ring
  algebraMap_mem' r := ⟨C (algebraMap ℚ κ r), 1, hq.not_dvd_one, by simp, by
    rw [map_one, mul_one, aeval_C, IsScalarTower.algebraMap_apply ℚ κ K]⟩

theorem mvpoly_aeval_iff_of_prime_lem (hq : Prime q) {x : K} :
    x ∈ mvpolyAlgHomSubalgebraDef_2 T hq ↔ ∃ a b : MvPolynomial (Fin s) κ, ¬ q ∣ b ∧ aeval T b ≠ 0 ∧ x * aeval T b = aeval T a :=
  Iff.rfl

noncomputable def aux_sym_636 (hq : Prime q) : MvPolynomial (Fin s) κ →+* mvpolyAlgHomSubalgebraDef_2 T hq :=
  (aeval T : MvPolynomial (Fin s) κ →ₐ[κ] K).toRingHom.codRestrict (mvpolyAlgHomSubalgebraDef_2 T hq) fun p =>
    ⟨p, 1, hq.not_dvd_one, by simp, by simp⟩

noncomputable instance (hq : Prime q) : Algebra (MvPolynomial (Fin s) κ) (mvpolyAlgHomSubalgebraDef_2 T hq) := (aux_sym_636 T hq).toAlgebra

theorem mvpoly_ideal_ne_of_prime_lem_2 (hT : Function.Injective (aeval T : MvPolynomial (Fin s) κ →ₐ[κ] K)) (hq : Prime q) :
    IsDiscreteValuationRing (mvpolyAlgHomSubalgebraDef_2 T hq) ∧ ∀ I : Ideal (mvpolyAlgHomSubalgebraDef_2 T hq), I.IsPrime → I ≠ ⊥ →
      algebraMap (MvPolynomial (Fin s) κ) (mvpolyAlgHomSubalgebraDef_2 T hq) q ∈ I := by
  have : (Ideal.span {q}).IsPrime := (Ideal.span_singleton_prime hq.ne_zero).2 hq
  have : IsLocalization.AtPrime (mvpolyAlgHomSubalgebraDef_2 T hq) (Ideal.span {q}) := by
    refine ⟨fun b => ?_, fun z => ?_, fun {x y} h => ?_⟩
    · have hb : ¬ q ∣ (b : MvPolynomial (Fin s) κ) := fun h => b.2 (Ideal.mem_span_singleton.2 h)
      have aux_sym_989 : aeval T (b : MvPolynomial (Fin s) κ) ≠ 0 := fun h =>
        hb (by rw [hT (h.trans (map_zero _).symm)]; exact dvd_zero q)
      exact isUnit_iff_exists_inv.2 ⟨⟨(aeval T (b : MvPolynomial (Fin s) κ))⁻¹, 1, b, hb, aux_sym_989, by
        rw [map_one, inv_mul_cancel₀ aux_sym_989]⟩, Subtype.ext (mul_inv_cancel₀ aux_sym_989)⟩
    · obtain ⟨a, b, hb, -, h⟩ := (mvpoly_aeval_iff_of_prime_lem T hq).1 z.2
      exact ⟨(a, ⟨b, fun hm => hb (Ideal.mem_span_singleton.1 hm)⟩), Subtype.ext h⟩
    · exact ⟨1, by rw [hT (congrArg Subtype.val h)]⟩
  have : IsLocalRing (mvpolyAlgHomSubalgebraDef_2 T hq) := IsLocalization.AtPrime.isLocalRing (mvpolyAlgHomSubalgebraDef_2 T hq) (Ideal.span {q})
  have : IsNoetherianRing (mvpolyAlgHomSubalgebraDef_2 T hq) :=
    IsLocalization.isNoetherianRing (Ideal.span {q}).primeCompl _ inferInstance
  have hmax : maximalIdeal (mvpolyAlgHomSubalgebraDef_2 T hq) = Ideal.span {algebraMap (MvPolynomial (Fin s) κ) (mvpolyAlgHomSubalgebraDef_2 T hq) q} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (Ideal.span {q}) (mvpolyAlgHomSubalgebraDef_2 T hq), Ideal.map_span,
      Set.image_singleton]
  have aux_sym_6672 : ¬ IsField (mvpolyAlgHomSubalgebraDef_2 T hq) := fun h => by
    have h0 := isField_iff_maximalIdeal_eq.1 h
    rw [hmax, Ideal.span_singleton_eq_bot] at h0
    exact hq.ne_zero (hT ((congrArg Subtype.val h0).trans (map_zero (aeval T)).symm))
  have : IsDiscreteValuationRing (mvpolyAlgHomSubalgebraDef_2 T hq) :=
    ((IsDiscreteValuationRing.TFAE (mvpolyAlgHomSubalgebraDef_2 T hq) aux_sym_6672).out 1 5).2
      (⟨⟨_, hmax⟩⟩ : (maximalIdeal (mvpolyAlgHomSubalgebraDef_2 T hq)).IsPrincipal)
  refine ⟨inferInstance, fun I hI hI0 => ?_⟩
  rw [IsLocalRing.eq_maximalIdeal (hI.isMaximal hI0), hmax]
  exact Ideal.mem_span_singleton_self _

theorem aeval_mem_lem_8 (p : MvPolynomial (Fin s) κ) : aeval T p ∈ IntermediateField.adjoin κ (Set.range T) :=
  IntermediateField.algebra_adjoin_le_adjoin κ _
    (by rw [Algebra.adjoin_range_eq_range_aeval]; exact AlgHom.mem_range_self _ p)

theorem intermediate_field_mem_of_prime_lem (hq : Prime q) {x : K} (hx : x ∈ mvpolyAlgHomSubalgebraDef_2 T hq) :
    x ∈ IntermediateField.adjoin κ (Set.range T) := by
  obtain ⟨a, b, -, aux_sym_989, h⟩ := (mvpoly_aeval_iff_of_prime_lem T hq).1 hx
  rw [eq_div_of_mul_eq aux_sym_989 h]
  exact div_mem (aeval_mem_lem_8 T a) (aeval_mem_lem_8 T b)

noncomputable instance (hq : Prime q) : Algebra (mvpolyAlgHomSubalgebraDef_2 T hq) (IntermediateField.adjoin κ (Set.range T)) :=
  RingHom.toAlgebra
    { toFun := fun x => ⟨x, intermediate_field_mem_of_prime_lem T hq x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

instance (hq : Prime q) : IsScalarTower (mvpolyAlgHomSubalgebraDef_2 T hq) (IntermediateField.adjoin κ (Set.range T)) K :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem intermediate_field_of_prime_lem (hq : Prime q) :
    IsFractionRing (mvpolyAlgHomSubalgebraDef_2 T hq) (IntermediateField.adjoin κ (Set.range T)) := by
  refine ⟨fun y => ?_, fun z => ?_, fun {x y} h => ⟨1, by
    have hxy : (x : K) = y := congrArg ((↑) : IntermediateField.adjoin κ (Set.range T) → K) h
    rw [Subtype.ext hxy]⟩⟩
  · refine IsUnit.mk0 _ fun h => nonZeroDivisors.coe_ne_zero y ?_
    have hy : ((y : mvpolyAlgHomSubalgebraDef_2 T hq) : K) = 0 := congrArg ((↑) : IntermediateField.adjoin κ (Set.range T) → K) h
    exact Subtype.ext hy
  · obtain ⟨r, hr, t, ht, hz⟩ := IntermediateField.mem_adjoin_iff_div.1 z.2
    rw [Algebra.adjoin_range_eq_range_aeval] at hr ht
    obtain ⟨a, rfl⟩ := (AlgHom.mem_range _).1 hr
    obtain ⟨b, rfl⟩ := (AlgHom.mem_range _).1 ht
    by_cases aux_sym_989 : aeval T b = 0
    · refine ⟨(0, 1), Subtype.ext ?_⟩
      simp [hz, aux_sym_989]
    · refine ⟨(aux_sym_636 T hq a, ⟨aux_sym_636 T hq b, mem_nonZeroDivisors_of_ne_zero fun h => aux_sym_989 (congrArg Subtype.val h)⟩),
        Subtype.ext ?_⟩
      show (z : K) * aeval T b = aeval T a
      rw [hz, div_mul_cancel₀ _ aux_sym_989]

theorem intermediate_field_lem_34 (hK : (⊤ : IntermediateField κ K).FG) (hT : IsTranscendenceBasis κ T) :
    FiniteDimensional (IntermediateField.adjoin κ (Set.range T)) K := by
  obtain ⟨S, hS⟩ := hK
  have := hT.isAlgebraic_field
  have htop : IntermediateField.adjoin (IntermediateField.adjoin κ (Set.range T)) (S : Set K) = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    have hx : x ∈ IntermediateField.adjoin κ (S : Set K) := hS ▸ IntermediateField.mem_top
    exact (IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin _ (S : Set K)) :
      IntermediateField.adjoin κ (S : Set K) ≤
        (IntermediateField.adjoin (IntermediateField.adjoin κ (Set.range T)) (S : Set K)).restrictScalars κ) hx
  have hfd : FiniteDimensional (IntermediateField.adjoin κ (Set.range T))
      (IntermediateField.adjoin (IntermediateField.adjoin κ (Set.range T)) (S : Set K)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  exact ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv).toLinearEquiv.finiteDimensional

theorem mvpoly_prime_exists_of_intermediate_field_lem (hT : Function.Injective (aeval T : MvPolynomial (Fin s) κ →ₐ[κ] K)) {c : K}
    (hc : c ∈ IntermediateField.adjoin κ (Set.range T)) (h_step_54585 : c ∉ Algebra.adjoin κ (Set.range T)) :
    ∃ (p : MvPolynomial (Fin s) κ) (hp : Prime p), c ∉ mvpolyAlgHomSubalgebraDef_2 T hp := by
  let D : Set (MvPolynomial (Fin s) κ) := {b | b ≠ 0 ∧ ∃ a : MvPolynomial (Fin s) κ, c * aeval T b = aeval T a}
  have hD : D.Nonempty := by
    obtain ⟨r, hr, t, ht, hz⟩ := IntermediateField.mem_adjoin_iff_div.1 hc
    rw [Algebra.adjoin_range_eq_range_aeval] at hr ht
    obtain ⟨a, rfl⟩ := (AlgHom.mem_range _).1 hr
    obtain ⟨b, rfl⟩ := (AlgHom.mem_range _).1 ht
    have aux_sym_989 : aeval T b ≠ 0 := fun h => h_step_54585 (by rw [hz, h, div_zero]; exact zero_mem _)
    exact ⟨b, fun h => aux_sym_989 (by rw [h, map_zero]), a, by rw [hz, div_mul_cancel₀ _ aux_sym_989]⟩
  obtain ⟨b, ⟨aux_sym_989, a, hab⟩, aux_sym_2099⟩ := wellFounded_dvdNotUnit.has_min D hD
  have hbu : ¬ IsUnit b := by
    rintro ⟨u, rfl⟩
    apply h_step_54585
    rw [Algebra.adjoin_range_eq_range_aeval]
    refine (AlgHom.mem_range _).2 ⟨a * ↑u⁻¹, ?_⟩
    rw [map_mul, ← hab, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
  obtain ⟨p, hpi, hpb⟩ := WfDvdMonoid.exists_irreducible_factor hbu aux_sym_989
  have hp : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.1 hpi
  refine ⟨p, hp, fun hcp => ?_⟩
  obtain ⟨a', b', hb', -, hab'⟩ := (mvpoly_aeval_iff_of_prime_lem T hp).1 hcp
  have key : a * b' = a' * b := hT (by rw [map_mul, map_mul, ← hab, ← hab']; ring)
  obtain ⟨a₁, rfl⟩ : p ∣ a :=
    (hp.dvd_or_dvd (by rw [key]; exact dvd_mul_of_dvd_right hpb a')).resolve_right hb'
  obtain ⟨b₁, rfl⟩ := hpb
  have hp0 : aeval T p ≠ 0 := fun h => hp.ne_zero (hT (h.trans (map_zero _).symm))
  rw [map_mul, map_mul] at hab
  refine aux_sym_2099 b₁ ⟨right_ne_zero_of_mul aux_sym_989, a₁, mul_left_cancel₀ hp0 ?_⟩
    ⟨right_ne_zero_of_mul aux_sym_989, p, hpi.not_isUnit, mul_comm _ _⟩
  rw [← hab]
  ring

theorem intermediate_field_coeff_exists_lem {ρ : K} (hρ : ¬ IsIntegral (Algebra.adjoin κ (Set.range T)) ρ)
    (h_step_33061 : IsIntegral (IntermediateField.adjoin κ (Set.range T)) ρ) :
    ∃ n, ((minpoly (IntermediateField.adjoin κ (Set.range T)) ρ).coeff n : K) ∉ Algebra.adjoin κ (Set.range T) := by
  by_contra! h
  apply hρ
  have hlift : (minpoly (IntermediateField.adjoin κ (Set.range T)) ρ).map
      (algebraMap (IntermediateField.adjoin κ (Set.range T)) K) ∈
        Polynomial.lifts (algebraMap (Algebra.adjoin κ (Set.range T)) K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    exact ⟨⟨_, h n⟩, rfl⟩
  obtain ⟨f, hf, -, hfm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift ((minpoly.monic h_step_33061).map _)
  refine ⟨f, hfm, ?_⟩
  rw [← Polynomial.eval_map, hf, Polynomial.eval_map_algebraMap, minpoly.aeval]

theorem of_intermediate_field_prime_lem_5 (hq : Prime q) [IsIntegrallyClosed (mvpolyAlgHomSubalgebraDef_2 T hq)] {ρ : K} {n : ℕ}
    (hc : ((minpoly (IntermediateField.adjoin κ (Set.range T)) ρ).coeff n : K) ∉ mvpolyAlgHomSubalgebraDef_2 T hq) :
    ¬ IsIntegral (mvpolyAlgHomSubalgebraDef_2 T hq) ρ := by
  intro h
  have := intermediate_field_of_prime_lem T hq
  apply hc
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' (IntermediateField.adjoin κ (Set.range T)) h,
    Polynomial.coeff_map]
  exact ((minpoly (mvpolyAlgHomSubalgebraDef_2 T hq) ρ).coeff n).2

end Fractions

section AuxNs6116

open IsDedekindDomain

theorem aux_lem_28544 : intermediateFieldValuationMvpolyDef := by
  classical
  intro K _ _ κ hK s T hT ρ hρ
  have hinj : Function.Injective (aeval T : MvPolynomial (Fin s) κ →ₐ[κ] K) := hT.1
  have : FiniteDimensional (IntermediateField.adjoin κ (Set.range T)) K := intermediate_field_lem_34 T hK hT
  have : Algebra.IsAlgebraic (IntermediateField.adjoin κ (Set.range T)) K := hT.isAlgebraic_field
  have : Algebra.IsSeparable (IntermediateField.adjoin κ (Set.range T)) K :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨n, hn⟩ := intermediate_field_coeff_exists_lem T hρ (Algebra.IsIntegral.isIntegral ρ)
  obtain ⟨q, hq, h_step_9736⟩ :=
    mvpoly_prime_exists_of_intermediate_field_lem T hinj ((minpoly (IntermediateField.adjoin κ (Set.range T)) ρ).coeff n).2 hn
  obtain ⟨h_step_14422, hprime⟩ := mvpoly_ideal_ne_of_prime_lem_2 T hinj hq
  have := h_step_14422
  have := intermediate_field_of_prime_lem T hq
  have h_step_49983 : ¬ IsIntegral (mvpolyAlgHomSubalgebraDef_2 T hq) ρ := of_intermediate_field_prime_lem_5 T hq h_step_9736
  have : IsDedekindDomain (integralClosure (mvpolyAlgHomSubalgebraDef_2 T hq) K) :=
    integralClosure.isDedekindDomain (mvpolyAlgHomSubalgebraDef_2 T hq) (IntermediateField.adjoin κ (Set.range T)) K
  have : IsFractionRing (integralClosure (mvpolyAlgHomSubalgebraDef_2 T hq) K) K :=
    integralClosure.isFractionRing_of_finite_extension (IntermediateField.adjoin κ (Set.range T)) K
  have : Module.Finite (mvpolyAlgHomSubalgebraDef_2 T hq) (integralClosure (mvpolyAlgHomSubalgebraDef_2 T hq) K) :=
    IsIntegralClosure.finite (mvpolyAlgHomSubalgebraDef_2 T hq) (IntermediateField.adjoin κ (Set.range T)) K
      (integralClosure (mvpolyAlgHomSubalgebraDef_2 T hq) K)
  obtain ⟨v, aux_sym_6589⟩ : ∃ v : HeightOneSpectrum (integralClosure (mvpolyAlgHomSubalgebraDef_2 T hq) K), 1 < v.valuation K ρ := by
    by_contra! h
    obtain ⟨b, hb⟩ := RingHom.mem_range.1 (HeightOneSpectrum.mem_integers_of_valuation_le_one K ρ h)
    exact h_step_49983 (by rw [← hb]; exact b.2)
  have hqv : v.valuation K (aeval T q) < 1 := by
    have hmem : algebraMap (mvpolyAlgHomSubalgebraDef_2 T hq) (integralClosure (mvpolyAlgHomSubalgebraDef_2 T hq) K)
        (algebraMap (MvPolynomial (Fin s) κ) (mvpolyAlgHomSubalgebraDef_2 T hq) q) ∈ v.asIdeal := by
      rw [← Ideal.mem_comap]
      exact hprime _ (by have := v.isPrime; infer_instance) fun h => v.ne_bot (Ideal.eq_bot_of_under_eq_bot h)
    exact (v.valuation_lt_one_iff_mem _).2 hmem
  obtain ⟨m, g, hg⟩ := Module.Finite.exists_fin (R := mvpolyAlgHomSubalgebraDef_2 T hq) (M := integralClosure (mvpolyAlgHomSubalgebraDef_2 T hq) K)
  refine ⟨q, v.valuation K, mvpolyAlgHomSubalgebraDef_2 T hq, (integralClosure (mvpolyAlgHomSubalgebraDef_2 T hq) K).restrictScalars ℚ,
    Finset.univ.image fun i => (g i : K), hq, aux_sym_6589, hqv, fun x => ?_, fun x => ?_, fun x => ?_,
    fun b hb => v.valuation_le_one ⟨b, hb⟩, fun x hx => ?_⟩
  · rw [mvpoly_aeval_iff_of_prime_lem]
    constructor
    · rintro ⟨a, b, hb, -, h⟩
      exact ⟨a, b, hb, h⟩
    · rintro ⟨a, b, hb, h⟩
      exact ⟨a, b, hb, fun h0 => hb (by rw [hinj (h0.trans (map_zero _).symm)]; exact dvd_zero q), h⟩
  · rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
  · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Subalgebra.mem_restrictScalars]
    constructor
    · intro hx
      have h1 : (⟨x, hx⟩ : integralClosure (mvpolyAlgHomSubalgebraDef_2 T hq) K) ∈ Submodule.span (mvpolyAlgHomSubalgebraDef_2 T hq) (Set.range g) := by
        rw [hg]
        exact Submodule.mem_top
      have h2 := Submodule.mem_map_of_mem (f := (integralClosure (mvpolyAlgHomSubalgebraDef_2 T hq) K).val.toLinearMap) h1
      rwa [Submodule.map_span, ← Set.range_comp] at h2
    · intro hx
      exact (Submodule.span_le (p := Subalgebra.toSubmodule (integralClosure (mvpolyAlgHomSubalgebraDef_2 T hq) K))).2
        (by rintro _ ⟨i, rfl⟩; exact (g i).2) hx
  · obtain ⟨a, d, h⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer v x hx.le
    refine ⟨_, a.2, _, (d : integralClosure (mvpolyAlgHomSubalgebraDef_2 T hq) K).2, ?_, h⟩
    exact le_antisymm (v.valuation_le_one _) (not_lt.1 fun hlt => d.2 ((v.valuation_lt_one_iff_mem _).1 hlt))

end AuxNs6116

end aux_sym_5167.V.AuxNs5957
