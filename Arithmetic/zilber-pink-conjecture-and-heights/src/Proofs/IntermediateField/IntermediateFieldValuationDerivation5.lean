import Mathlib
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly52
import Proofs.Derivation.DerivationPolyMatrix
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace10
import Proofs.IntermediateField.IntermediateFieldDerivationPolyLe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.M.AuxNs4799

open Polynomial IntermediateField

theorem of_derivation_lem_82 {aux_sym_10288 K : Type*} [Field aux_sym_10288] [CharZero aux_sym_10288] [Field K] [Algebra aux_sym_10288 K]
    (aux_sym_4684 : Derivation aux_sym_10288 K K) {x : K} (hx : aux_sym_4684 x ≠ 0) : Transcendental aux_sym_10288 x := by
  intro halg
  have hint : IsIntegral aux_sym_10288 x := halg.isIntegral
  have hsep : (minpoly aux_sym_10288 x).Separable := (minpoly.irreducible hint).separable
  have h := aux_sym_4684.map_aeval (minpoly aux_sym_10288 x) x
  rw [minpoly.aeval, map_zero] at h
  exact hx ((smul_eq_zero.1 h.symm).resolve_left
    (hsep.aeval_derivative_ne_zero (minpoly.aeval aux_sym_10288 x)))

theorem aux_lem_23980 {aux_sym_10288 K : Type} [Field aux_sym_10288] [Field K] [Algebra aux_sym_10288 K] {s x : K}
    (hs : Transcendental aux_sym_10288 s) (hK : FiniteDimensional aux_sym_10288⟮s⟯ K) (hx : Transcendental aux_sym_10288 x) :
    FiniteDimensional aux_sym_10288⟮x⟯ K := by
  have hbs : IsTranscendenceBasis aux_sym_10288 (fun _ : Unit => s) := by
    rw [(algebraicIndependent_unique_type_iff.2 hs).isTranscendenceBasis_iff_isAlgebraic,
      Set.range_const]
    open IntermediateField.algebraAdjoinAdjoin in
    exact Algebra.IsAlgebraic.trans (R := Algebra.adjoin aux_sym_10288 {s}) (S := aux_sym_10288⟮s⟯) (A := K)
  have hbx : IsTranscendenceBasis aux_sym_10288 (fun _ : Unit => x) :=
    (algebraicIndependent_unique_type_iff.2 hx).isTranscendenceBasis_of_trdeg_le_of_finite
      (by rw [← hbs.cardinalMk_eq_trdeg])
  have halg := hbx.isAlgebraic_field
  rw [Set.range_const] at halg
  have h_step_52889 : IsIntegral aux_sym_10288⟮x⟯ s := (halg.isAlgebraic s).isIntegral
  set E := IntermediateField.adjoin aux_sym_10288⟮x⟯ {s}
  have h1 : FiniteDimensional aux_sym_10288⟮x⟯ E := IntermediateField.adjoin.finiteDimensional h_step_52889
  have hle : aux_sym_10288⟮s⟯ ≤ E.restrictScalars aux_sym_10288 :=
    IntermediateField.adjoin_simple_le_iff.2 (IntermediateField.mem_adjoin_simple_self _ s)
  let _ := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower aux_sym_10288⟮s⟯ (E.restrictScalars aux_sym_10288) K := .of_algebraMap_eq' rfl
  have h2 : FiniteDimensional (E.restrictScalars aux_sym_10288) K :=
    Module.Finite.of_restrictScalars_finite aux_sym_10288⟮s⟯ _ K
  have h3 : FiniteDimensional E K := h2
  exact Module.Finite.trans E K

theorem aux_eq_zero_lem_472 {aux_sym_10288 K : Type*} [Field aux_sym_10288] [Field K] [Algebra aux_sym_10288 K] {l : K}
    (hl : Transcendental aux_sym_10288 l) (h_step_17229 : l ≠ 0) {n : ℕ} (hn : 0 < n) (p q : aux_sym_10288[X])
    (h : l ^ n * aeval l p = aeval l⁻¹ q) : p = 0 := by
  letI : Invertible l⁻¹ := invertibleOfNonzero (inv_ne_zero h_step_17229)
  set d := q.natDegree
  have hr := eval₂_reflect_mul_pow (algebraMap aux_sym_10288 K) l⁻¹ d q le_rfl
  rw [invOf_eq_inv, inv_inv] at hr
  have key : aeval l (X ^ (n + d) * p) = aeval l (q.reflect d) := by
    have hr' : eval₂ (algebraMap aux_sym_10288 K) l (q.reflect d) = l ^ d * aeval l⁻¹ q := by
      rw [aeval_def, ← hr, inv_pow]; field_simp
    rw [map_mul, map_pow, aeval_X, aeval_def (R := aux_sym_10288) l (q.reflect d), hr', ← h]
    ring
  have hinj := (transcendental_iff_injective.1 hl) key
  by_contra hp
  have h1 := congrArg natDegree hinj
  rw [natDegree_X_pow_mul (n + d) hp] at h1
  have h2 : (q.reflect d).natDegree ≤ d := by
    have := natDegree_reflect_le (N := d) (p := q); simpa [d] using this
  omega

end aux_sym_8266.M.AuxNs4799

namespace aux_sym_8266.M.AuxNs4799

open Polynomial IntermediateField

section Conv

variable {K : Type*} [Field K]

noncomputable def valuationLogDef_3 (w : Valuation K (WithZero (Multiplicative ℤ))) (z : K) : WithTop ℤ :=
  if w z = 0 then ⊤ else ((-(WithZero.log (w z)) : ℤ) : WithTop ℤ)

theorem le_of_valuation_lem_238 (w : Valuation K (WithZero (Multiplicative ℤ))) {a b : K} (h : w a ≤ w b) : valuationLogDef_3 w b ≤ valuationLogDef_3 w a := by
  unfold valuationLogDef_3
  by_cases ha : w a = 0
  · simp [ha]
  · have hb : w b ≠ 0 := fun hb => ha (le_antisymm (hb ▸ h) zero_le)
    simp only [ha, hb, if_false, WithTop.coe_le_coe, neg_le_neg_iff]
    exact (WithZero.log_le_log ha hb).2 h

noncomputable def valuationDef_2 (w : Valuation K (WithZero (Multiplicative ℤ))) : AddValuation K (WithTop ℤ) :=
  AddValuation.of (valuationLogDef_3 w) (by simp [valuationLogDef_3]) (by simp [valuationLogDef_3])
    (fun x y => by
      rcases le_total (w x) (w y) with h | h
      · exact le_trans (min_le_right _ _)
          (le_of_valuation_lem_238 w (le_trans (w.map_add x y) (max_le h le_rfl)))
      · exact le_trans (min_le_left _ _)
          (le_of_valuation_lem_238 w (le_trans (w.map_add x y) (max_le le_rfl h))))
    (fun x y => by
      unfold valuationLogDef_3
      by_cases hx : w x = 0
      · simp [hx]
      by_cases hy : w y = 0
      · simp [hy]
      simp only [map_mul, mul_eq_zero, hx, hy, or_self, if_false]
      rw [WithZero.log_mul hx hy, neg_add, WithTop.coe_add])

theorem eq_of_valuation_lem_449 (w : Valuation K (WithZero (Multiplicative ℤ))) (z : K) : valuationDef_2 w z = valuationLogDef_3 w z := rfl

theorem iff_of_valuation_lem_26 (w : Valuation K (WithZero (Multiplicative ℤ))) (z : K) : 0 ≤ valuationDef_2 w z ↔ w z ≤ 1 := by
  rw [eq_of_valuation_lem_449]; unfold valuationLogDef_3
  by_cases hz : w z = 0
  · simp [hz]
  · rw [if_neg hz, WithTop.coe_nonneg, ← WithZero.exp_zero, ← WithZero.log_le_iff_le_exp hz]
    omega

end Conv

open scoped IntermediateField.algebraAdjoinAdjoin in
open IsDedekindDomain in
theorem poly_norm_eq_lem {aux_sym_10288 K : Type} [Field aux_sym_10288] [CharZero aux_sym_10288] [Field K] [Algebra aux_sym_10288 K] {s : K}
    (hK : FiniteDimensional aux_sym_10288⟮s⟯ K) {y : K}
    (hy : ∀ (v : AddValuation K (WithTop ℤ)) (π : K), aux_sym_8266.G.algHomDef_258 (κ := aux_sym_10288) s v π →
      0 ≤ v y) :
    ∃ p : aux_sym_10288[X], ((Algebra.norm aux_sym_10288⟮s⟯ y : aux_sym_10288⟮s⟯) : K) = aeval s p := by
  classical
  let A := Algebra.adjoin aux_sym_10288 {s}
  have hsurj : Function.Surjective
      (aeval (⟨s, Algebra.self_mem_adjoin_singleton aux_sym_10288 s⟩ : A) : aux_sym_10288[X] →ₐ[aux_sym_10288] A) := by
    rintro ⟨a, ha⟩
    have ha' : a ∈ Algebra.adjoin aux_sym_10288 {s} := ha
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha'
    obtain ⟨p, rfl⟩ := ha'
    exact ⟨p, Subtype.ext (by simp [Polynomial.aeval_subalgebra_coe])⟩
  have h_step_50235 : True := by
    trivial
  haveI : IsPrincipalIdealRing A := IsPrincipalIdealRing.of_surjective _ hsurj
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap aux_sym_10288 K).injective
  haveI : IsDedekindDomain (integralClosure A K) := integralClosure.isDedekindDomain A aux_sym_10288⟮s⟯ K
  haveI : IsFractionRing (integralClosure A K) K :=
    integralClosure.isFractionRing_of_finite_extension aux_sym_10288⟮s⟯ K
  have h_step_590 : ∀ (P : HeightOneSpectrum (integralClosure A K)) (a : A),
      P.valuation K (a : K) ≤ 1 := fun P a =>
    P.valuation_le_one (K := K) (⟨(a : K), isIntegral_algebraMap (R := A) (x := a)⟩ :
      integralClosure A K)
  have hmem : y ∈ (algebraMap (integralClosure A K) K).range := by
    refine HeightOneSpectrum.mem_integers_of_valuation_le_one (R := integralClosure A K) K y fun P => ?_
    obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer K
    rw [← iff_of_valuation_lem_26]
    refine hy (valuationDef_2 (P.valuation K)) π ⟨fun c hc => ?_, ?_, ?_⟩
    · have h1 := h_step_590 P (algebraMap aux_sym_10288 A c)
      have h2 := h_step_590 P (algebraMap aux_sym_10288 A c⁻¹)
      simp only [Subalgebra.coe_algebraMap] at h1 h2
      have hm : P.valuation K (algebraMap aux_sym_10288 K c) * P.valuation K (algebraMap aux_sym_10288 K c⁻¹) = 1 := by
        rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
      have : P.valuation K (algebraMap aux_sym_10288 K c) = 1 :=
        le_antisymm h1 (hm ▸ mul_le_of_le_one_right' h2)
      rw [eq_of_valuation_lem_449, valuationLogDef_3, this]; simp
    · rw [iff_of_valuation_lem_26]
      exact h_step_590 P ⟨s, Algebra.self_mem_adjoin_singleton aux_sym_10288 s⟩
    · rw [eq_of_valuation_lem_449, valuationLogDef_3, hπ]; simp
  obtain ⟨r, hr⟩ := hmem
  have hint : IsIntegral A y := hr ▸ r.2
  have hn := Algebra.isIntegral_norm aux_sym_10288⟮s⟯ hint
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 hn
  have h_step_36365 : (a : K) ∈ Algebra.adjoin aux_sym_10288 {s} := a.2
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h_step_36365
  obtain ⟨p, hp⟩ := h_step_36365
  exact ⟨p, by rw [← ha]; exact hp.symm⟩

end aux_sym_8266.M.AuxNs4799

namespace aux_sym_8266.M.AuxNs4799

open Polynomial IntermediateField

theorem aux_le_lem_2058 {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)} {a b : K}
    (ha : v a ≤ 0) (h : 0 ≤ v (a * b)) : 0 ≤ v b :=
  le_trans h (by rw [AddValuation.map_mul]; exact add_le_of_nonpos_left ha)

theorem aux_le_lem_10177 {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ)) (x : K) :
    v (aux_sym_9676 v x 0) ≤ 0 := by
  unfold aux_sym_9676; split_ifs with h
  · exact h.le
  · simp

theorem aux_lem_13922 (hG : aux_sym_8266.G.intermediateFieldDerivationAlgHomDef_4) : aux_sym_8266.M.AuxNs358 := by
  intro aux_sym_10288 K _ _ _ _ s aux_sym_4684 l l' h_step_10179 h_step_19156 h_step_41000 Ψ hΨ
  obtain ⟨hs, hfin, hdl, h_step_17229, aux_sym_2961⟩ := h_step_10179
  have h_step_30417 : FiniteDimensional aux_sym_10288⟮s⟯ K := hfin
  have aux_sym_3877 : Transcendental aux_sym_10288 l := of_derivation_lem_82 aux_sym_4684 hdl
  have h_step_4486 : aux_sym_4684 l⁻¹ ≠ 0 := by
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_ne_zero (neg_ne_zero.2 (pow_ne_zero _ (inv_ne_zero h_step_17229))) hdl
  have h_step_47179 := of_derivation_lem_82 aux_sym_4684 h_step_4486
  have h_step_53365 : FiniteDimensional aux_sym_10288⟮l⟯ K := aux_lem_23980 hs h_step_30417 aux_sym_3877
  have h_step_9492 : FiniteDimensional aux_sym_10288⟮l⁻¹⟯ K := aux_lem_23980 hs h_step_30417 h_step_47179
  have loc : ∀ t : K, Transcendental aux_sym_10288 t → FiniteDimensional aux_sym_10288⟮t⟯ K →
      ∀ (v : AddValuation K (WithTop ℤ)) (π : K), aux_sym_8266.G.algHomDef_258 (κ := aux_sym_10288) t v π →
        0 ≤ v (aux_sym_9676 v l' 0 * Ψ 0 2 * (aux_sym_9676 v l 2)⁻¹) := by
    intro t ht aux_sym_9582 v π aux_sym_6589
    obtain ⟨h1, h2⟩ := hG aux_sym_10288 K t ht aux_sym_9582 v π aux_sym_6589 (aux_sym_4684.restrictScalars ℤ)
      (fun c => by simp [Derivation.coe_restrictScalars])
      (fun h => hdl (by simpa [Derivation.coe_restrictScalars] using DFunLike.congr_fun h l))
    simp only [Derivation.coe_restrictScalars] at h1 h2
    refine le_of_matrix_lem_37 ((π / aux_sym_4684 π) • aux_sym_4684) (v := v) (π := π) ?_ aux_sym_6589.2.2 ?_ ?_ h_step_17229 aux_sym_2961 h_step_19156 h_step_41000
      Ψ ?_
    · simpa using h1
    · intro g hg; simpa using h2 g hg
    · intro n hn
      have := aux_sym_6589.1 (n : aux_sym_10288) (Nat.cast_ne_zero.2 hn)
      simpa using this
    · ext i j
      have := congrFun (congrFun hΨ i) j
      simp only [Matrix.map_apply, Derivation.smul_apply, smul_eq_mul, Matrix.sub_apply,
        Matrix.smul_apply] at this ⊢
      rw [this]; ring
  have hA : ∀ (v : AddValuation K (WithTop ℤ)) (π : K), aux_sym_8266.G.algHomDef_258 (κ := aux_sym_10288) l v π →
      0 ≤ v (Ψ 0 2) := by
    intro v π aux_sym_6589
    have h := loc l aux_sym_3877 h_step_53365 v π aux_sym_6589
    have hl : ¬ v l < 0 := not_lt.2 aux_sym_6589.2.1
    have e : aux_sym_9676 v l 2 = 1 := by simp [aux_sym_9676, hl]
    rw [e, inv_one, mul_one] at h
    exact aux_le_lem_2058 (aux_le_lem_10177 v l') h
  have hB : ∀ (v : AddValuation K (WithTop ℤ)) (π : K), aux_sym_8266.G.algHomDef_258 (κ := aux_sym_10288) l⁻¹ v π →
      0 ≤ v (l * Ψ 0 2) := by
    intro v π aux_sym_6589
    have h := loc l⁻¹ h_step_47179 h_step_9492 v π aux_sym_6589
    by_cases hl : v l < 0
    · have e : aux_sym_9676 v l 2 = l⁻¹ := by simp [aux_sym_9676, hl]
      rw [e, inv_inv, show aux_sym_9676 v l' 0 * Ψ 0 2 * l = aux_sym_9676 v l' 0 * (l * Ψ 0 2) by ring] at h
      exact aux_le_lem_2058 (aux_le_lem_10177              v l') h
    · have e : aux_sym_9676 v l 2 = 1 := by simp [aux_sym_9676, hl]
      rw [e, inv_one, mul_one] at h
      rw [AddValuation.map_mul]
      exact add_nonneg (not_lt.1 hl)    (aux_le_lem_2058 (aux_le_lem_10177 v l') h)
  obtain ⟨p, hp⟩ := poly_norm_eq_lem h_step_53365 hA
  obtain ⟨q, hq⟩ := poly_norm_eq_lem h_step_9492 hB
  have h_step_45672 : aux_sym_10288⟮l⁻¹⟯ = aux_sym_10288⟮l⟯ := le_antisymm
    (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self aux_sym_10288 l)))
    (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self aux_sym_10288 l⁻¹)))
  have h_step_27013 : ∀ (aux_sym_5369 aux_sym_4354 : IntermediateField aux_sym_10288 K), aux_sym_5369 = aux_sym_4354 → ∀ z : K,
      ((Algebra.norm aux_sym_5369 z : aux_sym_5369) : K) = ((Algebra.norm aux_sym_4354 z : aux_sym_4354) : K) := by
    rintro aux_sym_5369 aux_sym_4354 rfl z; rfl
  rw [h_step_27013 _ _ h_step_45672] at hq
  have hmul : ((Algebra.norm aux_sym_10288⟮l⟯ (l * Ψ 0 2) : aux_sym_10288⟮l⟯) : K) =
      l ^ Module.finrank aux_sym_10288⟮l⟯ K * aeval l p := by
    rw [show l * Ψ 0 2 = algebraMap aux_sym_10288⟮l⟯ K (AdjoinSimple.gen aux_sym_10288 l) * Ψ 0 2 from rfl, map_mul,
      Algebra.norm_algebraMap, IntermediateField.coe_mul, IntermediateField.coe_pow,
      AdjoinSimple.coe_gen, hp]
  rw [hmul] at hq
  have hp0 := aux_eq_zero_lem_472 aux_sym_3877 h_step_17229 Module.finrank_pos p q hq
  rw [hp0, map_zero] at hp
  have aux_sym_1930 : Algebra.norm aux_sym_10288⟮l⟯ (Ψ 0 2) = 0 := by exact_mod_cast hp
  exact Algebra.norm_eq_zero_iff.1 aux_sym_1930

end aux_sym_8266.M.AuxNs4799

namespace aux_sym_8266.M

theorem aux_lem_30737 : aux_sym_8266.M.AuxNs358 := AuxNs4799.aux_lem_13922 aux_sym_8266.G.aux_lem_10394

end aux_sym_8266.M
