import Proofs.Scheme.SchemeNumberFieldKaehler5
import Proofs.Scheme.SchemeSheafNumberFieldEq6
import Proofs.Scheme.SchemePolySubmoduleMem

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs99

open Module NumberField AuxNs2369 KaehlerDifferential AlgebraicGeometry IsLocalRing Scheme CategoryTheory AuxNs4898 AuxNs1402

theorem aux_sym_5507 {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} [IsDiscreteValuationRing O]
    {d : Derivation F K K} {B θ} (S : AuxStruct46 O d B θ) {m : ℕ} {φ : K} (h1 : aux_sym_8954 d m φ)
    (h2 : ∀ W, Scheme.AuxNs4698 O W → ∃ c ∈ W, ∃ u, φ = c * (d u / u) ^ m) : φ / θ ^ m ∈ B := by
  obtain ⟨c, c0, hc⟩ := S.normal (φ / θ ^ m) fun W hW h_step_41714 => by
    obtain ⟨z, hz, a, ha, rfl⟩ := h1 W hW
    rw [mul_div_assoc, ← div_pow]
    exact mul_mem ha (pow_mem (S.loc W hW h_step_41714 z hz) m)
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨n, w, hw⟩ := IsDiscreteValuationRing.associated_pow_irreducible c0 hπ
  have h3 : algebraMap O K π ^ n * (φ / θ ^ m) ∈ B := by
    rw [← map_pow, ← hw, ← Algebra.smul_def, mul_comm, mul_smul]
    exact B.smul_mem hc _
  clear hw
  have := S.fin
  have := S.aux_sym_4111
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing O B
  have h_step_47251 : algebraMap O K π ≠ 0 := fun h => hπ.ne_zero (Subtype.ext ((_root_.map_eq_zero (algebraMap F K)).1 h))
  induction n with
  | zero => simpa using h3
  | succ n ih =>
  refine ih (by_contra fun h => ?_)
  obtain ⟨K', W, k, -, aux_sym_3055, aux_sym_2416, aux_sym_9490, aux_sym_4648⟩ := SchemeIntermediateFieldNs4.ring AuxNs5548 B.val.toRingHom Subtype.val_injective
    (ϖ := algebraMap O B π) (h := ⟨_, h3⟩) (fun h => h_step_47251 (congrArg Subtype.val h))
    (by simpa [hπ.maximalIdeal_eq, Ideal.map_span] using AuxNs2178.aux_decl_52 O B S.red)
    (fun h4 => by
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.1 h4
      refine h ((congrArg (· ∈ B) (mul_left_cancel₀ h_step_47251 ?_)).mp b.2)
      rw [← mul_assoc, ← pow_succ']
      exact (congrArg Subtype.val hb).symm)
    (θ⁻¹ • d) (fun b => ⟨⟨_, S.aux_sym_940 _ b.2⟩, (div_eq_inv_mul _ _).symm⟩)
    (mul_eq_zero_of_right _ (d.map_algebraMap π))
  have top : ∀ z, z ∈ K' := fun z => by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := B) z
    exact div_mem (k a) (k b)
  obtain ⟨V, hV⟩ : ∃ V : ValuationSubring K, ∀ z, z ∈ V ↔ ⟨z, top z⟩ ∈ W :=
    ⟨W.comap ((RingHom.id K).codRestrict K' top), fun _ => .rfl⟩
  have v1 : ∀ a : O, algebraMap O K a ∈ V := fun a => (hV _).2 (aux_sym_3055 (algebraMap O B a))
  have v2 : algebraMap O K π ∈ V.nonunits := V.mem_nonunits_iff_or.2 (.inr fun h =>
    (W.mem_nonunits_iff_or.1 aux_sym_2416).resolve_left (fun h => h_step_47251 (congrArg Subtype.val h)) ((hV _).1 h))
  obtain ⟨c, c1, u, rfl⟩ := h2 V fun a => ⟨fun ha => by_contra fun h => by
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (hπ.maximalIdeal_eq.le ((O.coe_mem_nonunits_iff
      (a := ⟨a⁻¹, (O.mem_or_inv_mem a).resolve_left h⟩)).1 (O.inv_mem_nonunits_iff.2 (.inr h))))
    have := aux_lem_2140 ha (aux_lem_2140 (v1 b) v2)
    rw [← map_mul, hb] at this
    replace this : algebraMap F K a * algebraMap F K a⁻¹ ∈ V.nonunits := this
    rw [← map_mul, mul_inv_cancel₀ fun e : a = 0 => h (e ▸ O.zero_mem), map_one] at this
    exact aux_lem_24094 this, fun ha => v1 ⟨a, ha⟩⟩
  obtain ⟨y, aux_sym_2778, y2⟩ := aux_sym_4648 u (top u)
  have h4 : c * (d u / u) ^ m / θ ^ m ∈ V := by
    rw [mul_div_assoc, ← div_pow, div_right_comm, div_eq_inv_mul _ θ]
    exact mul_mem c1 (pow_mem ((hV _).2 (Subtype.ext y2 (a1 := y) (a2 := ⟨_, top _⟩) ▸ aux_sym_2778)) m)
  have h5 := aux_lem_2140 (mul_mem (pow_mem (v1 π) n) h4) v2
  rw [mul_right_comm, ← pow_succ] at h5
  refine (V.mem_nonunits_iff_or.1 h5).elim (fun e => h ?_) fun e => e ((hV _).2 aux_sym_9490)
  rw [(mul_eq_zero.1 e).resolve_left (pow_ne_zero _ h_step_47251), mul_zero]
  exact zero_mem _

theorem aux_lem_10802 (hK : AuxStruct70) : schemeNumberFieldRingHomDef := by
  rintro F _ _ C v O ν 𝒳 _ t i hO aux_sym_6589 ⟨h_step_1732, h_step_54421, h_step_55255, -⟩
  have := (AuxNs875 F O hO).1
  obtain ⟨e, he, hPa⟩ := aux_lem_27475 hK AuxNs875 (aux_lem_26851 hK) (aux_lem_21556 hK) AuxNs4468 (AuxNs3365 hK) F C O 𝒳 t i hO h_step_54421 h_step_55255
  refine ⟨e, he, fun U ω x hch hx => ?_⟩
  obtain ⟨d, d1, d2, d3, -, aux_sym_5663⟩ := AuxNs2892 hK F C _ hx
  choose B θ hB aux_sym_8407 aux_sym_6691 aux_sym_5404 using fun y => hPa d (fun h => by simp [h] at d1) (U y) _ (hch y).2
  obtain ⟨L, hL⟩ := linear_map_eq_of_derivation_ring_hom_lem e he d
  have aux_sym_3151 : ∀ y, IsAffineOpen (U y) ∧ genericPoint 𝒳 ∈ U y := fun y => have ⟨_, _, g, h, _⟩ := (hch y).2; ⟨h, g⟩
  have sec : ∀ y f, e f ∈ B y ↔ f ∈ aux_decl_58 (U y) := fun y b => by
    rw [← SetLike.mem_coe, aux_sym_8407, e.injective.mem_set_image]
  have hD : ∀ y, D (Base t) _ x = e.symm (θ y)⁻¹ • ω y := fun y => by
    have := (hB y).aux_sym_4111
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, aux_sym_3389, h⟩ := IsFractionRing.div_surjective (A := B y) (e x)
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    replace aux_sym_3389 : e b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := C.field) aux_sym_3389
    obtain rfl : a = x * b := e.injective (((div_eq_iff aux_sym_3389).1 h).trans (map_mul e x b).symm)
    have h1 := aux_sym_5404 y _ ((sec y _).1 ha)
    rw [Derivation.leibniz, aux_sym_5404 y b ((sec y _).1 hb), ← eq_sub_iff_add_eq', smul_smul, ← sub_smul] at h1
    refine smul_right_injective _ ((_root_.map_ne_zero e).1 aux_sym_3389) (h1.trans
      ((congrArg (· • ω y) (e.injective ?_)).trans (mul_smul _ _ _)))
    simp only [map_sub, map_mul, RingEquiv.apply_symm_apply, Derivation.leibniz, d1, smul_eq_mul]
    ring
  refine ⟨_, fun y => ⟨fun h => ?_, hD y⟩, fun m s => ?_⟩
  · simpa [hL, d1, h] using congrArg L (hD y)
  simp only [← sec, map_mul, map_pow, RingEquiv.apply_symm_apply, inv_pow, ← div_eq_mul_inv, d3]
  refine ⟨fun h y => aux_sym_5507 (hB y) h.1 fun W hW => aux_sym_5663 m _ v h.2 W fun a => (hW a).trans (aux_sym_6589 a),
    fun h => ⟨fun W hW => ?_, fun W hW => ?_⟩⟩
  · obtain ⟨y, h1, h2⟩ := aux_decl_415 hK t e W fun a => he a ▸ hW a
    have h3 : (B y : Set C.field) ⊆ W := aux_sym_8407 _ ▸ (h2 _ (aux_sym_3151 y)).2 (hch y).1
    obtain ⟨b, hb, hu⟩ := aux_sym_6691 y y (hch y).1 (aux_lem_13339 h_step_55255 y fun a => by
      rcases eq_or_ne (aux_sym_391 t a) 0 with h | h
      · simp [h]
      refine ((h1 _ ⟨_, alg_hom_lem_16 t y a⟩).2.1 ?_).2.2
      rw [ValuationSubring.mem_nonunits_iff_or, not_or, not_not, map_eq_zero, he, ← map_inv₀]
      exact ⟨h, hW _⟩)
    have h4 := (h1 _ hu.2.2).1
    rw [map_inv₀, RingEquiv.apply_symm_apply] at h4
    have h5 := div_ne_zero_iff.1 ((_root_.map_ne_zero _).1 hu.1)
    refine ⟨e b, h3 ((sec y b).2 hb), _, mul_mem (h3 (h y)) (pow_mem h4 m), ?_⟩
    rw [mul_assoc, ← mul_pow, inv_div, div_mul_cancel₀ _ h5.1, div_mul_cancel₀ _ (pow_ne_zero m h5.2)]
  · obtain ⟨y, -, h2⟩ := aux_decl_415 hK t e W fun a => he a ▸ (hW a).2 ((aux_sym_6589 a).1 a.2)
    have h3 : (B y : Set C.field) ⊆ W := aux_sym_8407 _ ▸ (h2 _ (aux_sym_3151 y)).2 (hch y).1
    obtain ⟨c, hc, u, hu⟩ := (hB y).log W h3
    refine ⟨_, mul_mem (h3 (h y)) (pow_mem hc m), u, ?_⟩
    rw [d2 u, smul_smul, AuxNs2892.aux_eq_lem_3543, smul_smul, mul_assoc, ← mul_pow, ← div_eq_inv_mul, ← hu,
      div_mul_cancel₀ _ (pow_ne_zero m (hB y).ne)]

end aux_sym_5167.AuxNs6225.AuxNs99
