import Proofs.General.AuxDefs40

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs4559

open Polynomial IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem aux_decl_184 {t : K} (ht : Transcendental k t) : IsIntegrallyClosed (Algebra.adjoin k {t}) := by
  have : IsPrincipalIdealRing (Algebra.adjoin k {t}) :=
    .of_surjective _ (Polynomial.algEquivOfTranscendental k t ht).surjective
  infer_instance

theorem aux_eq_lem_6292 (t x : K) (p : k[X][X]) :
    aevalAeval t x p = eval₂ (aeval t).toRingHom x p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, eval₂_add]
  | monomial n a => simp [← C_mul_X_pow_eq_monomial]

theorem aux_lem_21938 (t x : K) : Algebra.adjoin k {t, x} =
    (Algebra.adjoin (Algebra.adjoin k {t}) {x}).restrictScalars k := by
  rw [Set.insert_eq, Algebra.adjoin_union_eq_adjoin_adjoin]

theorem aux_decl_153 {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    [Algebra.IsSeparable k⟮t⟯ K] {x : K} (hx : IsIntegral (Algebra.adjoin k {t}) x)
    (htop : Algebra.adjoin k⟮t⟯ {x} = ⊤) (y : K) :
    (∀ b ∈ Algebra.adjoin k {t, x}, (Algebra.trace k⟮t⟯ K (y * b) : K) ∈ Algebra.adjoin k {t}) ↔
      y * aeval x (derivative (minpoly (Algebra.adjoin k {t}) x)) ∈ Algebra.adjoin k {t, x} := by
  have := aux_decl_184 ht
  have hd := traceForm_dualSubmodule_adjoin (Algebra.adjoin k {t}) k⟮t⟯ htop hx
  have hD : aeval x (derivative (minpoly k⟮t⟯ x)) =
      aeval x (derivative (minpoly (Algebra.adjoin k {t}) x)) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' k⟮t⟯ hx, derivative_map,
      aeval_map_algebraMap]
  have aux_sym_8036 : aeval x (derivative (minpoly k⟮t⟯ x)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable k⟮t⟯ x).aeval_derivative_ne_zero (minpoly.aeval _ _)
  rw [hD] at hd aux_sym_8036
  rw [aux_lem_21938]
  have key : y ∈ (Algebra.traceForm k⟮t⟯ K).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin (Algebra.adjoin k {t}) {x})) ↔ _ :=
    Iff.of_eq (congrArg (y ∈ ·) hd)
  rw [LinearMap.BilinForm.mem_dualSubmodule, Submodule.mem_smul_pointwise_iff_exists] at key
  simp only [Subalgebra.mem_restrictScalars]
  constructor
  · intro h
    obtain ⟨b, hb, e⟩ := key.1 fun b hb =>
      Submodule.mem_one.2 ⟨⟨_, h b hb⟩, Subtype.ext (by simp [Algebra.traceForm_apply])⟩
    rw [← e, smul_eq_mul, mul_comm, mul_inv_cancel_left₀ aux_sym_8036]
    exact hb
  · intro h b hb
    obtain ⟨⟨a, ha⟩, e⟩ := Submodule.mem_one.1 (key.2 ⟨_, h, by
      rw [smul_eq_mul, mul_comm y, inv_mul_cancel_left₀ aux_sym_8036]⟩ b hb)
    have : (Algebra.trace k⟮t⟯ K (y * b) : K) = a := by
      rw [← Algebra.traceForm_apply, ← e]; rfl
    exact this ▸ ha


theorem aux_lem_88 {t f : K} : f ∈ aux_sym_354 k t ↔ IsIntegral (Algebra.adjoin k {t}) f := Iff.rfl

theorem aux_mem_lem_952 (t : K) : t ∈ aux_sym_354 k t :=
  aux_lem_88.2 (isIntegral_algebraMap (x := (⟨t, Algebra.self_mem_adjoin_singleton k t⟩ :
    Algebra.adjoin k {t})))

def aux_decl_122 {t : K} (ht : Transcendental k t) (x : K) : k[X][X] :=
  (minpoly (Algebra.adjoin k {t}) x).map
    ((Polynomial.algEquivOfTranscendental k t ht).symm : Algebra.adjoin k {t} →+* k[X])

theorem poly_ring_hom_lem {t : K} (ht : Transcendental k t) :
    (aeval t).toRingHom.comp
      ((Polynomial.algEquivOfTranscendental k t ht).symm : Algebra.adjoin k {t} →+* k[X]) =
      algebraMap (Algebra.adjoin k {t}) K := by
  ext a
  have h := congrArg Subtype.val ((Polynomial.algEquivOfTranscendental k t ht).apply_symm_apply a)
  rw [Polynomial.algEquivOfTranscendental_apply] at h
  rw [Polynomial.aeval_subalgebra_coe] at h
  exact h

theorem poly_ring_hom_lem_3 {t : K} (ht : Transcendental k t) (x : K) (p : (Algebra.adjoin k {t})[X]) :
    aevalAeval t x (p.map
      ((Polynomial.algEquivOfTranscendental k t ht).symm : Algebra.adjoin k {t} →+* k[X])) =
      aeval x p := by
  rw [aux_eq_lem_6292, eval₂_map, poly_ring_hom_lem, aeval_def]

theorem aux_sym_2626 (aux_sym_8325 : finrankLinearMapDef_2) (aux_sym_7916 : subringDef_28) (gen : AuxNs321) (jac : polyFinrankDef)
    [PerfectField k] (hK : auxDef_145 k K) {t : K} [FiniteDimensional k⟮t⟯ K]
    (ht : auxDef_12956 k t)
    (W : ValuationSubring K) (hW : Over k W) (h_step_26790 : t ∈ W) :
    ∃ x d u : K, u ∈ Algebra.adjoin k {t, x} ∧ W.valuation u = 1 ∧
      (∀ b ∈ aux_sym_354 k t, u * b ∈ Algebra.adjoin k {t, x}) ∧
      Algebra.adjoin k {t, x} ≤ aux_sym_354 k t ∧
      (∀ s : K, s • KaehlerDifferential.D k K t ∈ submoduleDef_49 k (W : Set K) ↔ s * d ∈ W) ∧
      ∀ y : K, (∀ b ∈ Algebra.adjoin k {t, x},
        (Algebra.trace k⟮t⟯ K (y * b) : K) ∈ Algebra.adjoin k {t}) ↔
          y * d ∈ Algebra.adjoin k {t, x} := by
  have h_step_6691 := aux_sym_8325 k K hK t ht.1
  obtain ⟨hB, -, -⟩ := h_step_6691.1
  have hsep := ht.2
  have h_step_41714 : (aux_sym_354 k t : Set K) ⊆ W := (h_step_6691.2.1 W hW).2 h_step_26790
  have h_step_53608 := aux_sym_7916 K (aux_sym_354 k t).toSubring hB.fld_1644 hB.fraction
  obtain ⟨x, hxB, u, hu, aux_sym_6589, aux_sym_1520⟩ := gen k K hK t W ht hW h_step_26790
  have hxi : IsIntegral (Algebra.adjoin k {t}) x := aux_lem_88.1 hxB
  have hle : Algebra.adjoin k {t, x} ≤ aux_sym_354 k t := by
    rw [Algebra.adjoin_le_iff]
    rintro z (rfl | rfl)
    · exact aux_mem_lem_952 z
    · exact hxB
  have h_step_10291 : IsAlgebraic k⟮t⟯ x := (Algebra.IsIntegral.isIntegral x).isAlgebraic
  have hsub : ∀ z ∈ Algebra.adjoin k {t, x}, z ∈ k⟮t⟯⟮x⟯ := by
    intro z hz
    rw [← mem_toSubalgebra, adjoin_simple_toSubalgebra_of_isAlgebraic h_step_10291]
    have : Algebra.adjoin k {t, x} ≤ (Algebra.adjoin k⟮t⟯ {x}).restrictScalars k := by
      rw [Algebra.adjoin_le_iff]
      rintro z (rfl | rfl)
      · have := Subalgebra.algebraMap_mem (Algebra.adjoin k⟮z⟯ {x}) (AdjoinSimple.gen k z)
        rwa [AdjoinSimple.algebraMap_gen] at this
      · exact (Subalgebra.mem_restrictScalars k).2 (Algebra.subset_adjoin (Set.mem_singleton _))
    exact this hz
  have h_step_16375 : k⟮t⟯⟮x⟯ = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have := hB.fraction
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := aux_sym_354 k t) y
    have hu0 : u ≠ 0 := by rintro rfl; simp at aux_sym_6589
    have e : (algebraMap (aux_sym_354 k t) K a) / (algebraMap (aux_sym_354 k t) K b) =
        (u * a) / (u * b) := by rw [mul_div_mul_left _ _ hu0]; rfl
    rw [e]
    exact div_mem (hsub _ (aux_sym_1520 _ a.2)) (hsub _ (aux_sym_1520 _ b.2))
  have htop : Algebra.adjoin k⟮t⟯ {x} = ⊤ := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic h_step_10291, h_step_16375, top_toSubalgebra]
  have := aux_decl_184 ht.1
  have aux_sym_8921 : (aux_decl_122 ht.1 x).natDegree = Module.finrank k⟮t⟯ K := by
    rw [aux_decl_122, (minpoly.monic hxi).natDegree_map, ← finrank_top', ← h_step_16375,
      adjoin.finrank (Algebra.IsIntegral.isIntegral x),
      minpoly.isIntegrallyClosed_eq_field_fractions' k⟮t⟯ hxi, (minpoly.monic hxi).natDegree_map]
  have hloc : ∀ y ∈ W, ∃ u ∈ Algebra.adjoin k {t, x}, W.valuation u = 1 ∧
      u * y ∈ Algebra.adjoin k {t, x} := by
    intro y hy
    obtain ⟨c, h_step_30259, h_step_8070, h_step_52055⟩ := (h_step_53608.2.2 W h_step_41714).1 y hy
    refine ⟨u * (u * c), mul_mem hu (aux_sym_1520 c h_step_30259), by simp [aux_sym_6589, h_step_8070], ?_⟩
    rw [show u * (u * c) * y = u * (u * (c * y)) by ring]
    exact mul_mem hu (aux_sym_1520 _ h_step_52055)
  have hj := jac k K hK t x W (aux_decl_122 ht.1 x) ht hW h_step_26790 (h_step_41714 hxB) ((minpoly.monic hxi).map _) aux_sym_8921
    (by rw [aux_decl_122, poly_ring_hom_lem_3, minpoly.aeval]) hloc
  refine ⟨x, aeval x (derivative (minpoly (Algebra.adjoin k {t}) x)), u, hu, aux_sym_6589, aux_sym_1520, hle,
    fun s => ?_, aux_decl_153 ht.1 hxi htop⟩
  rw [hj, aux_decl_122, derivative_map, poly_ring_hom_lem_3]

theorem aux_lem_29753 (B : Subalgebra k K) [IsDedekindDomain B] [IsFractionRing B K]
    (hint : ∀ f : K, (∀ W : ValuationSubring K, (B : Set K) ⊆ W → f ∈ W) → f ∈ B) (I : Ideal B)
    (h : ∀ W : ValuationSubring K, (B : Set K) ⊆ W → ∃ b ∈ I, W.valuation (b : K) = 1) :
    I = ⊤ := by
  by_contra aux_sym_8036
  have hbot : I ≠ ⊥ := by
    obtain ⟨b, hb, aux_sym_6589⟩ := h ⊤ (fun _ _ => trivial)
    intro h0
    rw [h0, Ideal.mem_bot] at hb
    simp [hb] at aux_sym_6589
  have aux_sym_5952 : ¬ ((I : FractionalIdeal (nonZeroDivisors B) K)⁻¹ ≤ 1) := by
    intro hle
    have : (1 : FractionalIdeal (nonZeroDivisors B) K) ≤ I := by
      calc (1 : FractionalIdeal (nonZeroDivisors B) K)
          = I * (I : FractionalIdeal (nonZeroDivisors B) K)⁻¹ :=
            (FractionalIdeal.coe_ideal_mul_inv I hbot).symm
        _ ≤ I * 1 := by gcongr
        _ = I := mul_one _
    exact aux_sym_8036 (by
      rw [← Ideal.one_eq_top, ← FractionalIdeal.coeIdeal_eq_one (K := K)]
      exact le_antisymm FractionalIdeal.coeIdeal_le_one this)
  obtain ⟨f, h_step_23171, hf1⟩ := SetLike.not_le_iff_exists.1 aux_sym_5952
  have hfB : f ∉ B := fun hfB => hf1 ((FractionalIdeal.mem_one_iff _).2 ⟨⟨f, hfB⟩, rfl⟩)
  apply hfB
  apply hint
  intro W hW
  obtain ⟨b, hb, aux_sym_6589⟩ := h W hW
  have hfb : f * b ∈ (1 : FractionalIdeal (nonZeroDivisors B) K) :=
    (FractionalIdeal.mem_inv_iff (FractionalIdeal.coeIdeal_ne_zero.2 hbot)).1 h_step_23171 _
      ((FractionalIdeal.mem_coeIdeal _).2 ⟨b, hb, rfl⟩)
  obtain ⟨c, hc⟩ := (FractionalIdeal.mem_one_iff _).1 hfb
  have h_step_37944 : f * b ∈ W := hc ▸ hW c.2
  rw [← ValuationSubring.valuation_le_one_iff] at h_step_37944 ⊢
  rwa [map_mul, aux_sym_6589, mul_one] at h_step_37944

theorem aux_decl_21 : auxDef_10932 := by
  intro _ sep aux_sym_8325 aux_sym_7916 gen jac k K _ _ _ _ hK t s ht
  have h_step_6691 := aux_sym_8325 k K hK t ht.1
  obtain ⟨hB, -, -⟩ := h_step_6691.1
  have := hB.fld_1644
  have := hB.fraction
  have : FiniteDimensional k⟮t⟯ K := (sep k K hK).1 t ht.1
  have h_step_53608 := aux_sym_7916 K (aux_sym_354 k t).toSubring hB.fld_1644 hB.fraction
  have h_step_41714 : ∀ W : ValuationSubring K, (aux_sym_354 k t : Set K) ⊆ W → Over k W ∧ t ∈ W :=
    fun W hW => ⟨fun c => hW (Subalgebra.algebraMap_mem _ c), hW (aux_mem_lem_952 t)⟩
  constructor
  · intro hs W hW h_step_26790
    obtain ⟨x, d, u, -, -, -, hle, aux_sym_4336, h_step_9816⟩ := aux_sym_2626 aux_sym_8325 aux_sym_7916 gen jac hK ht W hW h_step_26790
    rw [aux_sym_4336]
    exact (h_step_6691.2.1 W hW).2 h_step_26790 (hle ((h_step_9816 s).1 fun b hb => hs b (hle hb)))
  · intro h
    let I : Ideal (aux_sym_354 k t) :=
      { carrier := {b | ∀ f ∈ aux_sym_354 k t,
          (Algebra.trace k⟮t⟯ K (s * ((b : K) * f)) : K) ∈ Algebra.adjoin k {t}}
        add_mem' := fun {a b} ha hb f hf => by
          simp only [Subalgebra.coe_add, add_mul, mul_add, map_add,
            IntermediateField.coe_add]
          exact add_mem (ha f hf) (hb f hf)
        zero_mem' := fun f _ => by simp
        smul_mem' := fun c b hb f hf => by
          have := hb _ (mul_mem c.2 hf)
          simp only [smul_eq_mul, Subalgebra.coe_mul]
          rwa [show (c : K) * b * f = b * (c * f) by ring] }
    have hI : I = ⊤ := by
      refine aux_lem_29753 (aux_sym_354 k t) (fun f hf => h_step_53608.1 _ le_rfl f hf) I fun W hW => ?_
      obtain ⟨h_step_15942, h_step_26790⟩ := h_step_41714 W hW
      obtain ⟨x, d, u, hu, aux_sym_6589, aux_sym_1520, hle, aux_sym_4336, h_step_9816⟩ := aux_sym_2626 aux_sym_8325 aux_sym_7916 gen jac hK ht W h_step_15942 h_step_26790
      obtain ⟨c, h_step_30259, h_step_8070, hc⟩ := (h_step_53608.2.2 W hW).1 _ ((aux_sym_4336 s).1 (h W h_step_15942 h_step_26790))
      have h1 : u * c * s * d ∈ Algebra.adjoin k {t, x} := by
        rw [show u * c * s * d = u * (c * (s * d)) by ring]
        exact aux_sym_1520 _ hc
      have h2 := (h_step_9816 (u * c * s)).2 h1
      refine ⟨⟨u * u * c, mul_mem (mul_mem (hle hu) (hle hu)) h_step_30259⟩, fun f hf => ?_, ?_⟩
      · have := h2 _ (aux_sym_1520 f hf)
        rwa [show u * c * s * (u * f) = s * (u * u * c * f) by ring] at this
      · simp [aux_sym_6589, h_step_8070]
    intro f hf
    have h1 : (1 : aux_sym_354 k t) ∈ I := hI ▸ Submodule.mem_top
    simpa using h1 f hf

end AuxNs4559

theorem AuxNs4559 : auxDef_10932 := AuxNs4559.aux_decl_21

end aux_sym_5167.AuxNs2369
