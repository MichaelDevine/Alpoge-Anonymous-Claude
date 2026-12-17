import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly134
import Proofs.IntermediateField.IntermediateFieldDerivationPolyEq18

noncomputable section
namespace aux_sym_4781.AuxNs4211
open aux_sym_5167 aux_sym_5167.AuxNs5932
open NumberField Polynomial IntermediateField Module aux_sym_5167.D
open scoped IntermediateField.algebraAdjoinAdjoin

section h_step_48342
variable {R : Type*} [CommRing R]

private def mvpolyPolyRingHomDef_15 : R[X][X] →+* MvPolynomial (Fin 2) R :=
  eval₂RingHom (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)

private def mvpolyPolyRingHomDef_9 : MvPolynomial (Fin 2) R ≃+* R[X][X] :=
  RingEquiv.ofRingHom (MvPolynomial.eval₂Hom ((C : R[X] →+* R[X][X]).comp C) ![C X, X]) mvpolyPolyRingHomDef_15
    (by
      refine ringHom_ext' (ringHom_ext (fun a => ?_) ?_) ?_ <;> simp [mvpolyPolyRingHomDef_15])
    (by
      refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
      · simp [mvpolyPolyRingHomDef_15]
      · fin_cases i <;> simp [mvpolyPolyRingHomDef_15])

private theorem eq_of_mvpoly_lem_194 (G : MvPolynomial (Fin 2) R) : mvpolyPolyRingHomDef_9 G = aux_sym_7834 G := rfl

end h_step_48342

variable {Ω : Type} [Field Ω] [Algebra aux_sym_4014 Ω]

private theorem mvpoly_eval_lem_26 (x y : Ω) (G : MvPolynomial (Fin 2) aux_sym_4014) :
    (aux_sym_7834 G).eval₂ (aeval x).toRingHom y = MvPolynomial.aeval ![x, y] G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [aux_sym_7834]
  | add p q hp hq => simp_all [aux_sym_7834]
  | mul_X p i hp => fin_cases i <;> simp_all [aux_sym_7834]

private theorem finrank_eq_lem_19 (F : MvPolynomial (Fin 2) aux_sym_4014) (x y : Ω) (hx : Transcendental aux_sym_4014 x)
    (hF : MvPolynomial.aeval ![x, y] F = 0) (hirr : Irreducible F) :
    IsIntegral aux_sym_4014⟮x⟯ y ∧ finrank aux_sym_4014⟮x⟯ aux_sym_4014⟮x⟯⟮y⟯ = (aux_sym_7834 F).natDegree := by
  have : UniqueFactorizationMonoid (Algebra.adjoin aux_sym_4014 {x}) := hx.uniqueFactorizationMonoid_adjoin
  let e := algEquivOfTranscendental aux_sym_4014 x hx
  let φ := (aux_sym_7834 F).map (e : aux_sym_4014[X] →+* Algebra.adjoin aux_sym_4014 {x})
  have h_step_19684 : Irreducible φ := by
    rw [show φ = mapEquiv e.toRingEquiv (aux_sym_7834 F) from rfl, MulEquiv.irreducible_iff,
      ← eq_of_mvpoly_lem_194, MulEquiv.irreducible_iff]
    exact hirr
  have h_step_55796 : φ.natDegree = (aux_sym_7834 F).natDegree := natDegree_map_eq_of_injective e.injective _
  have hF' := hF
  rw [← mvpoly_eval_lem_26] at hF'
  have aux_sym_8921 : (aux_sym_7834 F).natDegree ≠ 0 := by
    intro h0
    rw [eq_C_of_natDegree_eq_zero h0, eval₂_C] at hF'
    have hc : (aux_sym_7834 F).coeff 0 = 0 := transcendental_iff_injective.1 hx (by simpa using hF')
    apply hirr.ne_zero
    apply mvpolyPolyRingHomDef_9.injective
    rw [eq_of_mvpoly_lem_194, map_zero, eq_C_of_natDegree_eq_zero h0, hc, map_zero]
  have hprim : φ.IsPrimitive := h_step_19684.isPrimitive (by rwa [h_step_55796])
  let ψ := φ.map (algebraMap (Algebra.adjoin aux_sym_4014 {x}) aux_sym_4014⟮x⟯)
  have h_step_21077 : Irreducible ψ := (hprim.irreducible_iff_irreducible_map_fraction_map
      (K := aux_sym_4014⟮x⟯)).1 h_step_19684
  have h_step_6487 : ψ.natDegree = (aux_sym_7834 F).natDegree := by
    rw [natDegree_map_eq_of_injective (IsFractionRing.injective _ aux_sym_4014⟮x⟯), h_step_55796]
  have hcomp : ((algebraMap aux_sym_4014⟮x⟯ Ω).comp (algebraMap (Algebra.adjoin aux_sym_4014 {x}) aux_sym_4014⟮x⟯)).comp
      (e : aux_sym_4014[X] →+* Algebra.adjoin aux_sym_4014 {x}) = (aeval x).toRingHom := by
    refine ringHom_ext (fun a => ?_) ?_ <;> simp [e]
  have aux_sym_5102 : aeval y ψ = 0 := by
    rw [aeval_def, eval₂_map, eval₂_map, hcomp]
    exact hF'
  have hint : IsIntegral aux_sym_4014⟮x⟯ y := (show IsAlgebraic aux_sym_4014⟮x⟯ y from
      ⟨ψ, h_step_21077.ne_zero, aux_sym_5102⟩).isIntegral
  refine ⟨hint, ?_⟩
  rw [adjoin.finrank hint, ← minpoly.eq_of_irreducible h_step_21077 aux_sym_5102,
    natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.2 h_step_21077.ne_zero)), h_step_6487]

theorem aux_lem_32638 (F : MvPolynomial (Fin 2) aux_sym_4014) (x y : Ω) (e : aux_sym_4014) (hx : Transcendental aux_sym_4014 x)
    (hgen : aux_sym_4014⟮x, y⟯ = ⊤) (hF : MvPolynomial.aeval ![x, y] F = 0) (hirr : Irreducible F) :
    ∃ C : AuxStruct209 Ω, C.t = (x - algebraMap aux_sym_4014 Ω e)⁻¹ ∧ C.aux_sym_327 = (aux_sym_7834 F).natDegree := by
  set t := (x - algebraMap aux_sym_4014 Ω e)⁻¹
  have hxt : x = t⁻¹ + algebraMap aux_sym_4014 Ω e := by simp [t]
  have heq : aux_sym_4014⟮t⟯ = aux_sym_4014⟮x⟯ := by
    refine le_antisymm (adjoin_simple_le_iff.2 ?_) (adjoin_simple_le_iff.2 ?_)
    · exact inv_mem (sub_mem (mem_adjoin_simple_self aux_sym_4014 x) (IntermediateField.algebraMap_mem _ e))
    · rw [hxt]
      exact add_mem (inv_mem (mem_adjoin_simple_self aux_sym_4014 t)) (IntermediateField.algebraMap_mem _ e)
  have aux_sym_6778 : Transcendental aux_sym_4014 t := fun h => hx
      (by rw [hxt]; exact h.inv.add (isAlgebraic_algebraMap e))
  obtain ⟨hint, aux_sym_8921⟩ := finrank_eq_lem_19 F x y hx hF hirr
  have htop : aux_sym_4014⟮x⟯⟮y⟯ = ⊤ := by
    rw [← restrictScalars_eq_top_iff (K := aux_sym_4014), adjoin_simple_adjoin_simple, hgen]
  have h_step_50517 : FiniteDimensional aux_sym_4014⟮x⟯ Ω := by
    have := adjoin.finiteDimensional hint
    rw [htop] at this
    exact topEquiv.toLinearEquiv.finiteDimensional
  have h_step_54430 : finrank aux_sym_4014⟮x⟯ Ω = (aux_sym_7834 F).natDegree := by rw [← finrank_top', ← htop, aux_sym_8921]
  have hfin : FiniteDimensional aux_sym_4014⟮t⟯ Ω := by rw [heq]; exact h_step_50517
  have hrank : finrank aux_sym_4014⟮t⟯ Ω = (aux_sym_7834 F).natDegree := by rw [heq]; exact h_step_54430
  have : aux_sym_6463.V.aux_sym_6047 aux_sym_4014 Ω := ⟨⟨t, aux_sym_6778, hfin⟩⟩
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap aux_sym_4014 Ω).injective
  have hsep : aux_sym_4781.AuxNs418.auxDef_12956 aux_sym_4014 t := ⟨aux_sym_6778, inferInstance⟩
  exact ⟨⟨t, aux_sym_6778, hfin, aux_sym_4781.AuxNs418.aux_sym_1376 aux_sym_4014 t, aux_sym_4781.AuxNs418.aux_eq_lem_14274 hsep⟩,
      rfl, hrank⟩

theorem alg_hom_eq_lem_32 (x y a : Ω) (e : aux_sym_4014) (hgen : aux_sym_4014⟮x, y⟯ = ⊤) (ha : a ≠ 0)
    (hax : a ∈ aux_sym_4014⟮x⟯) :
    aux_sym_4014⟮(x - algebraMap aux_sym_4014 Ω e)⁻¹, a * y⟯ = ⊤ := by
  set L := aux_sym_4014⟮(x - algebraMap aux_sym_4014 Ω e)⁻¹, a * y⟯
  have ht : (x - algebraMap aux_sym_4014 Ω e)⁻¹ ∈ L := subset_adjoin _ _ (by simp)
  have hay : a * y ∈ L := subset_adjoin _ _ (by simp)
  have hxL : x ∈ L := by simpa using add_mem (inv_mem ht) (IntermediateField.algebraMap_mem L e)
  have h_step_4123 : a ∈ L := adjoin_simple_le_iff.2 hxL hax
  have hyL : y ∈ L := by
    have := mul_mem (inv_mem h_step_4123) hay
    rwa [← mul_assoc, inv_mul_cancel₀ ha, one_mul] at this
  rw [eq_top_iff, ← hgen, adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨hxL, hyL⟩

theorem aeval_of_poly_eval_lem (C : AuxStruct209 Ω) (p : aux_sym_4014[X][X]) (hp : p.Monic) (y₁ : Ω)
    (h : p.eval₂ (aeval C.t).toRingHom y₁ = 0) (aux_sym_8921 : p.natDegree = C.aux_sym_327)
    (hgen : aux_sym_4014⟮C.t, y₁⟯ = ⊤) :
    (p.map (aeval C.t).toRingHom).Separable := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap aux_sym_4014 Ω).injective
  let f : aux_sym_4014[X] →+* aux_sym_4014⟮C.t⟯ := (aeval (AdjoinSimple.gen aux_sym_4014 C.t)).toRingHom
  have hf : (algebraMap aux_sym_4014⟮C.t⟯ Ω).comp f = (aeval C.t).toRingHom := by
    refine ringHom_ext (fun a => ?_) ?_ <;> simp [f]
  have hq : (p.map f).Monic := hp.map f
  have aux_sym_5102 : aeval y₁ (p.map f) = 0 := by
    rw [aeval_def, eval₂_map, hf]
    exact h
  have hint : IsIntegral aux_sym_4014⟮C.t⟯ y₁ := ⟨p.map f, hq, aux_sym_5102⟩
  have htop : aux_sym_4014⟮C.t⟯⟮y₁⟯ = ⊤ := by
    rw [← restrictScalars_eq_top_iff (K := aux_sym_4014), adjoin_simple_adjoin_simple, hgen]
  have h_step_32603 : (p.map f).natDegree = (minpoly aux_sym_4014⟮C.t⟯ y₁).natDegree := by
    rw [hp.natDegree_map f, aux_sym_8921, AuxStruct209.aux_sym_327, ← adjoin.finrank hint, htop, finrank_top']
  have aux_sym_2099 : p.map f = minpoly aux_sym_4014⟮C.t⟯ y₁ :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hq (minpoly.dvd _ _ aux_sym_5102) h_step_32603.le
  rw [← hf, ← Polynomial.map_map, aux_sym_2099]
  exact (minpoly.irreducible hint).separable.map

end aux_sym_4781.AuxNs4211
