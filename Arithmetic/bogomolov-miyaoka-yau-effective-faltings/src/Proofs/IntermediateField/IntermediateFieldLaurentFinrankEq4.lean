import Proofs.General.AuxDefs40

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs561

open IntermediateField
open scoped LaurentSeries

variable {k K K' : Type} [Field k] [Field K] [Field K'] [Algebra k K] [Algebra k K']

theorem of_alg_hom_lem (e : K ≃ₐ[k] K') (φ : K) :
    IntermediateField.map (e : K →ₐ[k] K') k⟮φ⟯ = k⟮e φ⟯ := by
  rw [IntermediateField.adjoin_map, Set.image_singleton]
  rfl

theorem of_alg_hom_lem_48 (e : K ≃ₐ[k] K') (φ : K) [FiniteDimensional k⟮φ⟯ K] :
    FiniteDimensional k⟮e φ⟯ K' := by
  let i : k⟮φ⟯ ≃+* k⟮e φ⟯ := ((IntermediateField.equivMap k⟮φ⟯ (e : K →ₐ[k] K')).trans
    (IntermediateField.equivOfEq (of_alg_hom_lem e φ))).toRingEquiv
  exact Module.Finite.of_equiv_equiv i e.toRingEquiv (by ext x; rfl)

theorem finrank_eq_lem_70 (e : K ≃ₐ[k] K') (φ : K) :
    Module.finrank k⟮e φ⟯ K' = Module.finrank k⟮φ⟯ K := by
  let i : k⟮φ⟯ ≃+* k⟮e φ⟯ := ((IntermediateField.equivMap k⟮φ⟯ (e : K →ₐ[k] K')).trans
    (IntermediateField.equivOfEq (of_alg_hom_lem e φ))).toRingEquiv
  exact (Algebra.finrank_eq_of_equiv_equiv i e.toRingEquiv (by ext x; rfl)).symm

theorem iff_of_alg_hom_lem_14 (e : K ≃ₐ[k] K') (φ : K) :
    FiniteDimensional k⟮e φ⟯ K' ↔ FiniteDimensional k⟮φ⟯ K := by
  constructor
  · intro h
    have := of_alg_hom_lem_48 e.symm (e φ)
    rw [AlgEquiv.symm_apply_apply] at this
    exact this
  · intro h
    exact of_alg_hom_lem_48 e φ

theorem aux_iff_lem_63 (e : K ≃ₐ[k] K') (φ : K) :
    Transcendental k (e φ) ↔ Transcendental k φ :=
  (isAlgebraic_algHom_iff e.toAlgHom e.injective).not

theorem aux_iff_lem_1274 (e : K ≃ₐ[k] K') (φ : K) :
    e φ ∈ (algebraMap k K').range ↔ φ ∈ (algebraMap k K).range := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, e.injective (by rw [e.commutes, ha])⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a, (e.commutes a).symm⟩

theorem aux_lem_5669 (e : K ≃ₐ[k] K') (x f : K) (h : IsIntegral (Algebra.adjoin k {x}) f) :
    IsIntegral (Algebra.adjoin k {e x}) (e f) := by
  have hmem : ∀ y : Algebra.adjoin k {x}, e y ∈ Algebra.adjoin k {e x} := by
    intro y
    rw [show Algebra.adjoin k {e x} = (Algebra.adjoin k {x}).map e.toAlgHom by
      rw [← Algebra.adjoin_image, Set.image_singleton]; rfl]
    exact ⟨y, y.2, rfl⟩
  let φ' := (e.toAlgHom.comp (Algebra.adjoin k {x}).val).codRestrict _ hmem
  exact IsIntegral.map_of_comp_eq (φ' : Algebra.adjoin k {x} →+* Algebra.adjoin k {e x})
    (e : K →+* K') (by ext y; rfl) h

theorem of_alg_hom_lem_21 (e : K ≃ₐ[k] K') (φ : K) (m : ℕ) :
    (e : K → K') '' {f | IsIntegral (Algebra.adjoin k {φ}) f ∧
      IsIntegral (Algebra.adjoin k {φ⁻¹}) (f / φ ^ m)} =
    {f | IsIntegral (Algebra.adjoin k {e φ}) f ∧
      IsIntegral (Algebra.adjoin k {(e φ)⁻¹}) (f / e φ ^ m)} := by
  ext f'
  constructor
  · rintro ⟨f, ⟨h1, h2⟩, rfl⟩
    refine ⟨aux_lem_5669 e φ f h1, ?_⟩
    have := aux_lem_5669 e φ⁻¹ (f / φ ^ m) h2
    rw [map_inv₀, map_div₀, map_pow] at this
    exact this
  · rintro ⟨h1, h2⟩
    refine ⟨e.symm f', ⟨?_, ?_⟩, by simp⟩
    · have := aux_lem_5669 e.symm (e φ) f' h1
      rw [AlgEquiv.symm_apply_apply] at this
      exact this
    · have := aux_lem_5669 e.symm (e φ)⁻¹ (f' / e φ ^ m) h2
      rw [map_inv₀, map_div₀, map_pow, AlgEquiv.symm_apply_apply] at this
      exact this

theorem eq_of_alg_hom_lem_160 (e : K ≃ₐ[k] K') (φ : K) (m : ℕ) :
    aux_sym_1962 k (e φ) m = (aux_sym_1962 k φ m).map e.toLinearEquiv.toLinearMap := by
  unfold aux_sym_1962
  rw [Submodule.map_span]
  congr 1
  exact (of_alg_hom_lem_21 e φ m).symm

theorem finrank_eq_of_alg_hom_lem_7 (e : K ≃ₐ[k] K') (φ : K) (m : ℕ) :
    Module.finrank k (aux_sym_1962 k (e φ) m) = Module.finrank k (aux_sym_1962 k φ m) := by
  rw [eq_of_alg_hom_lem_160 e φ m, LinearEquiv.finrank_map_eq]

theorem aux_lem_20361 (e : K ≃ₐ[k] K') (g : ℕ) (h : auxDef_11259 k K' g) : auxDef_11259 k K g := by
  obtain ⟨⟨φ', hφ'⟩, h2⟩ := h
  refine ⟨⟨e.symm φ', fun hm => hφ' ?_⟩, fun φ hφ => ?_⟩
  · simpa using (aux_iff_lem_1274 e (e.symm φ')).2 hm
  · obtain ⟨ht, hf, aux_sym_398⟩ := h2 (e φ) (fun hm => hφ ((aux_iff_lem_1274 e φ).1 hm))
    refine ⟨(aux_iff_lem_63 e φ).1 ht, (iff_of_alg_hom_lem_14 e φ).1 hf, ?_⟩
    filter_upwards [aux_sym_398] with m hm
    rwa [finrank_eq_of_alg_hom_lem_7, finrank_eq_lem_70] at hm

def ringHomAlgHomComapDef (e : K ≃ₐ[k] K') (V' : ValuationSubring K') : V'.comap (e : K →+* K') →+* V' where
  toFun x := ⟨e x, x.2⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

theorem ring_hom_comap_mem_of_alg_hom_lem (e : K ≃ₐ[k] K') (V' : ValuationSubring K') (y : V') :
    e.symm y.1 ∈ V'.comap (e : K →+* K') := by
  rw [ValuationSubring.mem_comap]
  simp

theorem eq_of_alg_hom_lem_25 (e : K ≃ₐ[k] K') (V' : ValuationSubring K') (y : V') :
    ringHomAlgHomComapDef e V' ⟨e.symm y.1, ring_hom_comap_mem_of_alg_hom_lem e V' y⟩ = y := by
  ext
  simp [ringHomAlgHomComapDef]

theorem surjective_of_alg_hom_lem (e : K ≃ₐ[k] K') (V' : ValuationSubring K') :
    Function.Surjective (ringHomAlgHomComapDef e V') := by
  intro y
  exact ⟨_, eq_of_alg_hom_lem_25 e V' y⟩

theorem alg_hom_eq_lem_18 (e : K ≃ₐ[k] K') (V' : ValuationSubring K') :
    ringHomAlgHomComapDef e V' '' {f | f.1 ∈ (algebraMap k K).range} = {f | f.1 ∈ (algebraMap k K').range} := by
  ext f'
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact (aux_iff_lem_1274 e f.1).2 hf
  · rintro ⟨a, ha⟩
    refine ⟨⟨algebraMap k K a, ?_⟩, ⟨a, rfl⟩, ?_⟩
    · rw [ValuationSubring.mem_comap]
      simp [ha]
    · ext
      simp [ringHomAlgHomComapDef, ha]

theorem of_alg_hom_lem_159 (e : K ≃ₐ[k] K') (g : ℕ) (w : AbsoluteValue k ℝ) (h : finrankRingHomAlgHomDef K' g w) :
    finrankRingHomAlgHomDef K g w := by
  obtain ⟨V', κ, L, _, _, _, ρ', φ', hw, hs, hc, hg, hφ, hd⟩ := h
  refine ⟨V'.comap (e : K →+* K'), κ, L, inferInstance, inferInstance, inferInstance,
    ρ'.comp (ringHomAlgHomComapDef e V'), ⟨e.symm φ'.1, ring_hom_comap_mem_of_alg_hom_lem e V' φ'⟩, fun a => ?_,
    hs.comp (surjective_of_alg_hom_lem e V'), ?_, hg, ?_, ?_⟩
  · rw [ValuationSubring.mem_comap, ← hw a]
    simp
  · rw [RingHom.coe_comp, Set.image_comp, alg_hom_eq_lem_18, hc]
  · rwa [RingHom.comp_apply, eq_of_alg_hom_lem_25]
  · rw [RingHom.comp_apply, eq_of_alg_hom_lem_25, hd, ← finrank_eq_lem_70 e, AlgEquiv.apply_symm_apply]

theorem alg_hom_lt_of_laurent_lem_3 (e : K ≃ₐ[k] K') (j : K' →ₐ[k] k⸨X⸩) :
    (e : K → K') '' {f | ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) →
      (∃ y ∈ P, ((j.comp (e : K →ₐ[k] K')) y).order < 0) → f ∈ P} =
    {f | ∀ P : ValuationSubring K', (∀ a, algebraMap k K' a ∈ P) →
      (∃ y ∈ P, (j y).order < 0) → f ∈ P} := by
  ext f'
  constructor
  · rintro ⟨f, hf, rfl⟩ P' hP' ⟨y', h_step_49800, hy'⟩
    have := hf (P'.comap (e : K →+* K'))
      (fun a => by rw [ValuationSubring.mem_comap]; simpa using hP' a)
      ⟨e.symm y', by rw [ValuationSubring.mem_comap]; simpa using h_step_49800, by simpa using hy'⟩
    rwa [ValuationSubring.mem_comap] at this
  · intro hf'
    refine ⟨e.symm f', ?_, by simp⟩
    rintro P hP ⟨y, h_step_49800, hy⟩
    have := hf' (P.comap (e.symm : K' →+* K))
      (fun a => by rw [ValuationSubring.mem_comap]; simpa using hP a)
      ⟨e y, by rw [ValuationSubring.mem_comap]; simpa using h_step_49800, by simpa using hy⟩
    rw [ValuationSubring.mem_comap] at this
    simpa using this

end AuxNs561

theorem AuxNs561 : auxDef_181 := by
  intro k K K' _ _ _ _ _ e g
  refine ⟨AuxNs561.aux_lem_20361 e g, fun w => AuxNs561.of_alg_hom_lem_159 e g w, fun j => ?_⟩
  unfold regularOff_2
  congr 1
  rw [← AuxNs561.alg_hom_lt_of_laurent_lem_3 e j, ← Set.image_comp]
  rfl

end aux_sym_5167.AuxNs2369
