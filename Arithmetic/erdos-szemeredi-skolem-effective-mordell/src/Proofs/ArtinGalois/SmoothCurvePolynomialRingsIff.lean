import Proofs.CoreArithmetic.SmoothCurveMvpolyPolyDeg

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

namespace ArtinGaloisNs130

open IntermediateField
open scoped LaurentSeries

variable {k K K' : Type} [Field k] [Field K] [Field K'] [Algebra k K] [Algebra k K']

theorem polynomial_rings_iff_lem_2 (e : K ≃ₐ[k] K') (φ : K) :
    IntermediateField.map (e : K →ₐ[k] K') k⟮φ⟯ = k⟮e φ⟯ := by
  rw [IntermediateField.adjoin_map, Set.image_singleton]
  rfl

theorem artin_galois_finite_lem_22 (e : K ≃ₐ[k] K') (φ : K) [FiniteDimensional k⟮φ⟯ K] :
    FiniteDimensional k⟮e φ⟯ K' := by
  let i : k⟮φ⟯ ≃+* k⟮e φ⟯ := ((IntermediateField.equivMap k⟮φ⟯ (e : K →ₐ[k] K')).trans
    (IntermediateField.equivOfEq (polynomial_rings_iff_lem_2 e φ))).toRingEquiv
  exact Module.Finite.of_equiv_equiv i e.toRingEquiv (by ext x; rfl)

theorem finrank_eq_lem_280 (e : K ≃ₐ[k] K') (φ : K) :
    Module.finrank k⟮e φ⟯ K' = Module.finrank k⟮φ⟯ K := by
  let i : k⟮φ⟯ ≃+* k⟮e φ⟯ := ((IntermediateField.equivMap k⟮φ⟯ (e : K →ₐ[k] K')).trans
    (IntermediateField.equivOfEq (polynomial_rings_iff_lem_2 e φ))).toRingEquiv
  exact (Algebra.finrank_eq_of_equiv_equiv i e.toRingEquiv (by ext x; rfl)).symm

theorem artin_galois_iff_lem_316 (e : K ≃ₐ[k] K') (φ : K) :
    FiniteDimensional k⟮e φ⟯ K' ↔ FiniteDimensional k⟮φ⟯ K := by
  constructor
  · intro h
    have := artin_galois_finite_lem_22 e.symm (e φ)
    rw [AlgEquiv.symm_apply_apply] at this
    exact this
  · intro h
    exact artin_galois_finite_lem_22 e φ

theorem matrix_linear_ne_lem_2 (e : K ≃ₐ[k] K') (φ : K) :
    Transcendental k (e φ) ↔ Transcendental k φ :=
  (isAlgebraic_algHom_iff e.toAlgHom e.injective).not

theorem mvpoly_poly_eq_lem_1552 (e : K ≃ₐ[k] K') (φ : K) :
    e φ ∈ (algebraMap k K').range ↔ φ ∈ (algebraMap k K).range := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, e.injective (by rw [e.commutes, ha])⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a, (e.commutes a).symm⟩

theorem artin_galois_prop_lem_536 (e : K ≃ₐ[k] K') (x f : K) (h : IsIntegral (Algebra.adjoin k {x}) f) :
    IsIntegral (Algebra.adjoin k {e x}) (e f) := by
  have hmem : ∀ y : Algebra.adjoin k {x}, e y ∈ Algebra.adjoin k {e x} := by
    intro y
    rw [show Algebra.adjoin k {e x} = (Algebra.adjoin k {x}).map e.toAlgHom by
      rw [← Algebra.adjoin_image, Set.image_singleton]; rfl]
    exact ⟨y, y.2, rfl⟩
  let φ' := (e.toAlgHom.comp (Algebra.adjoin k {x}).val).codRestrict _ hmem
  exact IsIntegral.map_of_comp_eq (φ' : Algebra.adjoin k {x} →+* Algebra.adjoin k {e x})
    (e : K →+* K') (by ext y; rfl) h

theorem abs_eq_lem_126 (e : K ≃ₐ[k] K') (φ : K) (m : ℕ) :
    (e : K → K') '' {f | IsIntegral (Algebra.adjoin k {φ}) f ∧
      IsIntegral (Algebra.adjoin k {φ⁻¹}) (f / φ ^ m)} =
    {f | IsIntegral (Algebra.adjoin k {e φ}) f ∧
      IsIntegral (Algebra.adjoin k {(e φ)⁻¹}) (f / e φ ^ m)} := by
  ext f'
  constructor
  · rintro ⟨f, ⟨h1, h2⟩, rfl⟩
    refine ⟨artin_galois_prop_lem_536 e φ f h1, ?_⟩
    have := artin_galois_prop_lem_536 e φ⁻¹ (f / φ ^ m) h2
    rw [map_inv₀, map_div₀, map_pow] at this
    exact this
  · rintro ⟨h1, h2⟩
    refine ⟨e.symm f', ⟨?_, ?_⟩, by simp⟩
    · have := artin_galois_prop_lem_536 e.symm (e φ) f' h1
      rw [AlgEquiv.symm_apply_apply] at this
      exact this
    · have := artin_galois_prop_lem_536 e.symm (e φ)⁻¹ (f' / e φ ^ m) h2
      rw [map_inv₀, map_div₀, map_pow, AlgEquiv.symm_apply_apply] at this
      exact this

theorem artin_galois_eq_lem_5292 (e : K ≃ₐ[k] K') (φ : K) (m : ℕ) :
    IsSubmoduleCoeffWittLtPred k (e φ) m = (IsSubmoduleCoeffWittLtPred k φ m).map e.toLinearEquiv.toLinearMap := by
  unfold IsSubmoduleCoeffWittLtPred
  rw [Submodule.map_span]
  congr 1
  exact (abs_eq_lem_126 e φ m).symm

theorem finrank_eq_lem_352 (e : K ≃ₐ[k] K') (φ : K) (m : ℕ) :
    Module.finrank k (IsSubmoduleCoeffWittLtPred k (e φ) m) = Module.finrank k (IsSubmoduleCoeffWittLtPred k φ m) := by
  rw [artin_galois_eq_lem_5292 e φ m, LinearEquiv.finrank_map_eq]

theorem artin_galois_eq_lem_6382 (e : K ≃ₐ[k] K') (g : ℕ) (h : IsFinrankEventuallyPred k K' g) : IsFinrankEventuallyPred k K g := by
  obtain ⟨⟨φ', hφ'⟩, h2⟩ := h
  refine ⟨⟨e.symm φ', fun hm => hφ' ?_⟩, fun φ hφ => ?_⟩
  · simpa using (mvpoly_poly_eq_lem_1552 e (e.symm φ')).2 hm
  · obtain ⟨ht, hf, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := h2 (e φ) (fun hm => hφ ((mvpoly_poly_eq_lem_1552 e φ).1 hm))
    refine ⟨(matrix_linear_ne_lem_2 e φ).1 ht, (artin_galois_iff_lem_316 e φ).1 hf, ?_⟩
    filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with m hm
    rwa [finrank_eq_lem_352, finrank_eq_lem_280] at hm

def artinGaloisDef_348 (e : K ≃ₐ[k] K') (V' : ValuationSubring K') : V'.comap (e : K →+* K') →+* V' where
  toFun x := ⟨e x, x.2⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

theorem artin_galois_mem_lem_452 (e : K ≃ₐ[k] K') (V' : ValuationSubring K') (y : V') :
    e.symm y.1 ∈ V'.comap (e : K →+* K') := by
  rw [ValuationSubring.mem_comap]
  simp

theorem artin_galois_eq_lem_900 (e : K ≃ₐ[k] K') (V' : ValuationSubring K') (y : V') :
    artinGaloisDef_348 e V' ⟨e.symm y.1, artin_galois_mem_lem_452 e V' y⟩ = y := by
  ext
  simp [artinGaloisDef_348]

theorem surj_prop_lem_20 (e : K ≃ₐ[k] K') (V' : ValuationSubring K') :
    Function.Surjective (artinGaloisDef_348 e V') := by
  intro y
  exact ⟨_, artin_galois_eq_lem_900 e V' y⟩

theorem abs_mem_lem_24 (e : K ≃ₐ[k] K') (V' : ValuationSubring K') :
    artinGaloisDef_348 e V' '' {f | f.1 ∈ (algebraMap k K).range} = {f | f.1 ∈ (algebraMap k K').range} := by
  ext f'
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact (mvpoly_poly_eq_lem_1552 e f.1).2 hf
  · rintro ⟨a, ha⟩
    refine ⟨⟨algebraMap k K a, ?_⟩, ⟨a, rfl⟩, ?_⟩
    · rw [ValuationSubring.mem_comap]
      simp [ha]
    · ext
      simp [artinGaloisDef_348, ha]

theorem artin_galois_prop_lem_2210 (e : K ≃ₐ[k] K') (g : ℕ) (w : AbsoluteValue k ℝ) (h : IsFinrankSurjAbsIffPred K' g w) :
    IsFinrankSurjAbsIffPred K g w := by
  obtain ⟨V', κ, L, _, _, _, ρ', φ', hw, hs, hc, hg, hφ, hd⟩ := h
  refine ⟨V'.comap (e : K →+* K'), κ, L, inferInstance, inferInstance, inferInstance,
    ρ'.comp (artinGaloisDef_348 e V'), ⟨e.symm φ'.1, artin_galois_mem_lem_452 e V' φ'⟩, fun a => ?_,
    hs.comp (surj_prop_lem_20 e V'), ?_, hg, ?_, ?_⟩
  · rw [ValuationSubring.mem_comap, ← hw a]
    simp
  · rw [RingHom.coe_comp, Set.image_comp, abs_mem_lem_24, hc]
  · rwa [RingHom.comp_apply, artin_galois_eq_lem_900]
  · rw [RingHom.comp_apply, artin_galois_eq_lem_900, hd, ← finrank_eq_lem_280 e, AlgEquiv.apply_symm_apply]

theorem abs_exists_lem_266 (e : K ≃ₐ[k] K') (j : K' →ₐ[k] k⸨X⸩) :
    (e : K → K') '' {f | ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) →
      (∃ y ∈ P, ((j.comp (e : K →ₐ[k] K')) y).order < 0) → f ∈ P} =
    {f | ∀ P : ValuationSubring K', (∀ a, algebraMap k K' a ∈ P) →
      (∃ y ∈ P, (j y).order < 0) → f ∈ P} := by
  ext f'
  constructor
  · rintro ⟨f, hf, rfl⟩ P' hP' ⟨y', h_step_hyp_56252, hy'⟩
    have := hf (P'.comap (e : K →+* K'))
      (fun a => by rw [ValuationSubring.mem_comap]; simpa using hP' a)
      ⟨e.symm y', by rw [ValuationSubring.mem_comap]; simpa using h_step_hyp_56252, by simpa using hy'⟩
    rwa [ValuationSubring.mem_comap] at this
  · intro hf'
    refine ⟨e.symm f', ?_, by simp⟩
    rintro P hP ⟨y, h_step_hyp_56252, hy⟩
    have := hf' (P.comap (e.symm : K' →+* K))
      (fun a => by rw [ValuationSubring.mem_comap]; simpa using hP a)
      ⟨e y, by rw [ValuationSubring.mem_comap]; simpa using h_step_hyp_56252, by simpa using hy⟩
    rw [ValuationSubring.mem_comap] at this
    simpa using this

end ArtinGaloisNs130

theorem ArtinGaloisNs130 : IsMatrixLinearExistsPred6 := by
  intro k K K' _ _ _ _ _ e g
  refine ⟨ArtinGaloisNs130.artin_galois_eq_lem_6382 e g, fun w => ArtinGaloisNs130.artin_galois_prop_lem_2210 e g w, fun j => ?_⟩
  unfold regularOff
  congr 1
  rw [← ArtinGaloisNs130.abs_exists_lem_266 e j, ← Set.image_comp]
  rfl

end Arithmetic2.SmoothCurve
