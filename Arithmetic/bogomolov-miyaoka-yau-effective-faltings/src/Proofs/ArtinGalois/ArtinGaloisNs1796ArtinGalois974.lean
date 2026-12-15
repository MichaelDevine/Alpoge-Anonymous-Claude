import Proofs.PolynomialRings.ArtinGaloisNs2148Flat

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148.ArtinGaloisNs1796

open Polynomial IntermediateField

variable {k F k' : Type} [Field k] [Field F] [Algebra k F] [Field k']

theorem artin_galois_prop_lem_974 (x : F) (hx : Transcendental k x)
    (hfin : FiniteDimensional (adjoin k {x}) F) :
    letI := (aeval x : k[X] →ₐ[k] F).toRingHom.toAlgebra
    Algebra.IsAlgebraic k[X] F := by
  let _ := (aeval x : k[X] →ₐ[k] F).toRingHom.toAlgebra
  set K0 := adjoin k {x}
  let x0 : K0 := ⟨x, mem_adjoin_simple_self k x⟩
  let _ : Algebra k[X] K0 := (aeval x0 : k[X] →ₐ[k] K0).toRingHom.toAlgebra
  have hT : IsScalarTower k[X] K0 F := IsScalarTower.of_algebraMap_eq fun p => by
    change aeval x p = ((aeval x0 p : K0) : F)
    rw [← Subalgebra.aeval_coe]
  have : Algebra.IsAlgebraic k[X] K0 := ⟨fun y => by
    obtain ⟨r, s, hy⟩ := (mem_adjoin_simple_iff k (y : F)).1 y.2
    by_cases hs : s = 0
    · have : y = 0 := by
        apply Subtype.ext
        simp [hy, hs]
      rw [this]
      exact isAlgebraic_zero
    · have hs' : aeval x s ≠ 0 := fun h => hx ⟨s, hs, h⟩
      refine ⟨C s * X - C r, fun h => hs ?_, ?_⟩
      · simpa using congrArg (Polynomial.coeff · 1) h
      · apply Subtype.ext
        change ((aeval y (C s * X - C r) : K0) : F) = 0
        simp only [map_sub, map_mul, aeval_C, aeval_X]
        have e : ∀ p : k[X], ((algebraMap k[X] K0 p : K0) : F) = aeval x p := fun p => by
          exact (IsScalarTower.algebraMap_apply k[X] K0 F p).symm
        push_cast [e]
        rw [hy, mul_div_cancel₀ _ hs', sub_self]⟩
  exact Algebra.IsAlgebraic.trans k[X] K0 F

variable (k')

abbrev ArtinGaloisStruct210 : Type := AlgebraicClosure (RatFunc k')

def artinGaloisDef_1480 : ArtinGaloisStruct210 k' := algebraMap (RatFunc k') (ArtinGaloisStruct210 k') RatFunc.X

theorem artin_galois_eq_lem_3168 : Transcendental k' (artinGaloisDef_1480 k') := by
  rw [artinGaloisDef_1480, transcendental_algebraMap_iff (algebraMap (RatFunc k') (ArtinGaloisStruct210 k')).injective]
  exact RatFunc.transcendental_X

variable {k'}

def injDef_138 (i : k →+* k') : k[X] →+* ArtinGaloisStruct210 k' :=
  eval₂RingHom ((algebraMap k' (ArtinGaloisStruct210 k')).comp i) (artinGaloisDef_1480 k')

theorem inj_eq_zero_lem_32 (i : k →+* k') : Function.Injective (injDef_138 i) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  have h : aeval (artinGaloisDef_1480 k') (p.map i) = 0 := by
    rw [aeval_def, eval₂_map]
    exact hp
  by_contra hp0
  exact artin_galois_eq_lem_3168 k' ⟨p.map i, fun h0 => hp0 (Polynomial.map_injective i i.injective
    (by rw [h0, Polynomial.map_zero])), h⟩

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148.ArtinGaloisNs1796

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148

open Polynomial IntermediateField ArtinGaloisNs1796

theorem inf_place_fin_place_norm_eq_lem : WittSubspaceNs318 := by
  intro _ k F _ _ _ hC k' _ _ i
  obtain ⟨x, hx, hfin⟩ := hC.prime_spectrum_abs_mem_lem
  let _ := (aeval x : k[X] →ₐ[k] F).toRingHom.toAlgebra
  let _ : Algebra k[X] (ArtinGaloisStruct210 k') := (injDef_138 i).toAlgebra
  have := artin_galois_prop_lem_974 x hx hfin
  have : Module.IsTorsionFree k[X] F := Module.isTorsionFree_iff_algebraMap_injective.mpr
    ((transcendental_iff_injective).mp hx)
  have : Module.IsTorsionFree k[X] (ArtinGaloisStruct210 k') :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (inj_eq_zero_lem_32 i)
  let j : F →ₐ[k[X]] ArtinGaloisStruct210 k' := IsAlgClosed.lift
  have hj : ∀ p : k[X], j (aeval x p) = injDef_138 i p := fun p => j.commutes p
  let F' := adjoin k' (Set.range j)
  let j' : F →+* F' := (j : F →+* ArtinGaloisStruct210 k').codRestrict F'.toSubfield
    fun f => subset_adjoin k' _ ⟨f, rfl⟩
  refine ⟨F', inferInstance, inferInstance, j', ⟨fun a => ?_, ?_, ⟨x, ?_⟩⟩⟩
  · apply Subtype.ext
    change j (algebraMap k F a) = algebraMap k' (ArtinGaloisStruct210 k') (i a)
    rw [← aeval_C x a, hj]
    simp [injDef_138]
  · have hm := adjoin_map k' (Set.range j') F'.val
    have hr : F'.val '' Set.range j' = Set.range j := by
      ext y
      simp [j']
    rw [hr] at hm
    rw [eq_top_iff]
    intro y _
    have hy : (y : ArtinGaloisStruct210 k') ∈ (adjoin k' (Set.range j')).map F'.val := by
      rw [hm]
      exact y.2
    obtain ⟨z, hz, hzy⟩ := hy
    rwa [show z = y from Subtype.ext hzy] at hz
  · rw [← transcendental_algebraMap_iff (algebraMap F' (ArtinGaloisStruct210 k')).injective]
    change Transcendental k' (j x)
    rw [← aeval_X (R := k) x, hj]
    simpa [injDef_138] using artin_galois_eq_lem_3168 k'

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148
