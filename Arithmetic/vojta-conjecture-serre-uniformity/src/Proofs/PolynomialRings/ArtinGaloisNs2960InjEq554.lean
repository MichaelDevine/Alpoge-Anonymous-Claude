module
public import Proofs.ArtinGalois.ArtinGaloisNs2960MvpolyPoly380
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.Ideal.GoingUp

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
open MvPolynomial

theorem inj_eq_lem_554 (s : ℕ) : Function.Injective (algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_1112 s)) := by
  intro x y h
  have h' := congrArg Subtype.val h
  have e : ∀ z, ((algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_1112 s) z : artinGaloisDef_1112 s) : artinGaloisDef_666 s) =
      algebraMap (artinGaloisDef_1536 s) (artinGaloisDef_666 s) (algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_1536 s) z) := fun z => by
    rw [← IsScalarTower.algebraMap_apply]
    rfl
  rw [e, e] at h'
  exact IsFractionRing.injective (mvpolyPolyDef_380 s) (artinGaloisDef_1536 s) ((algebraMap (artinGaloisDef_1536 s) (artinGaloisDef_666 s)).injective h')

theorem polynomial_rings_prop_of_inj_lem_28 {R A : Type} [CommRing R] [Nontrivial R] [CommRing A] [IsDomain A]
    [Algebra R A] (h : Function.Injective (algebraMap R A)) : Module.IsTorsionFree R A :=
  ⟨fun r hr x y hxy => by
    have h0 : algebraMap R A r ≠ 0 := fun h0 => hr.ne_zero (h (h0.trans (map_zero _).symm))
    simp only [Algebra.smul_def] at hxy
    exact mul_left_cancel₀ h0 hxy⟩

end Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960

open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 MvPolynomial in
theorem Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.polynomial_rings_eq_lem_4200 : Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.CombinatoricsGraphNs1104 := by
  intro s t
  classical
  let f : mvpolyPolyDef_380 s →+* ℂ := eval₂Hom (Int.castRingHom ℂ) t
  haveI : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  haveI : Algebra.IsIntegral (mvpolyPolyDef_380 s) (artinGaloisDef_1112 s) := ⟨fun x => integralClosure.isIntegral x⟩
  obtain ⟨Q, -, hQp, hQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := artinGaloisDef_1112 s) (RingHom.ker f) ⊥
    (fun a ha => by
      change algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_1112 s) a ∈ (⊥ : Ideal (artinGaloisDef_1112 s)) at ha
      rw [Ideal.mem_bot, ← map_zero (algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_1112 s))] at ha
      rw [inj_eq_lem_554 s ha]
      exact zero_mem _)
  have hQ' : Q.comap (algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_1112 s)) = RingHom.ker f := hQ
  haveI := hQp
  haveI : IsDomain (artinGaloisDef_1112 s ⧸ Q) := Ideal.Quotient.isDomain Q
  letI : Algebra (mvpolyPolyDef_380 s ⧸ Q.comap (algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_1112 s))) (artinGaloisDef_1112 s ⧸ Q) :=
    (Ideal.quotientMap Q (algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_1112 s)) le_rfl).toAlgebra
  haveI : Algebra.IsIntegral (mvpolyPolyDef_380 s ⧸ Q.comap (algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_1112 s))) (artinGaloisDef_1112 s ⧸ Q) := ⟨fun z => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨q, hqm, h_step_hyp_14030⟩ := integralClosure.isIntegral x
    refine ⟨q.map (Ideal.Quotient.mk _), hqm.map _, ?_⟩
    rw [Polynomial.eval₂_map, RingHom.algebraMap_toAlgebra, Ideal.quotientMap_comp_mk, ← Polynomial.hom_eval₂,
      h_step_hyp_14030, map_zero]⟩
  haveI : Module.IsTorsionFree (mvpolyPolyDef_380 s ⧸ Q.comap (algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_1112 s))) (artinGaloisDef_1112 s ⧸ Q) :=
    polynomial_rings_prop_of_inj_lem_28 Ideal.quotientMap_injective
  haveI : Algebra.IsAlgebraic (mvpolyPolyDef_380 s ⧸ Q.comap (algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_1112 s))) (artinGaloisDef_1112 s ⧸ Q) :=
    Algebra.IsIntegral.isAlgebraic
  have H : ∀ a ∈ Q.comap (algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_1112 s)), f a = 0 := fun a ha => by
    rw [hQ'] at ha
    exact (RingHom.mem_ker).1 ha
  letI : Algebra (mvpolyPolyDef_380 s ⧸ Q.comap (algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_1112 s))) ℂ :=
    (Ideal.Quotient.lift (Q.comap (algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_1112 s))) f H).toAlgebra
  haveI : Module.IsTorsionFree (mvpolyPolyDef_380 s ⧸ Q.comap (algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_1112 s))) ℂ :=
    polynomial_rings_prop_of_inj_lem_28 (RingHom.lift_injective_of_ker_le_ideal _ H hQ'.ge)
  let φ : (artinGaloisDef_1112 s ⧸ Q) →ₐ[mvpolyPolyDef_380 s ⧸ Q.comap (algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_1112 s))] ℂ := IsAlgClosed.lift
  refine ⟨φ.toRingHom.comp (Ideal.Quotient.mk Q), fun i => ?_⟩
  have e : Ideal.Quotient.mk Q (algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_1112 s) (X i)) =
      algebraMap (mvpolyPolyDef_380 s ⧸ Q.comap (algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_1112 s))) (artinGaloisDef_1112 s ⧸ Q)
        (Ideal.Quotient.mk _ (X i)) := by
    rw [RingHom.algebraMap_toAlgebra, Ideal.quotientMap_mk]
  change φ (Ideal.Quotient.mk Q (algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_1112 s) (X i))) = t i
  rw [e, φ.commutes, RingHom.algebraMap_toAlgebra, Ideal.Quotient.lift_mk]
  simp [f]
