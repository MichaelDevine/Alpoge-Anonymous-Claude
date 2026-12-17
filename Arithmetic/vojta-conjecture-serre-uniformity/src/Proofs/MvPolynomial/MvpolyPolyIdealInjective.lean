module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly3
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.Ideal.GoingUp

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs6472
open MvPolynomial

theorem aux_injective_lem_388 (s : ℕ) : Function.Injective (algebraMap (mvpolyDef_89 s) (auxDef_9537 s)) := by
  intro x y h
  have h' := congrArg Subtype.val h
  have e : ∀ z, ((algebraMap (mvpolyDef_89 s) (auxDef_9537 s) z : auxDef_9537 s) : auxDef_5737 s) =
      algebraMap (localizationDef_13 s) (auxDef_5737 s) (algebraMap (mvpolyDef_89 s) (localizationDef_13 s) z) := fun z => by
    rw [← IsScalarTower.algebraMap_apply]
    rfl
  rw [e, e] at h'
  exact IsFractionRing.injective (mvpolyDef_89 s) (localizationDef_13 s) ((algebraMap (localizationDef_13 s) (auxDef_5737 s)).injective h')

theorem of_alg_hom_lem_120 {R A : Type} [CommRing R] [Nontrivial R] [CommRing A] [IsDomain A]
    [Algebra R A] (h : Function.Injective (algebraMap R A)) : Module.IsTorsionFree R A :=
  ⟨fun r hr x y hxy => by
    have h0 : algebraMap R A r ≠ 0 := fun h0 => hr.ne_zero (h (h0.trans (map_zero _).symm))
    simp only [Algebra.smul_def] at hxy
    exact mul_left_cancel₀ h0 hxy⟩

end aux_sym_5167.aux_sym_10678.AuxNs6472

open aux_sym_5167.aux_sym_10678.AuxNs6472 MvPolynomial in
theorem aux_sym_5167.aux_sym_10678.AuxNs6472.aux_lem_19055 : aux_sym_5167.aux_sym_10678.AuxNs6472.AuxNs6889 := by
  intro s t
  classical
  let f : mvpolyDef_89 s →+* ℂ := eval₂Hom (Int.castRingHom ℂ) t
  haveI : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  haveI : Algebra.IsIntegral (mvpolyDef_89 s) (auxDef_9537 s) := ⟨fun x => integralClosure.isIntegral x⟩
  obtain ⟨Q, -, hQp, hQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := auxDef_9537 s) (RingHom.ker f) ⊥
    (fun a ha => by
      change algebraMap (mvpolyDef_89 s) (auxDef_9537 s) a ∈ (⊥ : Ideal (auxDef_9537 s)) at ha
      rw [Ideal.mem_bot, ← map_zero (algebraMap (mvpolyDef_89 s) (auxDef_9537 s))] at ha
      rw [aux_injective_lem_388 s ha]
      exact zero_mem _)
  have hQ' : Q.comap (algebraMap (mvpolyDef_89 s) (auxDef_9537 s)) = RingHom.ker f := hQ
  haveI := hQp
  haveI : IsDomain (auxDef_9537 s ⧸ Q) := Ideal.Quotient.isDomain Q
  letI : Algebra (mvpolyDef_89 s ⧸ Q.comap (algebraMap (mvpolyDef_89 s) (auxDef_9537 s))) (auxDef_9537 s ⧸ Q) :=
    (Ideal.quotientMap Q (algebraMap (mvpolyDef_89 s) (auxDef_9537 s)) le_rfl).toAlgebra
  haveI : Algebra.IsIntegral (mvpolyDef_89 s ⧸ Q.comap (algebraMap (mvpolyDef_89 s) (auxDef_9537 s))) (auxDef_9537 s ⧸ Q) := ⟨fun z => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨q, hqm, h_step_12378⟩ := integralClosure.isIntegral x
    refine ⟨q.map (Ideal.Quotient.mk _), hqm.map _, ?_⟩
    rw [Polynomial.eval₂_map, RingHom.algebraMap_toAlgebra, Ideal.quotientMap_comp_mk, ← Polynomial.hom_eval₂,
      h_step_12378, map_zero]⟩
  haveI : Module.IsTorsionFree (mvpolyDef_89 s ⧸ Q.comap (algebraMap (mvpolyDef_89 s) (auxDef_9537 s))) (auxDef_9537 s ⧸ Q) :=
    of_alg_hom_lem_120 Ideal.quotientMap_injective
  haveI : Algebra.IsAlgebraic (mvpolyDef_89 s ⧸ Q.comap (algebraMap (mvpolyDef_89 s) (auxDef_9537 s))) (auxDef_9537 s ⧸ Q) :=
    Algebra.IsIntegral.isAlgebraic
  have H : ∀ a ∈ Q.comap (algebraMap (mvpolyDef_89 s) (auxDef_9537 s)), f a = 0 := fun a ha => by
    rw [hQ'] at ha
    exact (RingHom.mem_ker).1 ha
  letI : Algebra (mvpolyDef_89 s ⧸ Q.comap (algebraMap (mvpolyDef_89 s) (auxDef_9537 s))) ℂ :=
    (Ideal.Quotient.lift (Q.comap (algebraMap (mvpolyDef_89 s) (auxDef_9537 s))) f H).toAlgebra
  haveI : Module.IsTorsionFree (mvpolyDef_89 s ⧸ Q.comap (algebraMap (mvpolyDef_89 s) (auxDef_9537 s))) ℂ :=
    of_alg_hom_lem_120 (RingHom.lift_injective_of_ker_le_ideal _ H hQ'.ge)
  let φ : (auxDef_9537 s ⧸ Q) →ₐ[mvpolyDef_89 s ⧸ Q.comap (algebraMap (mvpolyDef_89 s) (auxDef_9537 s))] ℂ := IsAlgClosed.lift
  refine ⟨φ.toRingHom.comp (Ideal.Quotient.mk Q), fun i => ?_⟩
  have e : Ideal.Quotient.mk Q (algebraMap (mvpolyDef_89 s) (auxDef_9537 s) (X i)) =
      algebraMap (mvpolyDef_89 s ⧸ Q.comap (algebraMap (mvpolyDef_89 s) (auxDef_9537 s))) (auxDef_9537 s ⧸ Q)
        (Ideal.Quotient.mk _ (X i)) := by
    rw [RingHom.algebraMap_toAlgebra, Ideal.quotientMap_mk]
  change φ (Ideal.Quotient.mk Q (algebraMap (mvpolyDef_89 s) (auxDef_9537 s) (X i))) = t i
  rw [e, φ.commutes, RingHom.algebraMap_toAlgebra, Ideal.Quotient.lift_mk]
  simp [f]
