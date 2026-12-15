import Proofs.ArtinGalois.ArtinGaloisNs1930MvpolyPolyMvpoly
import Proofs.ArtinGalois.ArtinGaloisNs84ArtinGaloisEq

noncomputable section
namespace ExplicitBounds.ArtinGaloisNs1930
open Arithmetic2 Arithmetic2.PlaneModel
open NumberField Polynomial IntermediateField Module Arithmetic2.D
open scoped IntermediateField.algebraAdjoinAdjoin

section h_step_hyp_54588
variable {R : Type*} [CommRing R]

private def mvpolyPolyDef_1032 : R[X][X] →+* MvPolynomial (Fin 2) R :=
  eval₂RingHom (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)

private def IsMvpolyPolyLtPred24 : MvPolynomial (Fin 2) R ≃+* R[X][X] :=
  RingEquiv.ofRingHom (MvPolynomial.eval₂Hom ((C : R[X] →+* R[X][X]).comp C) ![C X, X]) mvpolyPolyDef_1032
    (by
      refine ringHom_ext' (ringHom_ext (fun a => ?_) ?_) ?_ <;> simp [mvpolyPolyDef_1032])
    (by
      refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
      · simp [mvpolyPolyDef_1032]
      · fin_cases i <;> simp [mvpolyPolyDef_1032])

private theorem mvpoly_poly_eq_lem_1658 (G : MvPolynomial (Fin 2) R) : IsMvpolyPolyLtPred24 G = mvpolyPolyMvpolyDef_302 G := rfl

end h_step_hyp_54588

variable {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]

private theorem mvpoly_poly_eq_lem_2332 (x y : Ω) (G : MvPolynomial (Fin 2) AlgebraicNumbers) :
    (mvpolyPolyMvpolyDef_302 G).eval₂ (aeval x).toRingHom y = MvPolynomial.aeval ![x, y] G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [mvpolyPolyMvpolyDef_302]
  | add p q hp hq => simp_all [mvpolyPolyMvpolyDef_302]
  | mul_X p i hp => fin_cases i <;> simp_all [mvpolyPolyMvpolyDef_302]

private theorem finrank_nat_deg_eq_of_mvpoly_poly_lem (F : MvPolynomial (Fin 2) AlgebraicNumbers) (x y : Ω) (hx : Transcendental AlgebraicNumbers x)
    (hF : MvPolynomial.aeval ![x, y] F = 0) (hirr : Irreducible F) :
    IsIntegral AlgebraicNumbers⟮x⟯ y ∧ finrank AlgebraicNumbers⟮x⟯ AlgebraicNumbers⟮x⟯⟮y⟯ = (mvpolyPolyMvpolyDef_302 F).natDegree := by
  have : UniqueFactorizationMonoid (Algebra.adjoin AlgebraicNumbers {x}) := hx.uniqueFactorizationMonoid_adjoin
  let e := algEquivOfTranscendental AlgebraicNumbers x hx
  let φ := (mvpolyPolyMvpolyDef_302 F).map (e : AlgebraicNumbers[X] →+* Algebra.adjoin AlgebraicNumbers {x})
  have h_irred_hyp_42 : Irreducible φ := by
    rw [show φ = mapEquiv e.toRingEquiv (mvpolyPolyMvpolyDef_302 F) from rfl, MulEquiv.irreducible_iff,
      ← mvpoly_poly_eq_lem_1658, MulEquiv.irreducible_iff]
    exact hirr
  have h_step_hyp_63018 : φ.natDegree = (mvpolyPolyMvpolyDef_302 F).natDegree := natDegree_map_eq_of_injective e.injective _
  have hF' := hF
  rw [← mvpoly_poly_eq_lem_2332] at hF'
  have IsPolyCoeffNatDegLePred6 : (mvpolyPolyMvpolyDef_302 F).natDegree ≠ 0 := by
    intro h0
    rw [eq_C_of_natDegree_eq_zero h0, eval₂_C] at hF'
    have hc : (mvpolyPolyMvpolyDef_302 F).coeff 0 = 0 := transcendental_iff_injective.1 hx (by simpa using hF')
    apply hirr.ne_zero
    apply IsMvpolyPolyLtPred24.injective
    rw [mvpoly_poly_eq_lem_1658, map_zero, eq_C_of_natDegree_eq_zero h0, hc, map_zero]
  have hprim : φ.IsPrimitive := h_irred_hyp_42.isPrimitive (by rwa [h_step_hyp_63018])
  let ψ := φ.map (algebraMap (Algebra.adjoin AlgebraicNumbers {x}) AlgebraicNumbers⟮x⟯)
  have h_irred_hyp_44 : Irreducible ψ := (hprim.irreducible_iff_irreducible_map_fraction_map
      (K := AlgebraicNumbers⟮x⟯)).1 h_irred_hyp_42
  have h_step_hyp_7392 : ψ.natDegree = (mvpolyPolyMvpolyDef_302 F).natDegree := by
    rw [natDegree_map_eq_of_injective (IsFractionRing.injective _ AlgebraicNumbers⟮x⟯), h_step_hyp_63018]
  have hcomp : ((algebraMap AlgebraicNumbers⟮x⟯ Ω).comp (algebraMap (Algebra.adjoin AlgebraicNumbers {x}) AlgebraicNumbers⟮x⟯)).comp
      (e : AlgebraicNumbers[X] →+* Algebra.adjoin AlgebraicNumbers {x}) = (aeval x).toRingHom := by
    refine ringHom_ext (fun a => ?_) ?_ <;> simp [e]
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : aeval y ψ = 0 := by
    rw [aeval_def, eval₂_map, eval₂_map, hcomp]
    exact hF'
  have hint : IsIntegral AlgebraicNumbers⟮x⟯ y := (show IsAlgebraic AlgebraicNumbers⟮x⟯ y from
      ⟨ψ, h_irred_hyp_44.ne_zero, witt_subspace_prop_of_mvpoly_poly_lem_138⟩).isIntegral
  refine ⟨hint, ?_⟩
  rw [adjoin.finrank hint, ← minpoly.eq_of_irreducible h_irred_hyp_44 witt_subspace_prop_of_mvpoly_poly_lem_138,
    natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.2 h_irred_hyp_44.ne_zero)), h_step_hyp_7392]

theorem log_eventually_lem_42 (F : MvPolynomial (Fin 2) AlgebraicNumbers) (x y : Ω) (e : AlgebraicNumbers) (hx : Transcendental AlgebraicNumbers x)
    (hgen : AlgebraicNumbers⟮x, y⟯ = ⊤) (hF : MvPolynomial.aeval ![x, y] F = 0) (hirr : Irreducible F) :
    ∃ C : CoreArithmeticNs2430 Ω, C.t = (x - algebraMap AlgebraicNumbers Ω e)⁻¹ ∧ C.degree_2 = (mvpolyPolyMvpolyDef_302 F).natDegree := by
  set t := (x - algebraMap AlgebraicNumbers Ω e)⁻¹
  have hxt : x = t⁻¹ + algebraMap AlgebraicNumbers Ω e := by simp [t]
  have heq : AlgebraicNumbers⟮t⟯ = AlgebraicNumbers⟮x⟯ := by
    refine le_antisymm (adjoin_simple_le_iff.2 ?_) (adjoin_simple_le_iff.2 ?_)
    · exact inv_mem (sub_mem (mem_adjoin_simple_self AlgebraicNumbers x) (IntermediateField.algebraMap_mem _ e))
    · rw [hxt]
      exact add_mem (inv_mem (mem_adjoin_simple_self AlgebraicNumbers t)) (IntermediateField.algebraMap_mem _ e)
  have matrix_linear_mem_lem_1702 : Transcendental AlgebraicNumbers t := fun h => hx
      (by rw [hxt]; exact h.inv.add (isAlgebraic_algebraMap e))
  obtain ⟨hint, IsPolyCoeffNatDegLePred6⟩ := finrank_nat_deg_eq_of_mvpoly_poly_lem F x y hx hF hirr
  have htop : AlgebraicNumbers⟮x⟯⟮y⟯ = ⊤ := by
    rw [← restrictScalars_eq_top_iff (K := AlgebraicNumbers), adjoin_simple_adjoin_simple, hgen]
  have h_eq_hyp_8842 : FiniteDimensional AlgebraicNumbers⟮x⟯ Ω := by
    have := adjoin.finiteDimensional hint
    rw [htop] at this
    exact topEquiv.toLinearEquiv.finiteDimensional
  have h_finrank_hyp_68 : finrank AlgebraicNumbers⟮x⟯ Ω = (mvpolyPolyMvpolyDef_302 F).natDegree := by rw [← finrank_top', ← htop, IsPolyCoeffNatDegLePred6]
  have hfin : FiniteDimensional AlgebraicNumbers⟮t⟯ Ω := by rw [heq]; exact h_eq_hyp_8842
  have hrank : finrank AlgebraicNumbers⟮t⟯ Ω = (mvpolyPolyMvpolyDef_302 F).natDegree := by rw [heq]; exact h_finrank_hyp_68
  have : ArtinGaloisNs1868.V.CoreArithmeticNs2252 AlgebraicNumbers Ω := ⟨⟨t, matrix_linear_mem_lem_1702, hfin⟩⟩
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap AlgebraicNumbers Ω).injective
  have hsep : ExplicitBounds.ArtinGaloisNs84.IsDerivCoeffExistsPred2 AlgebraicNumbers t := ⟨matrix_linear_mem_lem_1702, inferInstance⟩
  exact ⟨⟨t, matrix_linear_mem_lem_1702, hfin, ExplicitBounds.ArtinGaloisNs84.matrixLinearDef_196 AlgebraicNumbers t, ExplicitBounds.ArtinGaloisNs84.artin_galois_eq_lem_9070 hsep⟩,
      rfl, hrank⟩

theorem polynomial_rings_eq_lem_492 (x y a : Ω) (e : AlgebraicNumbers) (hgen : AlgebraicNumbers⟮x, y⟯ = ⊤) (ha : a ≠ 0)
    (hax : a ∈ AlgebraicNumbers⟮x⟯) :
    AlgebraicNumbers⟮(x - algebraMap AlgebraicNumbers Ω e)⁻¹, a * y⟯ = ⊤ := by
  set L := AlgebraicNumbers⟮(x - algebraMap AlgebraicNumbers Ω e)⁻¹, a * y⟯
  have ht : (x - algebraMap AlgebraicNumbers Ω e)⁻¹ ∈ L := subset_adjoin _ _ (by simp)
  have hay : a * y ∈ L := subset_adjoin _ _ (by simp)
  have hxL : x ∈ L := by simpa using add_mem (inv_mem ht) (IntermediateField.algebraMap_mem L e)
  have h_lt_hyp_154 : a ∈ L := adjoin_simple_le_iff.2 hxL hax
  have hyL : y ∈ L := by
    have := mul_mem (inv_mem h_lt_hyp_154) hay
    rwa [← mul_assoc, inv_mul_cancel₀ ha, one_mul] at this
  rw [eq_top_iff, ← hgen, adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨hxL, hyL⟩

theorem separable_prop_of_nat_deg_lem_2 (C : CoreArithmeticNs2430 Ω) (p : AlgebraicNumbers[X][X]) (hp : p.Monic) (y₁ : Ω)
    (h : p.eval₂ (aeval C.t).toRingHom y₁ = 0) (IsPolyCoeffNatDegLePred6 : p.natDegree = C.degree_2)
    (hgen : AlgebraicNumbers⟮C.t, y₁⟯ = ⊤) :
    (p.map (aeval C.t).toRingHom).Separable := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap AlgebraicNumbers Ω).injective
  let f : AlgebraicNumbers[X] →+* AlgebraicNumbers⟮C.t⟯ := (aeval (AdjoinSimple.gen AlgebraicNumbers C.t)).toRingHom
  have hf : (algebraMap AlgebraicNumbers⟮C.t⟯ Ω).comp f = (aeval C.t).toRingHom := by
    refine ringHom_ext (fun a => ?_) ?_ <;> simp [f]
  have hq : (p.map f).Monic := hp.map f
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : aeval y₁ (p.map f) = 0 := by
    rw [aeval_def, eval₂_map, hf]
    exact h
  have hint : IsIntegral AlgebraicNumbers⟮C.t⟯ y₁ := ⟨p.map f, hq, witt_subspace_prop_of_mvpoly_poly_lem_138⟩
  have htop : AlgebraicNumbers⟮C.t⟯⟮y₁⟯ = ⊤ := by
    rw [← restrictScalars_eq_top_iff (K := AlgebraicNumbers), adjoin_simple_adjoin_simple, hgen]
  have h_nat_deg_hyp_38 : (p.map f).natDegree = (minpoly AlgebraicNumbers⟮C.t⟯ y₁).natDegree := by
    rw [hp.natDegree_map f, IsPolyCoeffNatDegLePred6, CoreArithmeticNs2430.degree_2, ← adjoin.finrank hint, htop, finrank_top']
  have artin_galois_exists_of_submodule_matrix_lem : p.map f = minpoly AlgebraicNumbers⟮C.t⟯ y₁ :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hq (minpoly.dvd _ _ witt_subspace_prop_of_mvpoly_poly_lem_138) h_nat_deg_hyp_38.le
  rw [← hf, ← Polynomial.map_map, artin_galois_exists_of_submodule_matrix_lem]
  exact (minpoly.irreducible hint).separable.map

end ExplicitBounds.ArtinGaloisNs1930
