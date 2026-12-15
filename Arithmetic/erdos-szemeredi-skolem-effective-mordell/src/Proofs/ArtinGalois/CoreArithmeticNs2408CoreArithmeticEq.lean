module
public import Proofs.CoreArithmetic.CoreArithmeticNs2408ConvexMeasureNs1966
public import Proofs.AbelianHeights.DualConstantsAbelianHeightsConstants

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408
open Dual
open scoped NNReal ENNReal
open NumberField Neron IntermediateField
open scoped TensorProduct

private theorem core_arithmetic_eq_lem_266 {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F]
    [Algebra ArtinGaloisStruct462 F] {a : L →+* ArtinGaloisStruct462} {ψ : K →+* F} (h : SchemesCurvesNs520 a ψ) (φ : K →ₐ[L] K) :
    ∃ ν : F →ₐ[ArtinGaloisStruct462] F, ∀ y, ν (ψ y) = ψ (φ y) := by
  let _ := a.toAlgebra
  let _ := (ψ.comp (algebraMap L K)).toAlgebra
  have : IsScalarTower L ArtinGaloisStruct462 F := .of_algebraMap_eq fun y => RingHom.congr_fun h.1 y
  have := AbelianHeightsNs526.abelian_heights_prop_lem_182 a
  let ψ' : K →ₐ[L] F := ⟨ψ, fun _ => rfl⟩
  let μ : ∀ _ : K →ₐ[L] F, ArtinGaloisStruct462 ⊗[L] K →ₐ[ArtinGaloisStruct462] F := fun k => Algebra.TensorProduct.lift (Algebra.ofId _ _) k
    fun _ _ => .all _ _
  have inj : Function.Injective (μ ψ') := by
    let b := Module.Basis.ofVectorSpace L K
    have li := h.2.1
    rw [show (algebraMap L K).toAlgebra = ‹Algebra L K› from Algebra.algebra_ext _ _ fun _ => rfl,
      show (algebraMap ArtinGaloisStruct462 F).toAlgebra = ‹Algebra ArtinGaloisStruct462 F› from Algebra.algebra_ext _ _ fun _ => rfl] at li
    refine (μ ψ').toLinearMap.injective_of_linearIndependent (Algebra.TensorProduct.basis ArtinGaloisStruct462 b).span_eq ?_
    rw [show (μ ψ').toLinearMap ∘ Algebra.TensorProduct.basis ArtinGaloisStruct462 b = ψ ∘ b from funext fun i => by simp [μ, ψ'],
      linearIndependent_iff_finset_linearIndependent]
    exact fun t => (linearIndependent_equiv t.equivFin.symm).1
      (li _ _ (b.linearIndependent.comp _ (Subtype.val_injective.comp t.equivFin.symm.injective)))
  have : IsDomain (ArtinGaloisStruct462 ⊗[L] K) := inj.isDomain (μ ψ').toRingHom
  have polynomialRingsDef_528 : IsField (ArtinGaloisStruct462 ⊗[L] K) := Algebra.TensorProduct.isField_of_isAlgebraic L ArtinGaloisStruct462 K (.inl inferInstance)
  have combinatorics_graph_eq_lem_462 : Function.Surjective (μ ψ') := fun y => by
    let _ := polynomialRingsDef_528.toField
    refine (Subfield.closure_le (t := (μ ψ').toRingHom.fieldRange)).2 ?_ (h.2.2 ▸ Subfield.mem_top y)
    rintro _ (⟨c, rfl⟩ | ⟨x, rfl⟩)
    exacts [⟨_, (μ ψ').commutes c⟩, ⟨1 ⊗ₜ x, by simp [μ, ψ']⟩]
  refine ⟨(μ (ψ'.comp φ)).comp (AlgEquiv.ofBijective _ ⟨inj, combinatorics_graph_eq_lem_462⟩).symm, fun y => ?_⟩
  have e : (AlgEquiv.ofBijective _ ⟨inj, combinatorics_graph_eq_lem_462⟩).symm (ψ y) = 1 ⊗ₜ y :=
    (AlgEquiv.symm_apply_eq _).2 (show ψ y = μ ψ' (1 ⊗ₜ y) by simp [μ, ψ'])
  exact (congrArg (μ (ψ'.comp φ)) e).trans (by simp [μ, ψ'])

public theorem artin_galois_eq_lem_8578 : IsCoreArithmeticEqPred3052 := by
  intro K₀ hA hF L K F _ _ _ _ _ _ a ψ hψ g s w O T φ hs hT hb fix
  obtain ⟨ν, hν⟩ := core_arithmetic_eq_lem_266 hψ φ
  obtain ⟨v, core_arithmetic_eq_lem_15176, fr, cut⟩ := K₀.core_arithmetic_eq_lem_5236 L K F a ψ hψ g s w O T hs hT hb
  have h_step_hyp_37222 : ∀ (n : ℕ) x, x ∈ O ↔ mvpolyPolyDerivDef_50 v (ν ^ n) (ψ x) ≤ 1 := fun n => by
    induction n with
    | zero => exact cut
    | succ n ih => exact fun x => by rw [← fix, ih, ← hν, pow_succ]; rfl
  have pl := fun n : ℕ => hA L K F a ψ hψ g s w O T (mvpolyPolyDerivDef_50 v (ν ^ n)) hs hT hb
    (fun c => (congrArg v ((ν ^ n).commutes c)).trans (core_arithmetic_eq_lem_15176.const c)) (h_step_hyp_37222 n)
  have := fr.basis.2
  obtain ⟨i, j, lt, e⟩ := (hF (adjoin ArtinGaloisStruct462 (Set.range (ψ ∘ T))) F 
    (v.comap (algebraMap (adjoin ArtinGaloisStruct462 (Set.range (ψ ∘ T))) F))).exists_lt_map_eq_of_forall_mem
    (f := fun n : ℕ => mvpolyPolyDerivDef_50 v (ν ^ n)) fun n => by
      refine Valuation.ext (R := adjoin ArtinGaloisStruct462 (Set.range (ψ ∘ T))) fun ⟨x, hx⟩ => ?_
      obtain ⟨P, Q, rfl⟩ := (mem_adjoin_range_iff _ _ _).1 hx
      change mvpolyPolyDerivDef_50 v (ν ^ n) (_ / _) = v (_ / _)
      rw [map_div₀, map_div₀, K₀.core_arithmetic_eq_lem_8938 F s _ g _ (pl n).1 (pl n).2 P, K₀.core_arithmetic_eq_lem_8938 F s _ g _ (pl n).1 (pl n).2 Q,
        K₀.core_arithmetic_eq_lem_8938 F s _ g _ core_arithmetic_eq_lem_15176 fr P, K₀.core_arithmetic_eq_lem_8938 F s _ g _ core_arithmetic_eq_lem_15176 fr Q]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt lt
  exact ⟨ν, _, m + 1, hν, m.succ_pos, .trans (by rw [add_assoc, pow_add ν i]; rfl) e.symm, (pl i).1, (pl i).2, h_step_hyp_37222 i⟩

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408
