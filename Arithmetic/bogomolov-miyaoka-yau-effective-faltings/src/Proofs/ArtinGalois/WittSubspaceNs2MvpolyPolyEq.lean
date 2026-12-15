import Proofs.MatrixLinear.WittSubspaceNs2MatrixLinearPred22

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceNs2

open Module CoreArithmeticNs3662 NumberField DynamicalSetting Polynomial Val IntermediateField
open scoped NNReal Classical

namespace ArtinGaloisNs500

variable {F K : Type} [Field F] [Algebra F ArtinGaloisStruct462] [Field K] [Algebra ArtinGaloisStruct462 K] {n : ℕ} (C : Plane F K n)

theorem mvpoly_poly_eq_lem_6 (γ : ArtinGaloisStruct462 ≃ₐ[F] ArtinGaloisStruct462) (x : K) (hx : C.ρ γ x = x) (p : ArtinGaloisStruct462[X]) :
    C.ρ γ (aeval x p) = aeval x (p.map (γ : ArtinGaloisStruct462 →+* ArtinGaloisStruct462)) := by
  have h1 : ((C.ρ γ : K ≃+* K) : K →+* K).comp (algebraMap ArtinGaloisStruct462 K) =
      (algebraMap ArtinGaloisStruct462 K).comp (γ : ArtinGaloisStruct462 →+* ArtinGaloisStruct462) := RingHom.ext fun c => C.mvpoly_poly_eq_lem_416 γ c
  calc C.ρ γ (aeval x p) = ((C.ρ γ : K ≃+* K) : K →+* K) (p.eval₂ (algebraMap ArtinGaloisStruct462 K) x) := by
        rw [aeval_def]; rfl
    _ = p.eval₂ (((C.ρ γ : K ≃+* K) : K →+* K).comp (algebraMap ArtinGaloisStruct462 K)) (C.ρ γ x) := Polynomial.hom_eval₂ _ _ _ _
    _ = aeval x (p.map (γ : ArtinGaloisStruct462 →+* ArtinGaloisStruct462)) := by rw [h1, hx, aeval_def, Polynomial.eval₂_map]

theorem core_arithmetic_prop_of_tendsto_lem_2 (x : K) (τ : K ≃+* K) (h1 : τ x = x)
    (h2 : ∀ c, ∃ c', τ (algebraMap ArtinGaloisStruct462 K c) = algebraMap ArtinGaloisStruct462 K c') : ∀ a ∈ ArtinGaloisStruct462⟮x⟯, τ a ∈ ArtinGaloisStruct462⟮x⟯ := by
  intro a ha
  let S' : IntermediateField ArtinGaloisStruct462 K := ((ArtinGaloisStruct462⟮x⟯).toSubfield.comap (τ : K →+* K)).toIntermediateField
    (fun c => by
      obtain ⟨c', hc'⟩ := h2 c
      show τ (algebraMap ArtinGaloisStruct462 K c) ∈ ArtinGaloisStruct462⟮x⟯
      rw [hc']
      exact (ArtinGaloisStruct462⟮x⟯).algebraMap_mem c')
  have hle : ArtinGaloisStruct462⟮x⟯ ≤ S' := adjoin_simple_le_iff.2 (show τ x ∈ ArtinGaloisStruct462⟮x⟯ by
    rw [h1]; exact mem_adjoin_simple_self ArtinGaloisStruct462 x)
  exact hle ha

end ArtinGaloisNs500

theorem artin_galois_eq_lem_6504 : ArtinGaloisNs500 := by
  intro V F K _ _ _ _ _ _ n C X s N b hP
  have hγ : ∀ γ : ArtinGaloisStruct462 ≃ₐ[F] ArtinGaloisStruct462, ∀ a : F, γ (up a) = up a := fun γ a => γ.commutes a
  refine ⟨fun γ _ => ?_, fun φ hφ ht γ => ?_⟩
  · have hx : C.ρ γ X.x = X.x := hP.rat γ (hγ γ)
    have hs := hP.points.schemes_curves_eq_lem_248 γ
    choose τ hτ using hs
    have hinj : Function.Injective τ := fun i j h => hP.points.inj (γ.injective (by rw [hτ, hτ, h]))
    unfold derivDef_8
    rw [map_prod]
    simp only [map_sub, C.mvpoly_poly_eq_lem_416, hx]
    exact Fintype.prod_bijective τ (Finite.injective_iff_bijective.1 hinj) _ _ (fun i => by rw [hτ])
  · have hx : C.ρ γ X.x = X.x := hP.rat γ (hγ γ)
    have hxs : (C.ρ γ).symm X.x = X.x := (C.ρ γ).symm_apply_eq.2 hx.symm
    have hcs : ∀ c, (C.ρ γ).symm (algebraMap ArtinGaloisStruct462 K c) = algebraMap ArtinGaloisStruct462 K (γ.symm c) := fun c =>
      (C.ρ γ).symm_apply_eq.2 (by rw [C.mvpoly_poly_eq_lem_416, γ.apply_symm_apply])
    have hA := ArtinGaloisNs500.core_arithmetic_prop_of_tendsto_lem_2 X.x (C.ρ γ) hx (fun c => ⟨γ c, C.mvpoly_poly_eq_lem_416 γ c⟩)
    have hA' := ArtinGaloisNs500.core_arithmetic_prop_of_tendsto_lem_2 X.x (C.ρ γ).symm hxs (fun c => ⟨γ.symm c, hcs c⟩)
    let e₁ : ArtinGaloisStruct462⟮X.x⟯ ≃+* ArtinGaloisStruct462⟮X.x⟯ :=
      { toFun := fun a => ⟨C.ρ γ a, hA a.1 a.2⟩
        invFun := fun a => ⟨(C.ρ γ).symm a, hA' a.1 a.2⟩
        left_inv := fun a => Subtype.ext ((C.ρ γ).symm_apply_apply a.1)
        right_inv := fun a => Subtype.ext ((C.ρ γ).apply_symm_apply a.1)
        map_mul' := fun a b => Subtype.ext (map_mul (C.ρ γ) a.1 b.1)
        map_add' := fun a b => Subtype.ext (map_add (C.ρ γ) a.1 b.1) }
    have he : (algebraMap ArtinGaloisStruct462⟮X.x⟯ K).comp (e₁ : ArtinGaloisStruct462⟮X.x⟯ →+* ArtinGaloisStruct462⟮X.x⟯) =
        ((C.ρ γ : K ≃+* K) : K →+* K).comp (algebraMap ArtinGaloisStruct462⟮X.x⟯ K) := RingHom.ext fun a => rfl
    have matrix_linear_mem_lem_1702 := Algebra.trace_eq_of_equiv_equiv e₁ (C.ρ γ) he φ
    rw [hφ γ (hγ γ)] at matrix_linear_mem_lem_1702
    have h2 : e₁ (Algebra.trace ArtinGaloisStruct462⟮X.x⟯ K φ) = Algebra.trace ArtinGaloisStruct462⟮X.x⟯ K φ := by
      conv_lhs => rw [matrix_linear_mem_lem_1702]
      exact e₁.apply_symm_apply _
    have h3 : C.ρ γ ((Algebra.trace ArtinGaloisStruct462⟮X.x⟯ K φ : ArtinGaloisStruct462⟮X.x⟯) : K) = (Algebra.trace ArtinGaloisStruct462⟮X.x⟯ K φ : K) :=
      congrArg Subtype.val h2
    have h4 : aeval X.x (mvpoly_poly_eq_lem_4 X φ) = ((Algebra.trace ArtinGaloisStruct462⟮X.x⟯ K φ : ArtinGaloisStruct462⟮X.x⟯) : K) := by
      calc aeval X.x (mvpoly_poly_eq_lem_4 X φ) = aeval (algebraMap ArtinGaloisStruct462⟮X.x⟯ K (AdjoinSimple.gen ArtinGaloisStruct462 X.x)) (mvpoly_poly_eq_lem_4 X φ) := rfl
        _ = algebraMap ArtinGaloisStruct462⟮X.x⟯ K (aeval (AdjoinSimple.gen ArtinGaloisStruct462 X.x) (mvpoly_poly_eq_lem_4 X φ)) :=
          Polynomial.aeval_algebraMap_apply K _ _
        _ = _ := by rw [ht]; rfl
    have h5 : aeval X.x ((mvpoly_poly_eq_lem_4 X φ).map (γ : ArtinGaloisStruct462 →+* ArtinGaloisStruct462)) = aeval X.x (mvpoly_poly_eq_lem_4 X φ) := by
      rw [← ArtinGaloisNs500.mvpoly_poly_eq_lem_6 C γ X.x hx, h4, h3]
    have h_not_hyp_46 := (V.coreArithmeticDef_992 ArtinGaloisStruct462 K X s b hP.branch).1
    exact transcendental_iff_injective.1 h_not_hyp_46 h5

end Arithmetic2.Parshin.WittSubspaceNs2
