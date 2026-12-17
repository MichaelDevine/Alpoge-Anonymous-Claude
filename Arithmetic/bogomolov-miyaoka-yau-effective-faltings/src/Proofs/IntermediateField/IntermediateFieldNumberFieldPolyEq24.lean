import Proofs.Integration.IntegralNumberFieldPlace

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs9

open Module AuxNs6291 NumberField AuxNs5946 Polynomial Val IntermediateField
open scoped NNReal Classical

namespace AuxNs1283

variable {F K : Type} [Field F] [Algebra F aux_sym_7787] [Field K] [Algebra aux_sym_7787 K] {n : ℕ} (C : AuxNs1909 F K n)

theorem aeval_lem (γ : aux_sym_7787 ≃ₐ[F] aux_sym_7787) (x : K) (hx : C.ρ γ x = x) (p : aux_sym_7787[X]) :
    C.ρ γ (aeval x p) = aeval x (p.map (γ : aux_sym_7787 →+* aux_sym_7787)) := by
  have h1 : ((C.ρ γ : K ≃+* K) : K →+* K).comp (algebraMap aux_sym_7787 K) =
      (algebraMap aux_sym_7787 K).comp (γ : aux_sym_7787 →+* aux_sym_7787) := RingHom.ext fun c => C.aux_sym_1933 γ c
  calc C.ρ γ (aeval x p) = ((C.ρ γ : K ≃+* K) : K →+* K) (p.eval₂ (algebraMap aux_sym_7787 K) x) := by
        rw [aeval_def]; rfl
    _ = p.eval₂ (((C.ρ γ : K ≃+* K) : K →+* K).comp (algebraMap aux_sym_7787 K)) (C.ρ γ x) := Polynomial.hom_eval₂ _ _ _ _
    _ = aeval x (p.map (γ : aux_sym_7787 →+* aux_sym_7787)) := by rw [h1, hx, aeval_def, Polynomial.eval₂_map]

theorem aux_decl_445 (x : K) (τ : K ≃+* K) (h1 : τ x = x)
    (h2 : ∀ c, ∃ c', τ (algebraMap aux_sym_7787 K c) = algebraMap aux_sym_7787 K c') : ∀ a ∈ aux_sym_7787⟮x⟯, τ a ∈ aux_sym_7787⟮x⟯ := by
  intro a ha
  let S' : IntermediateField aux_sym_7787 K := ((aux_sym_7787⟮x⟯).toSubfield.comap (τ : K →+* K)).toIntermediateField
    (fun c => by
      obtain ⟨c', hc'⟩ := h2 c
      show τ (algebraMap aux_sym_7787 K c) ∈ aux_sym_7787⟮x⟯
      rw [hc']
      exact (aux_sym_7787⟮x⟯).algebraMap_mem c')
  have hle : aux_sym_7787⟮x⟯ ≤ S' := adjoin_simple_le_iff.2 (show τ x ∈ aux_sym_7787⟮x⟯ by
    rw [h1]; exact mem_adjoin_simple_self aux_sym_7787 x)
  exact hle ha

end AuxNs1283

theorem aux_lem_20709 : AuxNs1283 := by
  intro V F K _ _ _ _ _ _ n C X s N b hP
  have hγ : ∀ γ : aux_sym_7787 ≃ₐ[F] aux_sym_7787, ∀ a : F, γ (up a) = up a := fun γ a => γ.commutes a
  refine ⟨fun γ _ => ?_, fun φ hφ ht γ => ?_⟩
  · have hx : C.ρ γ X.x = X.x := hP.rat γ (hγ γ)
    have hs := hP.points.aux_sym_940 γ
    choose τ hτ using hs
    have hinj : Function.Injective τ := fun i j h => hP.points.inj (γ.injective (by rw [hτ, hτ, h]))
    unfold aux_sym_310
    rw [map_prod]
    simp only [map_sub, C.aux_sym_1933, hx]
    exact Fintype.prod_bijective τ (Finite.injective_iff_bijective.1 hinj) _ _ (fun i => by rw [hτ])
  · have hx : C.ρ γ X.x = X.x := hP.rat γ (hγ γ)
    have hxs : (C.ρ γ).symm X.x = X.x := (C.ρ γ).symm_apply_eq.2 hx.symm
    have hcs : ∀ c, (C.ρ γ).symm (algebraMap aux_sym_7787 K c) = algebraMap aux_sym_7787 K (γ.symm c) := fun c =>
      (C.ρ γ).symm_apply_eq.2 (by rw [C.aux_sym_1933, γ.apply_symm_apply])
    have hA := AuxNs1283.aux_decl_445 X.x (C.ρ γ) hx (fun c => ⟨γ c, C.aux_sym_1933 γ c⟩)
    have hA' := AuxNs1283.aux_decl_445 X.x (C.ρ γ).symm hxs (fun c => ⟨γ.symm c, hcs c⟩)
    let e₁ : aux_sym_7787⟮X.x⟯ ≃+* aux_sym_7787⟮X.x⟯ :=
      { toFun := fun a => ⟨C.ρ γ a, hA a.1 a.2⟩
        invFun := fun a => ⟨(C.ρ γ).symm a, hA' a.1 a.2⟩
        left_inv := fun a => Subtype.ext ((C.ρ γ).symm_apply_apply a.1)
        right_inv := fun a => Subtype.ext ((C.ρ γ).apply_symm_apply a.1)
        map_mul' := fun a b => Subtype.ext (map_mul (C.ρ γ) a.1 b.1)
        map_add' := fun a b => Subtype.ext (map_add (C.ρ γ) a.1 b.1) }
    have he : (algebraMap aux_sym_7787⟮X.x⟯ K).comp (e₁ : aux_sym_7787⟮X.x⟯ →+* aux_sym_7787⟮X.x⟯) =
        ((C.ρ γ : K ≃+* K) : K →+* K).comp (algebraMap aux_sym_7787⟮X.x⟯ K) := RingHom.ext fun a => rfl
    have aux_sym_6778 := Algebra.trace_eq_of_equiv_equiv e₁ (C.ρ γ) he φ
    rw [hφ γ (hγ γ)] at aux_sym_6778
    have h2 : e₁ (Algebra.trace aux_sym_7787⟮X.x⟯ K φ) = Algebra.trace aux_sym_7787⟮X.x⟯ K φ := by
      conv_lhs => rw [aux_sym_6778]
      exact e₁.apply_symm_apply _
    have h3 : C.ρ γ ((Algebra.trace aux_sym_7787⟮X.x⟯ K φ : aux_sym_7787⟮X.x⟯) : K) = (Algebra.trace aux_sym_7787⟮X.x⟯ K φ : K) :=
      congrArg Subtype.val h2
    have h4 : aeval X.x (aux_sym_79 X φ) = ((Algebra.trace aux_sym_7787⟮X.x⟯ K φ : aux_sym_7787⟮X.x⟯) : K) := by
      calc aeval X.x (aux_sym_79 X φ) = aeval (algebraMap aux_sym_7787⟮X.x⟯ K (AdjoinSimple.gen aux_sym_7787 X.x)) (aux_sym_79 X φ) := rfl
        _ = algebraMap aux_sym_7787⟮X.x⟯ K (aeval (AdjoinSimple.gen aux_sym_7787 X.x) (aux_sym_79 X φ)) :=
          Polynomial.aeval_algebraMap_apply K _ _
        _ = _ := by rw [ht]; rfl
    have h5 : aeval X.x ((aux_sym_79 X φ).map (γ : aux_sym_7787 →+* aux_sym_7787)) = aeval X.x (aux_sym_79 X φ) := by
      rw [← AuxNs1283.aeval_lem C γ X.x hx, h4, h3]
    have h_step_11660 := (V.aux_sym_3699 aux_sym_7787 K X s b hP.branch).1
    exact transcendental_iff_injective.1 h_step_11660 h5

end aux_sym_5167.AuxNs6225.AuxNs9
