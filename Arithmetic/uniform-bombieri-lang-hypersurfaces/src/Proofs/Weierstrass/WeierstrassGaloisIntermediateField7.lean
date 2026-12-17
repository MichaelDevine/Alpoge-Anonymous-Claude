module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateFieldMem

@[expose] public section

namespace AuxNs3019

open IsDedekindDomain NumberField WeierstrassCurve Module

open Classical in
private noncomputable def aux_sym_5229 {F : Type} [Field F] {W : WeierstrassCurve F} :
    auxDef_4766 W → Finset (AlgebraicClosure F)
  | .zero => ∅
  | .some x y _ => {x, y}

open Classical in
private lemma mem_of_weierstrass_intermediate_field_lem {F : Type} [Field F] {W : WeierstrassCurve F}
    (L : IntermediateField F (AlgebraicClosure F)) (T : auxDef_4766 W)
    (hT : ∀ x ∈ aux_sym_5229 T, x ∈ L) : T ∈ (Affine.Point.map (W' := W) L.val).range := by
  rcases T with _ | ⟨x, y, h⟩
  · exact ⟨0, rfl⟩
  have hx : x ∈ L := hT x (by simp [aux_sym_5229])
  have hy : y ∈ L := hT y (by simp [aux_sym_5229])
  have hL : (W.baseChange L).toAffine.Nonsingular ⟨x, hx⟩ ⟨y, hy⟩ :=
    (Affine.baseChange_nonsingular W L.val.injective _ _).mp h
  exact ⟨.some _ _ hL, rfl⟩

open Classical in
theorem galois_number_field_ne_zero_of_weierstrass_lem (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F)
    (p : ℕ) [Fact p.Prime] (e : (Fin 2 → ZMod p) →+ auxDef_4766 W) (he : Function.Injective e)
    (hs : ∀ σ, ∃ c : ZMod p, ∀ a, aux_sym_5431 W σ (e a) = e (c • a)) (u : AlgebraicClosure F) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (_ : IsGalois F L)
      (ι : L →ₐ[F] AlgebraicClosure F) (h_step_54936 : L)
      (eL : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point),
      ι h_step_54936 = u ∧ (∀ a, Affine.Point.map (W' := W) ι (eL a) = e a) ∧ Function.Injective eL ∧
      ∀ σ : L ≃ₐ[F] L, ∃ c : ZMod p, c ≠ 0 ∧
        ∀ a, Affine.Point.map (W' := W) (σ : L →ₐ[F] L) (eL a) = eL (c • a) := by
  classical
  obtain ⟨h_step_43083, hfin, h_step_43967, hS⟩ := galois_intermediate_field_of_number_field_lem F
    (insert u (Finset.univ.biUnion fun a ↦ aux_sym_5229 (e a)))
  have : NumberField h_step_43083 := NumberField.of_module_finite F h_step_43083
  let _ : DecidableEq h_step_43083 := fun a b ↦ Classical.propDecidable (a = b)
  have hrange : ∀ a, e a ∈ (Affine.Point.map (W' := W) h_step_43083.val).range := fun a ↦
    mem_of_weierstrass_intermediate_field_lem h_step_43083 (e a) fun x hx ↦
      hS x (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, hx⟩))
  have hinj : Function.Injective (Affine.Point.map (W' := W) h_step_43083.val) :=
    Affine.Point.map_injective _
  choose g hg using hrange
  let eL : (Fin 2 → ZMod p) →+ (W.baseChange h_step_43083).toAffine.Point :=
    { toFun := g
      map_zero' := hinj (by rw [hg, map_zero, map_zero])
      map_add' := fun a b ↦ hinj (by rw [map_add, hg, hg, hg, map_add]) }
  have h_step_47537 : ∀ a, Affine.Point.map (W' := W) h_step_43083.val (eL a) = e a := hg
  have h_step_16241 : Function.Injective eL := fun a b hab ↦ he (by rw [← h_step_47537, ← h_step_47537, hab])
  refine ⟨h_step_43083, inferInstance, inferInstance, inferInstance, h_step_43967, h_step_43083.val,
    ⟨u, hS u (Finset.mem_insert_self _ _)⟩, eL, rfl, h_step_47537, h_step_16241, fun σ ↦ ?_⟩
  let τ := σ.liftNormal (AlgebraicClosure F)
  have hτ : (τ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F).comp h_step_43083.val =
      h_step_43083.val.comp (σ : h_step_43083 →ₐ[F] h_step_43083) := by
    ext x
    exact σ.liftNormal_commutes (AlgebraicClosure F) x
  obtain ⟨c, hc⟩ := hs τ
  have key : ∀ a, Affine.Point.map (W' := W) (σ : h_step_43083 →ₐ[F] h_step_43083) (eL a) = eL (c • a) := fun a ↦
    hinj (by
      rw [Affine.Point.map_map, ← hτ, ← Affine.Point.map_map, h_step_47537, h_step_47537]
      exact hc a)
  refine ⟨c, fun hc0 ↦ ?_, key⟩
  obtain ⟨a, ha⟩ := exists_ne (0 : Fin 2 → ZMod p)
  have h_step_25961 : Function.Injective (Affine.Point.map (W' := W) (σ : h_step_43083 →ₐ[F] h_step_43083)) :=
    Affine.Point.map_injective _
  exact ha (h_step_16241 (h_step_25961 (by rw [key, hc0, zero_smul, map_zero, map_zero])))

end AuxNs3019
