module
public import Proofs.ArtinGalois.CorollariesGaloisMem6

@[expose] public section

namespace Corollaries

open IsDedekindDomain NumberField WeierstrassCurve Module

open Classical in
private noncomputable def absDef_282 {F : Type} [Field F] {W : WeierstrassCurve F} :
    SchemesCurvesStruct92 W → Finset (AlgebraicClosure F)
  | .zero => ∅
  | .some x y _ => {x, y}

open Classical in
private lemma artin_galois_mem_lem_356 {F : Type} [Field F] {W : WeierstrassCurve F}
    (L : IntermediateField F (AlgebraicClosure F)) (T : SchemesCurvesStruct92 W)
    (hT : ∀ x ∈ absDef_282 T, x ∈ L) : T ∈ (Affine.Point.map (W' := W) L.val).range := by
  rcases T with _ | ⟨x, y, h⟩
  · exact ⟨0, rfl⟩
  have hx : x ∈ L := hT x (by simp [absDef_282])
  have hy : y ∈ L := hT y (by simp [absDef_282])
  have hL : (W.baseChange L).toAffine.Nonsingular ⟨x, hx⟩ ⟨y, hy⟩ :=
    (Affine.baseChange_nonsingular W L.val.injective _ _).mp h
  exact ⟨.some _ _ hL, rfl⟩

open Classical in
theorem GaloisZmodPrimeStruct (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F)
    (p : ℕ) [Fact p.Prime] (e : (Fin 2 → ZMod p) →+ SchemesCurvesStruct92 W) (he : Function.Injective e)
    (hs : ∀ σ, ∃ c : ZMod p, ∀ a, schemesCurvesDef_452 W σ (e a) = e (c • a)) (u : AlgebraicClosure F) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (_ : IsGalois F L)
      (ι : L →ₐ[F] AlgebraicClosure F) (h_step_hyp_62058 : L)
      (eL : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point),
      ι h_step_hyp_62058 = u ∧ (∀ a, Affine.Point.map (W' := W) ι (eL a) = e a) ∧ Function.Injective eL ∧
      ∀ σ : L ≃ₐ[F] L, ∃ c : ZMod p, c ≠ 0 ∧
        ∀ a, Affine.Point.map (W' := W) (σ : L →ₐ[F] L) (eL a) = eL (c • a) := by
  classical
  obtain ⟨h_eq_hyp_7516, hfin, h_step_hyp_49662, hS⟩ := galois_mem_lem_6 F
    (insert u (Finset.univ.biUnion fun a ↦ absDef_282 (e a)))
  have : NumberField h_eq_hyp_7516 := NumberField.of_module_finite F h_eq_hyp_7516
  let _ : DecidableEq h_eq_hyp_7516 := fun a b ↦ Classical.propDecidable (a = b)
  have hrange : ∀ a, e a ∈ (Affine.Point.map (W' := W) h_eq_hyp_7516.val).range := fun a ↦
    artin_galois_mem_lem_356 h_eq_hyp_7516 (e a) fun x hx ↦
      hS x (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, hx⟩))
  have hinj : Function.Injective (Affine.Point.map (W' := W) h_eq_hyp_7516.val) :=
    Affine.Point.map_injective _
  choose g hg using hrange
  let eL : (Fin 2 → ZMod p) →+ (W.baseChange h_eq_hyp_7516).toAffine.Point :=
    { toFun := g
      map_zero' := hinj (by rw [hg, map_zero, map_zero])
      map_add' := fun a b ↦ hinj (by rw [map_add, hg, hg, hg, map_add]) }
  have h_mem_hyp_3708 : ∀ a, Affine.Point.map (W' := W) h_eq_hyp_7516.val (eL a) = e a := hg
  have h_inj_hyp_98 : Function.Injective eL := fun a b hab ↦ he (by rw [← h_mem_hyp_3708, ← h_mem_hyp_3708, hab])
  refine ⟨h_eq_hyp_7516, inferInstance, inferInstance, inferInstance, h_step_hyp_49662, h_eq_hyp_7516.val,
    ⟨u, hS u (Finset.mem_insert_self _ _)⟩, eL, rfl, h_mem_hyp_3708, h_inj_hyp_98, fun σ ↦ ?_⟩
  let τ := σ.liftNormal (AlgebraicClosure F)
  have hτ : (τ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F).comp h_eq_hyp_7516.val =
      h_eq_hyp_7516.val.comp (σ : h_eq_hyp_7516 →ₐ[F] h_eq_hyp_7516) := by
    ext x
    exact σ.liftNormal_commutes (AlgebraicClosure F) x
  obtain ⟨c, hc⟩ := hs τ
  have key : ∀ a, Affine.Point.map (W' := W) (σ : h_eq_hyp_7516 →ₐ[F] h_eq_hyp_7516) (eL a) = eL (c • a) := fun a ↦
    hinj (by
      rw [Affine.Point.map_map, ← hτ, ← Affine.Point.map_map, h_mem_hyp_3708, h_mem_hyp_3708]
      exact hc a)
  refine ⟨c, fun hc0 ↦ ?_, key⟩
  obtain ⟨a, ha⟩ := exists_ne (0 : Fin 2 → ZMod p)
  have h_inj_hyp_160 : Function.Injective (Affine.Point.map (W' := W) (σ : h_eq_hyp_7516 →ₐ[F] h_eq_hyp_7516)) :=
    Affine.Point.map_injective _
  exact ha (h_inj_hyp_98 (h_inj_hyp_160 (by rw [key, hc0, zero_smul, map_zero, map_zero])))

end Corollaries
