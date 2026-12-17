module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix15

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F L : Type} [Field F] [Field L] [Algebra F L]

private lemma weierstrass_alg_hom_eq_lem_4 {W : WeierstrassCurve F} (P : (W.baseChange L).toAffine.Point) :
    WeierstrassCurve.Affine.Point.map (W' := W) ((1 : L ≃ₐ[F] L) : L →ₐ[F] L) P = P := by
  cases P <;> rfl

private lemma of_zmod_lem_234 {W : WeierstrassCurve F} {p : ℕ}
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) : AuxNs2996 e 1 1 := by
  intro v
  rw [weierstrass_alg_hom_eq_lem_4, Matrix.one_mulVec]

private lemma of_weierstrass_matrix_lem_2 {W : WeierstrassCurve F} {p : ℕ}
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} {σ τ : L ≃ₐ[F] L}
    {M N : Matrix (Fin 2) (Fin 2) (ZMod p)} (hσ : AuxNs2996 e σ M)
    (hτ : AuxNs2996 e τ N) : AuxNs2996 e (σ * τ) (M * N) := by
  intro v
  have hc : ((σ * τ : L ≃ₐ[F] L) : L →ₐ[F] L) = (σ : L →ₐ[F] L).comp (τ : L →ₐ[F] L) := by
    ext x
    rfl
  rw [hc, ← WeierstrassCurve.Affine.Point.map_map, hτ v, hσ, Matrix.mulVec_mulVec]

private lemma matrix_zmod_of_weierstrass_lem {W : WeierstrassCurve F} {p : ℕ}
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} {σ : L ≃ₐ[F] L}
    {g : GL (Fin 2) (ZMod p)} (hσ : AuxNs2996 e σ (g : Matrix (Fin 2) (Fin 2) (ZMod p))) :
    AuxNs2996 e σ⁻¹ ((g⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  intro v
  have aux_sym_6589 : v = (g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec
      (((g⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v) := by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  have hc : ((σ⁻¹ : L ≃ₐ[F] L) : L →ₐ[F] L).comp (σ : L →ₐ[F] L) =
      ((1 : L ≃ₐ[F] L) : L →ₐ[F] L) := by
    ext x
    exact σ.symm_apply_apply x
  conv_lhs => rw [aux_sym_6589, ← hσ, WeierstrassCurve.Affine.Point.map_map, hc, weierstrass_alg_hom_eq_lem_4]

private lemma matrix_alg_hom_exists_of_weierstrass_lem {W : WeierstrassCurve F} {p : ℕ}
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} {g : GL (Fin 2) (ZMod p)}
    (hg : g ∈ weierstrassMatrixAlgHomDef e) :
    ∃ σ : L ≃ₐ[F] L, AuxNs2996 e σ (g : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one => exact ⟨1, of_zmod_lem_234 e⟩
  | mul x y _ _ hx hy =>
    obtain ⟨σ, hσ⟩ := hx
    obtain ⟨τ, hτ⟩ := hy
    exact ⟨σ * τ, by rw [Units.val_mul]; exact of_weierstrass_matrix_lem_2 hσ hτ⟩
  | inv x _ hx =>
    obtain ⟨σ, hσ⟩ := hx
    exact ⟨σ⁻¹, matrix_zmod_of_weierstrass_lem hσ⟩

private lemma of_weierstrass_zmod_lem {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]
    {e₀ e : (Fin 2 → ZMod p) →+ auxDef_4766 W} (h₀ : weierstrassZmodDef_3 W p e₀)
    (he : Function.Injective e) : weierstrassZmodDef_3 W p e := by
  have hsub : ∀ f : (Fin 2 → ZMod p) →+ auxDef_4766 W,
      Set.range f ⊆ {T | p • T = 0} := by
    rintro f _ ⟨v, rfl⟩
    have aux_sym_6589 : p • v = 0 := by
      ext i
      simp
    simp only [Set.mem_ofPred_eq, ← map_nsmul, aux_sym_6589, map_zero]
  have h_step_25273 : Set.range e₀ = {T | p • T = 0} :=
    Set.Subset.antisymm (hsub e₀) fun T hT => h₀.2 T hT
  have heq : Set.range e = {T | p • T = 0} := by
    refine Set.eq_of_subset_of_ncard_le (hsub e) ?_ (h_step_25273 ▸ Set.finite_range e₀)
    rw [← h_step_25273, Set.ncard_range_of_injective h₀.1, Set.ncard_range_of_injective he]
  refine ⟨he, fun T hT => ?_⟩
  have hT' : T ∈ Set.range e := by
    rw [heq]
    exact hT
  exact hT'

variable [NumberField F] [hL : NumberField L] [aux_sym_2575 : FiniteDimensional F L] [IsGalois F L]
include hL aux_sym_2575

theorem zmod_mem_of_weierstrass_prime_lem (h_step_39657 : weierstrassNumberFieldZmodDef) {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ}
    [Fact p.Prime] (hp : 3 ≤ p) (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e) (aux_sym_7719 : ∀ T, p • T = 0 → T ∈ e.range) (h : ¬ weierstrassMatrixZmodDef_4 W p) :
    ¬ ∀ s : SL(2, ZMod p), (s : GL (Fin 2) (ZMod p)) ∈ weierstrassMatrixAlgHomDef e := by
  have _ := aux_sym_7719
  have _ := hL
  have _ := aux_sym_2575
  intro hs
  apply h
  obtain ⟨e₀, he₀, -⟩ := h_step_39657 F W p hΔ hp
  let ι : L →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  let _ : Algebra L (AlgebraicClosure F) := ι.toRingHom.toAlgebra
  have : IsScalarTower F L (AlgebraicClosure F) :=
    IsScalarTower.of_algebraMap_eq fun x => (ι.commutes x).symm
  refine ⟨(WeierstrassCurve.Affine.Point.map (W' := W) ι).comp e,
    of_weierstrass_zmod_lem he₀
      ((WeierstrassCurve.Affine.Point.map_injective (W' := W) ι).comp he), fun g => ?_⟩
  obtain ⟨σ, hσ⟩ := matrix_alg_hom_exists_of_weierstrass_lem (hs g)
  refine ⟨σ.liftNormal (AlgebraicClosure F), fun v => ?_⟩
  have hc : ((σ.liftNormal (AlgebraicClosure F) : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
      AlgebraicClosure F →ₐ[F] AlgebraicClosure F).comp ι = ι.comp (σ : L →ₐ[F] L) := by
    ext x
    exact σ.liftNormal_commutes (AlgebraicClosure F) x
  simp only [aux_sym_5431, AddMonoidHom.comp_apply, WeierstrassCurve.Affine.Point.map_map, hc]
  rw [← WeierstrassCurve.Affine.Point.map_map, hσ v]
  rfl

end AuxNs3019
