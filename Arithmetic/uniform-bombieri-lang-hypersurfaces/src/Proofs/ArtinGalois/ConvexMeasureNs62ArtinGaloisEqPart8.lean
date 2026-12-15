module
public import Proofs.AbelianHeights.ConvexMeasureNs62AbelianHeights402
public import Proofs.AbelianHeights.ConvexMeasureNs62AbelianHeightsExists
public import Proofs.AbelianHeights.ConvexMeasureNs62ZmodIff64

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

private theorem artin_galois_eq_of_galois_lem_20 (hL : IsGalois ℚ L) (ι : L →+* ℂ) (τ : ℂ ≃+* ℂ) :
    ∃ s : L ≃ₐ[ℚ] L, ∀ x, τ (ι x) = ι (s x) := by
  let : Algebra L ℂ := ι.toAlgebra
  have : IsScalarTower ℚ L ℂ := IsScalarTower.of_algebraMap_eq fun x => by
    simp [RingHom.algebraMap_toAlgebra]
  let τ' : ℂ ≃ₐ[ℚ] ℂ := AlgEquiv.ofRingEquiv (f := τ) fun x => by simp
  exact ⟨τ'.restrictNormal L, fun x => (τ'.restrictNormal_commutes L x).symm⟩

omit [NumberField F] in
private theorem zmod_eq_lem_734 (f : Frame W p L) (hj : jInv W ≠ 0) (hj' : jInv W ≠ 1728)
    (hp : 1000 ≤ p) (s : L ≃ₐ[ℚ] L) (a : F →+* L) (hsa : (s : L →+* L).comp a = a) (τ : ℂ ≃+* ℂ)
    (hτ : ∀ x, τ (f.ι x) = f.ι (s x)) {Λ : PeriodPair} {c : ℂ}
    (hΛ : IsAbelianHeightsEqPred336 (W.map (f.ι.comp a)) Λ) (hc : c ≠ 0)
    (h_card_le_hyp_218 : ∀ z, z ∈ Λ.lattice ↔ ∃ ω ∈ (abelianHeightsDef_192 (f.τ a)).lattice, z = c * ω)
    (h : (W.map (f.ι.comp a)).map (τ : ℂ →+* ℂ) = W.map (f.ι.comp a)) :
    ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧ ∀ v,
      IsAbelianHeightsExistsPred162 (τ : ℂ →+* ℂ) h (matrixMatrixDef_236 (W.map (f.ι.comp a)) Λ (c * polynomialRingsDef_88 p v (f.τ a))) =
        matrixMatrixDef_236 (W.map (f.ι.comp a)) Λ (c * polynomialRingsDef_88 p ((ε • f.S s a) *ᵥ v) (f.τ a)) := by
  have key : ∀ b, (s : L →+* L).comp a = b → ∀ (h_step_hyp_48482 : IsAbelianHeightsEqPred336 (W.map (f.ι.comp b)) Λ)
      (h_iff_hyp_6 : ∀ z, z ∈ Λ.lattice ↔ ∃ ω ∈ (abelianHeightsDef_192 (f.τ b)).lattice, z = c * ω)
      (h₂ : (W.map (f.ι.comp a)).map (τ : ℂ →+* ℂ) = W.map (f.ι.comp b)),
      ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧ ∀ v,
        IsAbelianHeightsExistsPred162 (τ : ℂ →+* ℂ) h₂
            (matrixMatrixDef_236 (W.map (f.ι.comp a)) Λ (c * polynomialRingsDef_88 p v (f.τ a))) =
          matrixMatrixDef_236 (W.map (f.ι.comp b)) Λ (c * polynomialRingsDef_88 p ((ε • f.S s a) *ᵥ v) (f.τ b)) := by
    rintro b rfl h_step_hyp_48482 h_iff_hyp_6 h₂
    exact abelian_heights_prop_lem_736 f hj hj' hp s a τ hτ hΛ hc h_card_le_hyp_218 h_step_hyp_48482 hc h_iff_hyp_6 h₂
  exact key a hsa hΛ h_card_le_hyp_218 h

theorem artin_galois_le_of_finrank_lem_2 {B : ℕ → ℕ} (hB : FinrankStruct136 B) (f : Frame W p L) (hΔ : W.Δ ≠ 0)
    (hj : jInv W ≠ 0) (hj' : jInv W ≠ 1728) (abs_eq_lem_1044 : IsAbelianHeightsExistsPred52 W) (hp : 1000 ≤ p) (a : F →+* L)
    (H : Subgroup (L ≃ₐ[ℚ] L)) (hH : ∀ s ∈ H, (s : L →+* L).comp a = a ∧ IsZmodMatrixZmodExistsPred (f.S s a)) {m : ℕ}
    (hm : finrank ℚ (IntermediateField.fixedField H) ≤ m) : p ≤ B m := by
  have := f.galois_finrank_exists_lem_2
  set K := IntermediateField.fixedField H
  have haK : ∀ x, a x ∈ K := fun x => (IntermediateField.mem_fixedField_iff H _).2 fun s hs =>
    RingHom.congr_fun (hH s hs).1 x
  let a' : F →+* K := a.codRestrict K.toSubfield haK
  let κ : K →+* ℂ := f.ι.comp (algebraMap K L)
  have hκ : κ.comp a' = f.ι.comp a := rfl
  obtain ⟨Λ, c, hΛ, hc, h_card_le_hyp_218⟩ := abelian_heights_iff_lem_40 f hΔ a
  obtain ⟨e, ⟨he, -⟩, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := zmod_eq_of_prime_lem_44 (f.τ a) p hΛ hc h_card_le_hyp_218
  have hP : addOrderOf (e (Pi.single 0 1)) = p := by
    refine addOrderOf_eq_prime ?_ ?_
    · rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul, map_zero]
    · rw [Ne, ← map_zero e, he.eq_iff]
      exact fun h0 => (one_ne_zero : (1 : ZMod p) ≠ 0) (by simpa using congr_fun h0 0)
  rw [← hP]
  refine abelian_heights_le_of_finrank_lem hB hΔ abs_eq_lem_1044 (f.ι.comp a) a' κ hκ hm _ (by rw [hP]; exact
    (Fact.out : p.Prime).pos) ?_
  intro τ h h_mem_hyp_3770
  obtain ⟨s, hs⟩ := artin_galois_eq_of_galois_lem_20 f.galois_finrank_exists_lem_2 f.ι τ
  have h_exp_le_hyp_142 : s ∈ H := by
    rw [← IntermediateField.fixingSubgroup_fixedField H]
    rintro ⟨x, hx⟩
    exact f.ι.injective ((hs x).symm.trans (h_mem_hyp_3770 ⟨x, hx⟩))
  obtain ⟨hsa, d, hd⟩ := hH s h_exp_le_hyp_142
  obtain ⟨ε, -, hε⟩ := zmod_eq_lem_734 f hj hj' hp s a hsa τ hs hΛ hc h_card_le_hyp_218 h
  have h1 := hε (Pi.single 0 1)
  rw [← matrix_linear_eq_of_mvpoly_poly_lem_12, ← matrix_linear_eq_of_mvpoly_poly_lem_12] at h1
  rw [h1, hd, smul_smul, Matrix.smul_mulVec, Matrix.one_mulVec,
    ← ZMod.natCast_zmod_val (ε * d), Nat.cast_smul_eq_nsmul, map_nsmul]
  exact (AddSubgroup.zmultiples _).nsmul_mem (AddSubgroup.mem_zmultiples _) _

end Corollaries.ConvexMeasureNs62
