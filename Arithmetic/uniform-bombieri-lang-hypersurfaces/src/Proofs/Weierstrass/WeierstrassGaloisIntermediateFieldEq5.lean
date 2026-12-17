module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix2
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrixEq5
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrixIff

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

private theorem alg_hom_eq_lem_188 (hL : IsGalois ℚ L) (ι : L →+* ℂ) (τ : ℂ ≃+* ℂ) :
    ∃ s : L ≃ₐ[ℚ] L, ∀ x, τ (ι x) = ι (s x) := by
  let : Algebra L ℂ := ι.toAlgebra
  have : IsScalarTower ℚ L ℂ := IsScalarTower.of_algebraMap_eq fun x => by
    simp [RingHom.algebraMap_toAlgebra]
  let τ' : ℂ ≃ₐ[ℚ] ℂ := AlgEquiv.ofRingEquiv (f := τ) fun x => by simp
  exact ⟨τ'.restrictNormal L, fun x => (τ'.restrictNormal_commutes L x).symm⟩

omit [NumberField F] in
private theorem ring_hom_zmod_eq_of_alg_hom_lem (f : Frame W p L) (hj : aux_sym_4971 W ≠ 0) (hj' : aux_sym_4971 W ≠ 1728)
    (hp : 1000 ≤ p) (s : L ≃ₐ[ℚ] L) (a : F →+* L) (hsa : (s : L →+* L).comp a = a) (τ : ℂ ≃+* ℂ)
    (hτ : ∀ x, τ (f.ι x) = f.ι (s x)) {Λ : PeriodPair} {c : ℂ}
    (hΛ : weierstrassComplexDef_10 (W.map (f.ι.comp a)) Λ) (hc : c ≠ 0)
    (h_step_27084 : ∀ z, z ∈ Λ.lattice ↔ ∃ ω ∈ (aux_sym_2315 (f.τ a)).lattice, z = c * ω)
    (h : (W.map (f.ι.comp a)).map (τ : ℂ →+* ℂ) = W.map (f.ι.comp a)) :
    ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧ ∀ v,
      auxDef_8265 (τ : ℂ →+* ℂ) h (aux_sym_8733 (W.map (f.ι.comp a)) Λ (c * aux_sym_728 p v (f.τ a))) =
        aux_sym_8733 (W.map (f.ι.comp a)) Λ (c * aux_sym_728 p ((ε • f.S s a) *ᵥ v) (f.τ a)) := by
  have key : ∀ b, (s : L →+* L).comp a = b → ∀ (h_step_42910 : weierstrassComplexDef_10 (W.map (f.ι.comp b)) Λ)
      (h_step_2093 : ∀ z, z ∈ Λ.lattice ↔ ∃ ω ∈ (aux_sym_2315 (f.τ b)).lattice, z = c * ω)
      (h₂ : (W.map (f.ι.comp a)).map (τ : ℂ →+* ℂ) = W.map (f.ι.comp b)),
      ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧ ∀ v,
        auxDef_8265 (τ : ℂ →+* ℂ) h₂
            (aux_sym_8733 (W.map (f.ι.comp a)) Λ (c * aux_sym_728 p v (f.τ a))) =
          aux_sym_8733 (W.map (f.ι.comp b)) Λ (c * aux_sym_728 p ((ε • f.S s a) *ᵥ v) (f.τ b)) := by
    rintro b rfl h_step_42910 h_step_2093 h₂
    exact ring_hom_zmod_eq_of_alg_hom_lem_3 f hj hj' hp s a τ hτ hΛ hc h_step_27084 h_step_42910 hc h_step_2093 h₂
  exact key a hsa hΛ h_step_27084 h

theorem le_of_intermediate_field_finrank_lem {B : ℕ → ℕ} (hB : weierstrassNumberFieldFinrankDef_71 B) (f : Frame W p L) (hΔ : W.Δ ≠ 0)
    (hj : aux_sym_4971 W ≠ 0) (hj' : aux_sym_4971 W ≠ 1728) (aux_sym_7610 : weierstrassRingHomComplexDef_3 W) (hp : 1000 ≤ p) (a : F →+* L)
    (H : Subgroup (L ≃ₐ[ℚ] L)) (hH : ∀ s ∈ H, (s : L →+* L).comp a = a ∧ matrixZmodDef_25 (f.S s a)) {m : ℕ}
    (hm : finrank ℚ (IntermediateField.fixedField H) ≤ m) : p ≤ B m := by
  have := f.aux_sym_2496
  set K := IntermediateField.fixedField H
  have haK : ∀ x, a x ∈ K := fun x => (IntermediateField.mem_fixedField_iff H _).2 fun s hs =>
    RingHom.congr_fun (hH s hs).1 x
  let a' : F →+* K := a.codRestrict K.toSubfield haK
  let κ : K →+* ℂ := f.ι.comp (algebraMap K L)
  have hκ : κ.comp a' = f.ι.comp a := rfl
  obtain ⟨Λ, c, hΛ, hc, h_step_27084⟩ := complex_iff_of_ring_hom_lem_3 f hΔ a
  obtain ⟨e, ⟨he, -⟩, aux_sym_398⟩ := zmod_eq_of_weierstrass_prime_lem (f.τ a) p hΛ hc h_step_27084
  have hP : addOrderOf (e (Pi.single 0 1)) = p := by
    refine addOrderOf_eq_prime ?_ ?_
    · rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul, map_zero]
    · rw [Ne, ← map_zero e, he.eq_iff]
      exact fun h0 => (one_ne_zero : (1 : ZMod p) ≠ 0) (by simpa using congr_fun h0 0)
  rw [← hP]
  refine le_of_finrank_ring_hom_lem_3 hB hΔ aux_sym_7610 (f.ι.comp a) a' κ hκ hm _ (by rw [hP]; exact
    (Fact.out : p.Prime).pos) ?_
  intro τ h h_step_48269
  obtain ⟨s, hs⟩ := alg_hom_eq_lem_188 f.aux_sym_2496 f.ι τ
  have h_step_53213 : s ∈ H := by
    rw [← IntermediateField.fixingSubgroup_fixedField H]
    rintro ⟨x, hx⟩
    exact f.ι.injective ((hs x).symm.trans (h_step_48269 ⟨x, hx⟩))
  obtain ⟨hsa, d, hd⟩ := hH s h_step_53213
  obtain ⟨ε, -, hε⟩ := ring_hom_zmod_eq_of_alg_hom_lem f hj hj' hp s a hsa τ hs hΛ hc h_step_27084 h
  have h1 := hε (Pi.single 0 1)
  rw [← aux_sym_398, ← aux_sym_398] at h1
  rw [h1, hd, smul_smul, Matrix.smul_mulVec, Matrix.one_mulVec,
    ← ZMod.natCast_zmod_val (ε * d), Nat.cast_smul_eq_nsmul, map_nsmul]
  exact (AddSubgroup.zmultiples _).nsmul_mem (AddSubgroup.mem_zmultiples _) _

end AuxNs3019.AuxNs273
