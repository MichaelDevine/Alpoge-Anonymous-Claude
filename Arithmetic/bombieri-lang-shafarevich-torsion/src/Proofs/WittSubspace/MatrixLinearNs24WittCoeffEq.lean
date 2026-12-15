module
public import Proofs.WittSubspace.AbelianHeightsMvpolyPolyStruct84

@[expose] public section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs24

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] {σ A : Type} [CommRing A] [Algebra k A]

private theorem witt_coeff_eq_of_mvpoly_lem_2 (y : σ → WittVector p A) (G : MvPolynomial σ ℤ) :
    aeval (fun l => (y l).coeff 0) (map (Int.castRingHom k) G) =
      WittVector.constantCoeff (aeval y G) := by
  have : ((aeval fun l => (y l).coeff 0 : MvPolynomial σ k →ₐ[k] A) : _ →+* A).comp
      (map (Int.castRingHom k)) = WittVector.constantCoeff.comp (aeval y).toRingHom :=
    ringHom_ext (fun r => by simp) fun i => by simp [WittVector.constantCoeff_apply]
  exact RingHom.congr_fun this G

theorem witt_eq_lem_36 : IsWittSubspaceEqPred676 := by
  intro hW p _ k _ _ 𝒞 J 𝒮 𝒜 ρ A _ _ y hy matrix_eq_zero_lem_168
  let ξ : 𝒮.Base →+* WittVector p A := ρ.toBase.liftOfSurjective ρ.surj_eq_lem_6
    ⟨(aeval y).toRingHom, fun G hG => by
      rw [ρ.prop_fld_2384] at hG
      exact hy G hG⟩
  have hξ (G) : ξ (ρ.toBase G) = aeval y G := RingHom.liftOfSurjective_comp_apply _ _ _ G
  have det_exists_lem_30 : RingHom.ker ρ.mvpoly_poly_fld ≤
      RingHom.ker (aeval fun l => (y l).coeff 0 : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k →ₐ[k] A) := by
    rw [ρ.prop_fld_774]
    refine sup_le (Ideal.map_le_iff_le_comap.2 fun F hF => ?_) fun G hG => matrix_eq_zero_lem_168 G hG
    simp [RingHom.mem_ker, witt_coeff_eq_of_mvpoly_lem_2, hy F hF]
  let x : 𝒮.Red →ₐ[k] A := ρ.mvpoly_poly_fld.liftOfSurjective ρ.surj_fld_4
    (aeval fun l => (y l).coeff 0) fun G hG => det_exists_lem_30 hG
  have hx (G) : x (ρ.mvpoly_poly_fld G) = aeval (fun l => (y l).coeff 0) G :=
    AlgHom.liftOfSurjective_apply _ _ _ _ G
  have h_step_hyp_26672 (G) : x (𝒮.red (ρ.toBase G)) = (aeval y G).coeff 0 := by
    rw [ρ.prop_fld_1686, hx, witt_coeff_eq_of_mvpoly_lem_2, WittVector.constantCoeff_apply]
  have hcomp : WittVector.constantCoeff.comp ξ = (x : 𝒮.Red →+* A).comp 𝒮.red := by
    ext a
    obtain ⟨G, rfl⟩ := ρ.surj_eq_lem_6 a
    rw [RingHom.comp_apply, RingHom.comp_apply, hξ, WittVector.constantCoeff_apply]
    exact (h_step_hyp_26672 G).symm
  refine ⟨x, fun a => (ξ a).coeff 1, ?_, fun l => by simp [hx], h_step_hyp_26672, fun G => by simp only [hξ]⟩
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact ⟨fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  have : CharP A p := charP_of_injective_algebraMap' k p
  rw [← hcomp]
  exact (hW p A).comp ξ

end Arithmetic2.AbelianHeights.MatrixLinearNs24
