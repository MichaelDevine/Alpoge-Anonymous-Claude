module
public import Proofs.WittVector.WittMvpolyPolyDefs2

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs60

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] {σ A : Type} [CommRing A] [Algebra k A]

private theorem witt_coeff_of_mvpoly_lem_2 (y : σ → WittVector p A) (G : MvPolynomial σ ℤ) :
    aeval (fun l => (y l).coeff 0) (map (Int.castRingHom k) G) =
      WittVector.constantCoeff (aeval y G) := by
  have : ((aeval fun l => (y l).coeff 0 : MvPolynomial σ k →ₐ[k] A) : _ →+* A).comp
      (map (Int.castRingHom k)) = WittVector.constantCoeff.comp (aeval y).toRingHom :=
    ringHom_ext (fun r => by simp) fun i => by simp [WittVector.constantCoeff_apply]
  exact RingHom.congr_fun this G

theorem aux_lem_4533 : auxDef_5847 := by
  intro hW p _ k _ _ 𝒞 J 𝒮 𝒜 ρ A _ _ y hy aux_sym_5952
  let ξ : 𝒮.Base →+* WittVector p A := ρ.toBase.liftOfSurjective ρ.aux_sym_2146
    ⟨(aeval y).toRingHom, fun G hG => by
      rw [ρ.ring_hom_fld_8] at hG
      exact hy G hG⟩
  have hξ (G) : ξ (ρ.toBase G) = aeval y G := RingHom.liftOfSurjective_comp_apply _ _ _ G
  have aux_sym_5181 : RingHom.ker ρ.mvpoly_alg_hom_fld ≤
      RingHom.ker (aeval fun l => (y l).coeff 0 : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k →ₐ[k] A) := by
    rw [ρ.ring_hom_fld]
    refine sup_le (Ideal.map_le_iff_le_comap.2 fun F hF => ?_) fun G hG => aux_sym_5952 G hG
    simp [RingHom.mem_ker, witt_coeff_of_mvpoly_lem_2, hy F hF]
  let x : 𝒮.Red →ₐ[k] A := ρ.mvpoly_alg_hom_fld.liftOfSurjective ρ.fld_1298
    (aeval fun l => (y l).coeff 0) fun G hG => aux_sym_5181 hG
  have hx (G) : x (ρ.mvpoly_alg_hom_fld G) = aeval (fun l => (y l).coeff 0) G :=
    AlgHom.liftOfSurjective_apply _ _ _ _ G
  have h_step_23599 (G) : x (𝒮.red (ρ.toBase G)) = (aeval y G).coeff 0 := by
    rw [ρ.fld_2137, hx, witt_coeff_of_mvpoly_lem_2, WittVector.constantCoeff_apply]
  have hcomp : WittVector.constantCoeff.comp ξ = (x : 𝒮.Red →+* A).comp 𝒮.red := by
    ext a
    obtain ⟨G, rfl⟩ := ρ.aux_sym_2146 a
    rw [RingHom.comp_apply, RingHom.comp_apply, hξ, WittVector.constantCoeff_apply]
    exact (h_step_23599 G).symm
  refine ⟨x, fun a => (ξ a).coeff 1, ?_, fun l => by simp [hx], h_step_23599, fun G => by simp only [hξ]⟩
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact ⟨fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  have : CharP A p := charP_of_injective_algebraMap' k p
  rw [← hcomp]
  exact (hW p A).comp ξ

end aux_sym_5167.aux_sym_6953.AuxNs60
