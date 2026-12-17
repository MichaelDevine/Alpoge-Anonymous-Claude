module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField8
public import Proofs.Weierstrass.WeierstrassGaloisNumberFieldLe4
import Proofs.General.AuxLemmas1051
import Proofs.Weierstrass.WeierstrassNumberFieldMatrix7

@[expose] public section

namespace AuxNs3019.AuxNs273


open aux_sym_4157 UpperHalfPlane
open scoped MatrixGroups

private lemma alg_hom_eq_of_weierstrass_ring_hom_lem_4 {F M : Type} [Field F] [Field M] [Algebra F M]
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} {κ : M →+* ℂ} {ζ : M}
    (P : aux_decl_720 F M W p κ ζ) :
    aux_sym_10519 P.τ = κ (algebraMap F M (aux_sym_4971 W)) := by
  obtain ⟨Λ, hΛ, hτ, -⟩ := P.lattice
  have h_step_49070 : (W.map (κ.comp (algebraMap F M))).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).2 hΔ
  rw [eq_of_weierstrass_complex_lem_7 aux_lem_26786.2.2.2.1 _ h_step_49070 Λ hΛ P.τ hτ]
  simp [aux_sym_4971, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]

theorem weierstrass_galois_ne_zero_of_prime_lem {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ) (p : ℕ)
    [Fact p.Prime] (hp : 1000 ≤ p) (τ : ℍ) (j : L) (hj : ι j = aux_sym_10519 τ) (h0 : j ≠ 0)
    (h1728 : j ≠ 1728) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra L M) (_ : FiniteDimensional L M)
      (_ : IsGalois L M) (κ : M →+* ℂ) (ζ : M) (W : WeierstrassCurve L)
      (P : aux_decl_720 L M W p κ ζ) (γ : SL(2, ℤ)),
      κ.comp (algebraMap L M) = ι ∧ IsPrimitiveRoot ζ p ∧ W.Δ ≠ 0 ∧ aux_sym_4971 W = j ∧ P.τ = γ • τ := by
  have hjm : j - 1728 ≠ 0 := sub_ne_zero.2 h1728
  have hΔ : (WeierstrassCurve.ofJNe0Or1728 j).Δ ≠ 0 := by
    rw [WeierstrassCurve.ofJNe0Or1728_Δ]
    exact mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ hjm)
  have h_step_24634 : aux_sym_4971 (WeierstrassCurve.ofJNe0Or1728 j) = j := by
    rw [aux_sym_4971, WeierstrassCurve.ofJNe0Or1728_c₄, WeierstrassCurve.ofJNe0Or1728_Δ]
    field_simp
  obtain ⟨M, h_step_43354, iN, iA, aux_sym_10537, h_step_49723, κ, ζ, aux_sym_7879, e, τ', h_step_30850, -, hζ, hκ, -, he, h_step_6662, hcyc, -⟩ :=
    aux_lem_25789 L _ _ ι p hΔ hΔ hp
  let P : aux_decl_720 L M (aux_sym_7879 0) p κ ζ :=
    { e := e 0
      aux_sym_8880 := (he 0).1
      fld_1920 := (he 0).2
      τ := τ' 0
      lattice := h_step_6662 0
      cyclotomic := fun σ A hA => hcyc σ 0 A hA }
  have h_step_36501 : (aux_sym_7879 0).Δ ≠ 0 := by rw [h_step_30850]; exact hΔ
  have h_step_2478 : aux_sym_10519 τ = aux_sym_10519 P.τ := by
    rw [alg_hom_eq_of_weierstrass_ring_hom_lem_4 h_step_36501 P, h_step_30850, h_step_24634, ← RingHom.comp_apply, hκ, hj]
  obtain ⟨γ, hγ⟩ := (aux_lem_26786.1.2 τ P.τ).1 h_step_2478
  exact ⟨M, h_step_43354, iN, iA, aux_sym_10537, h_step_49723, κ, ζ, aux_sym_7879 0, P, γ, hκ, hζ, h_step_36501, by rw [h_step_30850]; exact h_step_24634, hγ.symm⟩

end AuxNs3019.AuxNs273
