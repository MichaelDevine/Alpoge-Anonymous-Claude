module
public import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq22
public import Proofs.Derivation.DerivationMvpolyAlgHomEq5

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial

namespace AuxNs3590.AuxNs5043

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem aux_lem_1893 (hρ : AuxNs70 ρ) (ω : AuxNs3590 ρ) {L : Type} [Field L] [Algebra k L] {o b : Fin (r + 1)}
    {ξ : Fin (r + 1) → L} (hξ : ω.auxDef_5983 o ξ) (hb : ω.Λ b = ∅) (h0 : ξ b ≠ 0) :
    ω.auxDef_5983 b fun j => ξ j / ξ b := by
  obtain ⟨P, hP⟩ := AuxStruct13.aux_sym_4080 (ω := ω) hρ hξ.2.2 ⟨o, hξ.1, by rw [hξ.2.1]; exact one_ne_zero⟩
  have hx : (fun j => ξ j / ξ b) = (ξ b)⁻¹ • ξ := funext fun j => by simp [div_eq_inv_mul]
  refine ⟨hb, div_self h0, fun i => ?_⟩
  rw [hx]
  exact AuxStruct13.AuxNs346.aeval_lem_2 hρ (hP.smul (inv_ne_zero h0)) i

theorem aux_eq_lem_15499 (hρ : AuxNs70 ρ) (ω : AuxNs3590 ρ) {L : Type} [Field L] [Algebra k L] {o b : Fin (r + 1)}
    {ξ : Fin (r + 1) → L} (hξ : ω.auxDef_5983 o ξ) (hb : ω.Λ b = ∅) (h0 : ξ b ≠ 0) (a : Fin ω.g)
    (D : Derivation k L L) : ω.aux_sym_42 a b (fun j => ξ j / ξ b) D = ω.aux_sym_42 a o ξ D := by
  rw [aeval_sum_mem_of_derivation_lem hρ hξ h0 a D]
  simp [AuxNs3590.aux_sym_42, hb]

end AuxNs3590.AuxNs5043

open AuxNs3590.AuxNs5043 in
theorem AuxNs3590.AuxNs5043 (h_step_10666 : numberFieldDerivationMvpolyDef_2) {k : Type} [Field k] [NumberField k] {r : ℕ}
    {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (hρ : AuxNs70 ρ) (ω : AuxNs3590 ρ) (G : ω.AuxNs4382)
    (aux_sym_2720 : ω.aux_decl_392) (aux_sym_446 : ω.aux_sym_223) (K : Type) [Field K] [Algebra k K] (o₁ : Fin (r + 1))
    (ζ : Fin (r + 1) → K) (hgen : ω.intermediateFieldMvpolyAevalDef o₁ ζ) (hΛ : ∀ b, ω.Λ b = ∅) {k' : Type} [Field k'] (f : k →+* k')
    {K' : Type} [Field K'] [Algebra k' K'] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K')
    (hξ : (ω.aux_sym_125 f).auxDef_5983 o ξ) : (ω.aux_sym_125 f).auxDef_983 o ξ := by
  intro D hD b l
  by_cases h0 : ξ b = 0
  · simp [h0]
  have h_step_39170 : AuxNs70 fun i => map f (ρ i) := fun i => ⟨_, ((hρ i).choose_spec).map f⟩
  set x : Fin (r + 1) → K' := fun j => ξ j / ξ b
  have hx' : (ω.aux_sym_125 f).auxDef_5983 b x := aux_lem_1893 h_step_39170 _ hξ (hΛ b) h0
  obtain ⟨d, hd⟩ := h_step_10666 k r ι ρ hρ ω G aux_sym_2720 aux_sym_446 K o₁ ζ hgen b (hΛ b)
  letI : Algebra k k' := f.toAlgebra
  letI : Algebra k K' := ((algebraMap k' K').comp f).toAlgebra
  haveI : IsScalarTower k k' K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hf : ∀ a, algebraMap k' K' (f a) = algebraMap k K' a := fun _ => rfl
  have hx : ω.auxDef_5983 b x := (AuxNs3590.iff_of_ring_hom_alg_hom_lem f ω hf b x).1 hx'
  have h := hd K' x hx (D.restrictScalars k) l
  change D (ξ l / ξ b) = _ at h
  rw [h]
  refine Subalgebra.sum_mem _ fun a _ => Subalgebra.mul_mem _ ?_ ?_
  · have aux_sym_6589 : ω.aux_sym_42 a b x (D.restrictScalars k) = (ω.aux_sym_125 f).aux_sym_42 a o ξ D := by
      rw [← aux_eq_lem_15499 h_step_39170 _ hξ (hΛ b) h0 a D, AuxNs3590.eq_of_ring_hom_alg_hom_lem_37 f ω hf]
      rfl
    obtain ⟨c, hc⟩ := hD a
    rw [aux_sym_6589, ← hc]
    exact Subalgebra.algebraMap_mem _ c
  · rw [← aeval_eq_of_mvpoly_ring_hom_lem_3 f hf, ← MvPolynomial.aeval_range]
    exact ⟨_, rfl⟩

end AuxNs3019.AuxNs3294
