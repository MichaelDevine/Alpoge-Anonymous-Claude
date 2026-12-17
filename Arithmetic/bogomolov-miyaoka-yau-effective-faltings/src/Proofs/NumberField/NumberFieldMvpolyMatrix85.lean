import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace56
import Proofs.NumberField.NumberFieldPlaceDerivationEq3

noncomputable section

namespace aux_sym_5167.AuxNs436
namespace AuxNs509

open MvPolynomial Matrix aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs105.AuxNs2938.Field.AuxNs57

theorem aux_lem_30828 {ι F τ : Type} [Fintype ι] [Field F] [NumberField F] {Λ Λ' : ℝ} {x : ι → F} {u : τ → ι → F}
    (h : aux_sym_270 Λ x u) (hΛ : Λ ≤ Λ') : aux_sym_270 Λ' x u :=
  ⟨fun v a l => (h.1 v a l).trans (Real.exp_le_exp.2 hΛ), h.2⟩

theorem aux_lem_31700 {ι F : Type} [Fintype ι] [Field F] {g g' : ℕ} {x u : ι → F} (h : auxDef_10386 g' x u)
    (hg : g ≤ g') : auxDef_10386 g x u :=
  fun p hp hx => h p (AuxNs1934.aux_sym_340.AuxNs6852.aux_lem_6966 hg hp) hx

theorem sum_eq_of_mvpoly_lem_4 {ι τ F : Type} [Fintype ι] [Fintype τ] [Field F] (x : ι → F) (c : τ → F) (v : τ → ι → F)
    (p : MvPolynomial ι ℤ) : aux_decl_308 x (fun l => ∑ b, c b * v b l) p = ∑ b, c b * aux_decl_308 x (v b) p := by
  unfold aux_decl_308
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => by ring

theorem sum_lem_250 {ι τ F : Type} [Fintype ι] [Fintype τ] [Field F] {g : ℕ} {x : ι → F} (c : τ → F)
    {v : τ → ι → F} (h : ∀ b, auxDef_10386 g x (v b)) : auxDef_10386 g x fun l => ∑ b, c b * v b l :=
  fun p hp hx => by
    rw [sum_eq_of_mvpoly_lem_4]
    exact Finset.sum_eq_zero fun b _ => by rw [h b p hp hx, mul_zero]

theorem sum_of_ring_hom_lem_2 {ι τ σ F : Type} [Fintype ι] [Fintype σ] [Field F] {x : ι → F} {v : σ → ι → F}
    (M : τ → σ → ℚ) (aux_sym_6589 : ∀ (φ : F →+* F) l l', φ (x l) = x l' → ∀ b, φ (v b l) = v b l') :
    auxDef_983 x fun a l => ∑ b, (M a b : F) * v b l := by
  intro φ l l' h a
  simp only [map_sum, map_mul, map_ratCast, aux_sym_6589 φ l l' h]


end AuxNs509
end aux_sym_5167.AuxNs436
