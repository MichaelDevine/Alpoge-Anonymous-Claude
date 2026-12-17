import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe5
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly33
import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq3
import Proofs.MvPolynomial.MvpolyFinsetCard3
set_option autoImplicit false

namespace AuxNs6005.P
end AuxNs6005.P
namespace AuxNs3345.P
open AuxNs6005 AuxNs6005.P
variable [AuxNs51]
open MvPolynomial aux_sym_10583 AuxNs AuxNs5267 AuxNs3482 aux_sym_5167.V.aux_sym_7037 Sum
open Fintype (card)

theorem AuxNs1258.aux_lem_306 {σ τ K : Type} [CommRing K] {e e' : ℕ} {t : σ → K} {t' : τ → K} (g : τ → σ) (s : g.Surjective) (l : e ≤ e')
    (h : ∀ a, t' a = t (g a)) : aux_sym_6190 e t → aux_sym_6190 e' t' := fun ⟨H, a, b, c⟩ =>
  ⟨rename (Function.surjInv s) H, (map_ne_zero_iff _ (rename_injective _ (Function.injective_surjInv s))).2 a,
    (aux_sym_3452 τ τ e e' _ 0).1 l ((aux_sym_3452 σ τ e 0 H 0).2.2.2.2.2.2.2.2.2.1 b _), by
      rw [aeval_rename, ← c]
      exact congrArg (aeval · H) (_root_.funext fun i => (h _).trans (congrArg t (Function.surjInv_eq s i)))⟩
theorem AuxNs1258.aux_sym_10448 {M κ δ l : ℕ} {D : aux_sym_9860 M κ δ} {z : auxDef_7064 M} (h : z ∈ D.P l) {c : auxDef_177} (n : (c : aux_sym_7787) ≠ 0) : (c : aux_sym_7787) • z ∈ D.P l :=
  ⟨smul_ne_zero n h.1, AuxNs5267.aux_sym_9861.aux_le_lem_1979 D.hom h.2.1 _, fun j => (h.2.2.1 j).elim fun q e => ⟨c * q, by rw [Pi.smul_apply, e]; rfl⟩, D.aux_lem_5355 n h.2.2.2⟩
attribute [local irreducible] T in
theorem aux_lem_32239 : AuxNs4987 := fun M κ δ k j G U D R _ _ e le => by
  refine ⟨⟨Fin.elim0, Fin.elim0, (·.elim0), mt (AuxNs1258.aux_lem_306 inl (by rintro (a | p); exacts [⟨a, rfl⟩, p.1.elim0]) le fun _ => rfl) R.gen⟩,
    fun l x ⟨c, y, hy, ne⟩ => ?_⟩
  have aux_sym_1323 := Fintype.card_le_of_embedding R.S
  have aux_sym_1492 := Fintype.card_le_of_embedding R.e
  have aux_sym_4257 := R.le
  simp only [Fintype.card_fin, add_le_add_iff_right] at aux_sym_1323 aux_sym_1492
  have aux_sym_9620 := Nat.mul_le_mul_left l aux_sym_1492
  obtain ⟨Γ, d, aux_sym_6713, g1, g2, aux_sym_8244⟩ := not_not.1 (mt (B.AuxNs3579.aux_sym_62 (ν := κ) (Y := {x | ¬ _}) B.AuxNs3579.aux_sym_1184 ne (k := e + k + (l + 1) * M) (by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, add_mul]; omega)) fun ⟨x, m, h⟩ => m h)
  obtain ⟨aux_sym_9003, d', aux_sym_6212, aux_sym_2337⟩ := R.off
  refine ⟨R.Δ * rename R.e (map (algebraMap auxDef_177 aux_sym_7787) Γ), ⟨fun m => (D.prime.mem_or_mem m).elim aux_sym_9003 fun m =>
    aux_sym_6713 ((map_eq_zero_iff _ (map_injective _ (RingHom.injective _))).1 (R.ind _ m)), d' + d,
      aux_decl_769 1 12 ((Le.aux_decl_256 (aux_sym_8093 12)).add (.aux_decl_256 g2)), aux_sym_2337.mul (g1.map _).rename_isHomogeneous⟩, fun z m n => ?_⟩
  choose r hr using m.2.2.1
  obtain rfl : z = algebraMap auxDef_177 aux_sym_7787 ∘ r := _root_.funext hr
  rw [map_mul, mul_ne_zero_iff, eval_rename, Function.comp_assoc, ← map_eval, map_ne_zero (algebraMap auxDef_177 aux_sym_7787)] at n
  obtain ⟨aux_sym_6612, ex⟩ := not_not.1 fun m => aux_sym_8244 (r ∘ R.e) m n.2
  replace aux_sym_6612 : r (R.e 0) ≠ 0 := aux_sym_6612
  have i0 : (((r (R.e 0))⁻¹ : auxDef_177) : aux_sym_7787) ≠ 0 := (map_ne_zero (algebraMap auxDef_177 aux_sym_7787)).2 (inv_ne_zero aux_sym_6612)
  have e1 : (fun l => ((r l / r (R.e 0) : auxDef_177) : aux_sym_7787)) = (((r (R.e 0))⁻¹ : auxDef_177) : aux_sym_7787) • (algebraMap auxDef_177 aux_sym_7787 ∘ r) :=
    _root_.funext fun l => congrArg Subtype.val (div_eq_inv_mul _ _)
  refine ⟨Fin.snoc c (r (R.e 0)), Fin.snoc y fun l => r l / r (R.e 0), fun i => ?_, mt (AuxNs1258.aux_lem_306
    (Sum.elim (fun a => inr (.last l, a)) (Sum.map id fun p => (p.1.castSucc, p.2))) ?_ le_rfl ?_) ex⟩
  · induction i using Fin.lastCases with
    | cast i => simpa only [Fin.snoc_castSucc] using hy i
    | last =>
      simp only [Fin.snoc_last, e1]
      exact ⟨(map_ne_zero (algebraMap auxDef_177 aux_sym_7787)).2 aux_sym_6612, (smul_inv_smul₀ ((map_ne_zero (algebraMap auxDef_177 aux_sym_7787)).2 aux_sym_6612) _).symm, AuxNs1258.aux_sym_10448 m i0,
        div_self aux_sym_6612, (B.AuxNs3579.aux_eq_lem_10476 aux_sym_2337 _ _).trans_ne (mul_ne_zero (pow_ne_zero _ i0) n.1)⟩
  · rintro (a | ⟨i, a⟩)
    · exact ⟨inr (inl a), rfl⟩
    exact i.lastCases ⟨inl a, rfl⟩ fun i => ⟨inr (inr (i, a)), rfl⟩
  rintro (a | a | ⟨i, a⟩) <;> simp [aux_sym_9982]

end AuxNs3345.P
