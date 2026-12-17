module
public import Proofs.MvPolynomial.MvpolyAlgHomFinsetLe6
public import Proofs.MvPolynomial.MvpolyAlgHomFinsetNeZero
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq33
public import Proofs.Derivation.DerivationKaehlerMvpoly14
public import Proofs.Norm.NormMod3

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial aux_sym_5167.V.aux_sym_7037

namespace AuxNs3186

theorem aux_lem_27106 {C Ω α β : Type} [Field C] [Field Ω] [Algebra C Ω] {u : α → C} (w : β → Ω) {m : ℕ} {x : C}
    (h : aux_sym_9536 m u x) : aux_sym_9536 m (Sum.elim (fun i => algebraMap C Ω (u i)) w) (algebraMap C Ω x) := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨rename (Option.map Sum.inl) H, fun h0 => hH (rename_injective _ (Option.map_injective Sum.inl_injective)
    (by rw [h0, map_zero])), hb.rename _, ?_⟩
  rw [aeval_rename]
  have e : ((fun o : Option (α ⊕ β) => o.elim (algebraMap C Ω x) (Sum.elim (fun i => algebraMap C Ω (u i)) w)) ∘
      Option.map Sum.inl) = algebraMap C Ω ∘ fun o : Option α => o.elim x u := by
    funext o
    cases o <;> rfl
  rw [e, aeval_algebraMap_apply, hz, map_zero]

theorem aux_le_lem_8300 {G G' : ℕ → ℕ} (h : AuxNs156 1 G G') (g : ℕ) : G^[4] (2 * g) ≤ G' g := by
  have hG := h.1
  have h2 : 2 * g ≤ G g := by
    have h1 := hG.2 g
    have h3 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  calc G^[4] (2 * g) ≤ G^[4] (G g) := hG.aux_sym_3857 le_rfl h2
    _ = G^[5] g := (Function.iterate_succ_apply G 4 g).symm
    _ ≤ G^[G^[99] g] g := hG.aux_sym_3857 (by have := hG.aux_le_lem_9459 99 g; omega) le_rfl
    _ ≤ G' g := by simpa only [Function.iterate_one, aux_sym_1727] using h.2 g

end AuxNs3186

open AuxNs3186 in
theorem aux_lem_21578 : AuxNs3186 := by
  intro hsub aux_sym_8854 G G' aux_sym_5952 hT h_step_27836 S g θ hS Ω C _ _ _ _ _ _ _ _ _ _ _ _ _ P o ξ Γ
  have hG : aux_sym_8606 G := aux_sym_5952.1
  have hL : AuxNs32.AuxNs263 G := hT.1
  have hle : G^[4] (2 * g) ≤ G' g := aux_le_lem_8300 aux_sym_5952 g
  have hmono : ∀ i j, i ≤ j → G^[i] (2 * g) ≤ G^[j] (2 * g) := fun i j hij => hG.aux_sym_3857 hij le_rfl
  obtain ⟨Q, η, hη, hQ, h_step_50033, hspec⟩ := AuxNs1802.AuxNs5504.aux_exists_lem_51 S hG h_step_27836 Γ
  obtain ⟨t, ht⟩ := AuxNs1802.AuxNs5504.aux_lem_25460 S Γ
  obtain ⟨H, hH, h_step_8873⟩ := AuxNs1802.AuxNs5504.le_of_derivation_alg_hom_lem_22 S hsub aux_sym_8854 Γ t ht hη hQ hspec
  have aux_sym_6589 : AlgebraicIndependent ℚ (Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => ξ t) :=
    Γ.basis.1
  have hgm : g ≤ G^[2] (2 * g) := (by omega : g ≤ 2 * g).trans (hG.aux_sym_582 2 _)
  have h_step_55180 : ∀ l, aux_sym_9536 (G^[2] (2 * g)) (Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => ξ t)
      (ξ l) := fun l => (Γ.size l).mono hgm
  have hQs := S.G.aux_lem_17408 S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) hQ
  have h_step_48089 : ∀ l, aux_sym_9536 (G^[2] (2 * g)) (Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => ξ t)
      (IsScalarTower.toAlgHom S.k C Ω (η l)) := fun l => aux_lem_27106 _ (h_step_50033 l)
  obtain ⟨o', z, hz, h_step_1962, hzs⟩ :=
    S.aux_exists_lem_488 hL.aux_sym_1762 hgm hS aux_sym_6589 Γ.aux_sym_10975 hQs h_step_55180 h_step_48089
  have hcard : Fintype.card (Fin Γ.a ⊕ Γ.T) ≤ G (G^[2] (2 * g)) ∧ S.r + 1 ≤ G (G^[2] (2 * g)) := by
    have h0 := Γ.card
    have h1 : Γ.T.card ≤ S.r + 1 := by simpa using Finset.card_le_univ Γ.T
    have h3 : 2 * g ≤ G (G^[2] (2 * g)) := hG.aux_sym_582 3 (2 * g)
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    omega
  obtain ⟨T', h_step_24740, h_step_27515⟩ := S.finset_exists_of_card_lem_2 hL.dependent hG aux_sym_6589 hcard.1 z hcard.2 hzs
  refine ⟨Q, η, H, _, o', z, T', hη, hQ, fun l => (h_step_50033 l).mono ((hmono 2 4 (by norm_num)).trans hle), hspec, rfl,
    hH, h_step_8873, hz, h_step_1962, (S.aux_iff_lem_1309 _).2 h_step_24740, fun l => (h_step_27515 l).mono (le_of_eq_of_le ?_ hle)⟩
  rfl

end AuxNs3019.AuxNs3294
