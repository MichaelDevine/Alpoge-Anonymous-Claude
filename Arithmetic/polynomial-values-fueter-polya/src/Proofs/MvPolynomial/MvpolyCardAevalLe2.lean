module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation28

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs2938.Field.AuxNs57
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field

namespace MvpolyCardNs3

theorem aux_sym_5016 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b ≤ G b := by
  have h : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b
  omega

theorem aux_le_lem_5421 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (fun a => aux_sym_5016 hG a) k _

theorem aux_sym_6714 {a b : ℕ} (hab : a ≤ b) {ι : Type} {P : MvPolynomial ι ℤ} (h : aux_sym_388 a P) : aux_sym_388 b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩

theorem aux_lem_7501 {a b : ℕ} (hab : a ≤ b) {ι R : Type} [CommRing R] {t : ι → R} (h : aux_sym_6190 a t) :
    aux_sym_6190 b t := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, aux_sym_6714 hab hb, he⟩

end MvpolyCardNs3

open MvpolyCardNs3 in
theorem aux_sym_6244 : finsetDef_128 := by
  intro G hG aux_sym_8186 h_step_36777 g σ ν _ _ _ _ S X c' x' 𝒢 hS h_step_34634 F _ c x hspec
  let E : AuxNs1828 := { K := X.K, τ := S.U ⊕ S.T, y := S.aux_decl_202 c' (x' ∘ .inl), indep := hS.indep }
  have h_step_38790 : G g ≤ G^[30] g := aux_le_lem_5421 hG (i := 1) (by norm_num) g
  have hcard := hS.card_le
  have aux_sym_10797 : E.AuxStruct302 (G^[30] g) (Sum.elim c' x') := by
    refine ⟨?_, ?_, ?_⟩
    · change Fintype.card (S.U ⊕ S.T) ≤ _
      omega
    · rw [Fintype.card_sum]
      omega
    · rintro (j | l)
      · exact aux_lem_7501 h_step_38790 (hS.size.1 j)
      · exact aux_lem_7501 h_step_38790 (hS.size.2.1 l)
  obtain ⟨h, hb, aux_sym_8036, aux_sym_2202⟩ := h_step_36777 E (G^[30] g) _ (Sum.elim c' x') 𝒢 aux_sym_10797 hS.top h_step_34634
  by_cases hz : aeval (Sum.elim c x) h = 0
  · left
    let T : S.U ⊕ S.T → S.γ ⊕ (σ ⊕ ν) := Sum.elim (fun j => .inl j.1) fun i => .inr (.inl i.1)
    have hT : Sum.elim c' x' ∘ T = E.y := by
      funext k
      rcases k with j | i <;> rfl
    have halg : ∀ l, aux_sym_9536 (G (G^[30] g)) E.y (Sum.elim c' x' l) := fun l =>
      aux_lem_7501 (aux_sym_5016 hG _) (aux_sym_10797.2.2 l)
    obtain ⟨H, h_step_8519, h_step_53716, h_step_12112⟩ :=
      aux_sym_8186.2.2.2.2.2.2.2.2.1 E (G (G^[30] g)) _ (Sum.elim c' x') T h hT halg hb aux_sym_8036
    have h32 : G (G (G^[30] g)) ≤ G^[60] g := by
      have e : G (G (G^[30] g)) = G^[2 + 30] g := by rw [Function.iterate_add_apply]; rfl
      rw [e]
      exact aux_le_lem_5421 hG (by norm_num) g
    refine ⟨H, h_step_8519, aux_sym_6714 h32 h_step_53716, ?_⟩
    have aux_sym_6589 := h_step_12112 F (Sum.elim c x) hspec hz
    convert aux_sym_6589 using 3
    funext k
    rcases k with j | i <;> rfl
  · right
    obtain ⟨z, h_step_50332, hzw⟩ := aux_sym_2202 F (Sum.elim c x) hspec hz
    exact ⟨z, h_step_50332, fun j => hzw (.inl j), fun l => hzw (.inr l)⟩

end aux_sym_5167.AuxNs105.AuxNs2938.Field.AuxNs57
