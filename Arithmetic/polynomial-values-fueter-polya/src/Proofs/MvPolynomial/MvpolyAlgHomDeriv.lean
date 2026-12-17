module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation42

@[expose] public section

namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs5880
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.AuxNs1934.AuxNs47

private theorem aux_sym_10705 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  unfold aux_sym_9536 aux_sym_6190 at hx ⊢
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, he⟩

theorem of_deriv_lem_3 (above : AuxNs2636) (closure : subfieldDef_12) (sizes : algHomCardAevalDef)
    (indep : algHomAevalDef_2) (aux_sym_3465 : auxDef_10891) (deriv : AuxNs4624) (h_step_53342 : AuxNs3723)
    (basis : AuxNs4703) (aux_sym_7565 : AuxNs593) (h_step_49198 : Field.AuxStruct16.auxDef_5651) :
    auxDef_3680 := by
  intro dual lift etale G G' hL aux_sym_8186 X g τ _ ω S c hX hτ hS h_step_33213
  obtain ⟨h_step_31185, hT, a, ha⟩ := h_step_33213
  have hp : ∀ k, X.y k ∈ X.z.A := by
    rintro (k | i)
    · exact X.mem.1 _
    · exact X.mem.2.2 _
  obtain ⟨K', _, _, x', z', hloc, aux_sym_1515, hx', heq, hind, htop⟩ :=
    lift X.K ℚ (Fin X.m ⊕ Fin X.s) (S.γ ⊕ τ) X.z X.y (aux_sym_8958 X S a) (mvpolyDef_71 X S a) (Sum.elim c ω) hp
      (closure X g hX) (above X τ ω S c a h_step_31185 hT ha)
  have : CharZero K' := charZero_of_injective_algebraMap (algebraMap X.K K').injective
  have hs : X.s ≤ g := by
    have := hX.card_le
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    omega
  obtain ⟨hU, aux_sym_3246⟩ := sizes etale G aux_sym_8186.2.2.2.2.2.2.2.2.2.1 X g τ ω S c a K' x' z' (by omega) hS h_step_31185 hT ha
    aux_sym_1515 hx' heq
  have aux_sym_8526 : ∀ b, 3 * b ≤ G b := fun b => by
    have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := hL.1.2 b
    nlinarith
  have aux_sym_10764 : ∀ m b, b ≤ G^[m] b := by
    intro m
    induction m with
    | zero => intro b; rfl
    | succ m ih =>
      intro b
      rw [Function.iterate_succ_apply']
      exact (ih b).trans (by have := aux_sym_8526 (G^[m] b); omega)
  have hle : G (3 * g) ≤ G' g :=
    calc G (3 * g) ≤ G^[2] g := hL.1.1 (by have := aux_sym_8526 g; simpa using this)
      _ ≤ G^[97] (G^[2] g) := aux_sym_10764 97 _
      _ = G^[99] g := (Function.iterate_add_apply G 97 2 g).symm
      _ ≤ G' g := hL.2 g
  have h_step_21241 : 8 * g ≤ G' g := by have := aux_sym_8526 (3 * g); omega
  have hb := basis h_step_49198 indep aux_sym_3465 h_step_53342 X g (G' g) τ S a K' x' hX hT (fun k => (ha k).1) heq hind htop
    (fun j => aux_sym_10705 hle (hU j)) (fun l => aux_sym_10705 hle (aux_sym_3246 l))
  exact aux_sym_7565 dual indep deriv h_step_53342 X g (G' g) τ ω S c a K' x' z' hX hτ hS h_step_21241 hT ha hloc aux_sym_1515 hx' heq hind htop
    (fun l => aux_sym_10705 hle (aux_sym_3246 l)) hb

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs5880
