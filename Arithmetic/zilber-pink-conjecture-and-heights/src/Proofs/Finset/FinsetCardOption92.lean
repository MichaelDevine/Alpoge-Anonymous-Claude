module

public import Proofs.Finset.FinsetCardOptionEq7
public import Proofs.ZMod.ZmodSqrtFinset

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs429
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {l T T' z D₀ aux_sym_1403 km σ₁ h_step_47375 : ℕ} [hz : Fact (2 ≤ z)] {𝓜 : aux_sym_10920 l} {aux_sym_5750 : Val}
  {Pl U C : Type} [Fintype Pl]
  [Fintype U] [Fintype C]

abbrev aux_decl_516 (h : AuxNs2525 𝓜 aux_sym_5750) (D₀ aux_sym_1403 z : ℕ) [Fact (2 ≤ z)] (P : AuxStruct66) (p : AuxNs841) (km σ₁ h_step_47375 : ℕ)
    {aux_sym_5128 : Type} [Fintype aux_sym_5128] (f : (aux_sym_5128 → aux_sym_7815 l) → aux_sym_7418) : AuxNs6218 :=
  ⟨aux_sym_2050 h D₀ aux_sym_1403, aux_sym_5128, z, ⟨1, 0, z, .refl _, le_rfl⟩, P, p, 0, km, σ₁, h_step_47375, f⟩

def aux_sym_10849.aux_decl_385 {A : Type} (ε : zmodDef T' × zmodDef l ≃+ zmodDef T) (arg : C → A → zmodDef T × (Pl ⊕ U))
    (φ : C → (A → F) → aux_sym_7418) (t₀ : A) : aux_sym_10849 C A Pl U → Bool → (Option A → aux_sym_7815 l) → aux_sym_7418
  | .inl c, false => fun a => aux_sym_294 (a (some c.2) = a none)
  | .inl c, true => if c.2 = t₀ then
      fun a => ∏ q, φ c.1 fun r => a (some r) (q + (ε.symm (arg c.1 r).1).2) else 1
  | .inr _, _ => 1

lemma aux_sym_10849.prod_eq_of_option_lem_3 {A : Type} [Fintype A] (ε : zmodDef T' × zmodDef l ≃+ zmodDef T)
    (arg : C → A → zmodDef T × (Pl ⊕ U)) (φ : C → (A → F) → aux_sym_7418) (t₀ : A)
    (a : aux_sym_10849 C A Pl U × zmodDef T' → Option A → aux_sym_7815 l) :
    ∏ v, ∏ b, aux_sym_10849.aux_decl_385 ε arg φ t₀ v.1 b (a v) =
      aux_sym_294 (∀ c t g, a (.inl (c, t), g) (some t) = a (.inl (c, t), g) none) *
      ∏ g, ∏ c, ∏ q, φ c fun r => a (.inl (c, t₀), g) (some r) (q + (ε.symm (arg c r).1).2) := by
  rw [Fintype.prod_prod_type_right]
  simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_bool, aux_sym_10849.aux_decl_385, prod_ite_eq',
    mem_univ, if_true, ite_apply, Pi.one_apply, prod_const_one, mul_one, prod_mul_distrib, prod_eq_lem_128]
  rw [mul_comm]
  exact congrArg₂ _ (aux_eq_lem_4920 ⟨fun h c t g => h g (c, t), fun h g aux_sym_1771 => h aux_sym_1771.1 aux_sym_1771.2 g⟩) rfl

lemma card_eq_lem_191 : card (@aux_sym_6599 aux_sym_5750) = aux_sym_5750.a + 3 := by
  simp [aux_sym_6599, add_comm]

lemma card_option_eq_of_sum_lem (h : AuxNs2525 𝓜 aux_sym_5750) (hm : 2 * 2 ^ l ≤ aux_sym_1403) (ha : aux_sym_5750.a + 3 ≤ z) {P : AuxStruct66} {p : AuxNs841}
    (hV : aux_sym_5750.AuxNs149 D₀ 0 P.i₀) (ε : zmodDef T' × zmodDef l ≃+ zmodDef T) (arg : C → @aux_sym_6599 aux_sym_5750 → zmodDef T × (Pl ⊕ U))
    (rel : C → @aux_sym_1505 aux_sym_5750) {f : (zmodDef T → Pl → F) → aux_sym_7418}
    (hf : ∀ x, f x = ∑ u : zmodDef T → U → F, ∏ g, ∏ c, @aux_sym_1505.ev aux_sym_5750 (rel c) fun t =>
      Sum.elim (x (g + (arg c t).1)) (u (g + (arg c t).1)) (arg c t).2)
    {σ : Equiv.Perm (aux_sym_10849 C (@aux_sym_6599 aux_sym_5750) Pl U)} {ρ : Equiv.Perm (@aux_sym_6599 aux_sym_5750)}
    (s1 : ∀ p, aux_sym_10849.aux_sym_379 arg (σ p) = aux_sym_10849.aux_sym_379 arg p)
    (s2 : ∀ (β : Type) (w : _ → β), (∀ p, w p = w (σ p)) →
      ∀ p q, aux_sym_10849.aux_sym_379 arg q = aux_sym_10849.aux_sym_379 arg p → w p = w q)
    (r2 : ∀ (β : Type) (w : _ → β), (∀ t, w t = w (ρ t)) → ∀ t t', w t = w t')
    (AuxStruct77 : (Empty → F) → Prop)
    {f' : (Pl × zmodDef T' → aux_sym_7815 l) → aux_sym_7418}
    (hf' : ∀ x, f' x = f fun g q => x (q, (ε.symm g).1) (ε.symm g).2) :
    AuxStruct23 (aux_decl_516 h D₀ aux_sym_1403 z P p km σ₁ h_step_47375 f') 0 (card (aux_sym_10849 C (@aux_sym_6599 aux_sym_5750) Pl U × zmodDef T') * (aux_sym_5750.a + 6))
      AuxStruct77 (fun _ => f')
      fun _ (a : aux_sym_10849 C (@aux_sym_6599 aux_sym_5750) Pl U × zmodDef T' → Option (@aux_sym_6599 aux_sym_5750) → aux_sym_7815 l) =>
        aux_sym_294 ((∀ p g, a (p, g) none = a (σ p, g + (aux_sym_10849.aux_sym_90 ε arg p - aux_sym_10849.aux_sym_90 ε arg (σ p))) none) ∧
          ∀ p g r, a (p, g) (some r) = a (aux_sym_10849.aux_sym_7321 ρ p, g) (some r)) := by
  have hz' := hz.out
  refine ⟨Bool, inferInstance, fun v i _ => aux_sym_10849.aux_sym_212 v i,
    fun v b _ => aux_sym_10849.aux_decl_385 ε arg (fun c => (rel c).ev) (.inl 0) v.1 b,
    by simp [aux_sym_190.aux_decl_53, card_eq_lem_191]; omega, by simp [aux_sym_190.aux_decl_53]; omega,
    fun _ _ => (AuxStruct4.const _).mono (by simp [aux_sym_190.aux_decl_53]) zero_le',
    fun _ _ => (AuxStruct4.const _).mono (by simp [aux_sym_190.aux_decl_53]) zero_le',
    ?_, ?_, fun _ o => aux_sym_10849.option_eq_lem_7 o, ?_⟩
  · rintro ⟨c | p, g⟩ (_ | _) κ
    · exact AuxNs5922.eq h _ _
    · dsimp only [aux_sym_10849.aux_decl_385]
      split_ifs
      · exact AuxNs5922.aux_sym_111 h hV hm (rel c.1) some _
      · exact AuxNs5922.aux_sym_62
    all_goals exact AuxNs5922.aux_sym_62
  · intro κ _
    refine (sum_le_card_nsmul _ _ (aux_sym_5750.a + 6) fun v _ => ?_).trans (by rw [card_univ, smul_eq_mul])
    unfold aux_sym_5
    refine (Nat.add_le_add (card_le_univ _) (card_le_univ _)).trans ?_
    simp only [Fintype.card_option, Fintype.card_bool, card_eq_lem_191]
    omega
  · intro κ x
    simp only [hf', hf]
    rw [Fintype.sum_congr _ _ fun u => (aux_sym_10849.prod_lem_14 ε arg x (fun c => (rel c).ev) (.inl 0) u).symm,
      aux_sym_10849.sum_eq_lem_9 ε arg x s1 s2 r2 fun a => ∏ g, ∏ c, ∏ q, (rel c).ev fun r =>
        a (.inl (c, .inl 0), g) (some r) (q + (ε.symm (arg c r).1).2)]
    refine Fintype.sum_congr _ _ fun a => ?_
    rw [prod_mul_distrib, prod_eq_lem_128, aux_sym_10849.prod_eq_of_option_lem_3, ← mul_assoc, aux_eq_lem_2442, mul_right_comm, aux_eq_lem_2442]
    exact congrArg (· * _) (aux_eq_lem_4920 ⟨fun h => ⟨⟨h.sat, h.own⟩, h.var, h.fac⟩,
      fun h => ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩⟩)

lemma card_le_lem_212 {A : Type} [Fintype A] {y : ℕ} (hA : 3 ≤ card A) (hy : 1 ≤ y) (hP : card Pl ≤ y)
    (hU : card U ≤ y) (hC : card C ≤ y) : card (aux_sym_10849 C A Pl U) ≤ 2 * card A * y := by
  simp only [aux_sym_10849, Fintype.card_sum, Fintype.card_prod, Fintype.card_option]
  nlinarith [mul_le_mul_of_nonneg_right hC (Nat.zero_le (card A)),
    mul_le_mul_of_nonneg_right hA (Nat.zero_le y)]

theorem aux_sym_697 (h : AuxNs2525 𝓜 aux_sym_5750) (hm : 2 * 2 ^ l ≤ aux_sym_1403) (ha : aux_sym_5750.a + 3 ≤ z) {P : AuxStruct66} {p : AuxNs841}
    (hV : aux_sym_5750.AuxNs149 D₀ 0 P.i₀) {D : Type} [Fintype D] (hD : 4 ≤ card D)
    (ε : zmodDef T' × zmodDef l ≃+ zmodDef T) {y : ℕ}
    (hy : 1 ≤ y) (hP : card Pl ≤ y) {f : (zmodDef T → Pl → F) → aux_sym_7418} (hf : @AuxNs5964 aux_sym_5750 _ _ y f) {B : ℕ}
    (hB : B = card D * (2 * ((aux_sym_5750.a + 3) ^ 2 * y * 2 ^ T'))) :
    aux_sym_4958 (aux_decl_516 h D₀ aux_sym_1403 z P p km σ₁ h_step_47375 fun x : Pl × zmodDef T' → aux_sym_7815 l =>
             f fun g q => x (q, (ε.symm g).1) (ε.symm g).2)
      0 D 0 B (aux_sym_5750.a + 3) (2 * (aux_sym_5750.a + 3) * y) T' B (B ^ 2) := by
  subst hB
  obtain ⟨U, C, _, _, arg, rel, hU, hC, hf⟩ := hf
  obtain ⟨σ, s1, s2⟩ := aux_eq_lem_3468 (aux_sym_10849.aux_sym_379 (Pl := Pl) arg)
  obtain ⟨ρ, r2⟩ := aux_decl_229 (@aux_sym_6599 aux_sym_5750)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Bool) (β := D) (by simp; omega)
  obtain ⟨β, hβ⟩ : ∃ β : D → Bool, β.Surjective := ⟨_, Function.invFun_surjective e.injective⟩
  let en : Fin (aux_sym_5750.a + 3) ≃ @aux_sym_6599 aux_sym_5750 := (Fintype.equivFinOfCardEq card_eq_lem_191).symm
  have hX : card (aux_sym_10849 C (@aux_sym_6599 aux_sym_5750) Pl U) ≤ 2 * (aux_sym_5750.a + 3) * y := by
    have := card_le_lem_212 (A := @aux_sym_6599 aux_sym_5750) (by rw [card_eq_lem_191]; omega) hy hP hU hC
    rwa [card_eq_lem_191] at this
  let π' := fun b : Bool => Equiv.prodShear (cond b (aux_sym_10849.aux_sym_7321 ρ) σ)
    fun p => Equiv.addRight (cond b 0 (aux_sym_10849.aux_sym_90 ε arg p - aux_sym_10849.aux_sym_90 ε arg (σ p)))
  let cell : Bool → Fin z → Option (@aux_sym_6599 aux_sym_5750) := fun b j =>
    cond b (if hj : j.1 < aux_sym_5750.a + 3 then some (en ⟨j, hj⟩) else none) none
  have hXB : card (aux_sym_10849 C (@aux_sym_6599 aux_sym_5750) Pl U × zmodDef T') * (aux_sym_5750.a + 3) ≤
      2 * ((aux_sym_5750.a + 3) ^ 2 * y * 2 ^ T') := by
    rw [Fintype.card_prod, show card (zmodDef T') = 2 ^ T' by simp]
    nlinarith [Nat.mul_le_mul_right (2 ^ T') hX]
  refine ⟨_, inferInstance, ⟨(.inr none, 0)⟩, fun k => π' (β k),
    card D * card (aux_sym_10849 C (@aux_sym_6599 aux_sym_5750) Pl U × zmodDef T') * ((aux_sym_5750.a + 3 : ℕ) : ℝ) ^ 2, ?_,
    ⟨_, inferInstance, Equiv.refl _, hX, fun k => aux_iff_lem_1564.2 ⟨_,
      fun p => cond (β k) 0 (aux_sym_10849.aux_sym_90 ε arg p - aux_sym_10849.aux_sym_90 ε arg (σ p)),
      fun _ _ => rfl⟩⟩,
    ⟨Empty, Option (@aux_sym_6599 aux_sym_5750), inferInstance, inferInstance, fun k _ => cell (β k),
      fun k _ _ => cond (β k) (aux_sym_5750.a + 3) 1, nofun, _, by simp, AuxNs62.aux_sym_169 _, ?_,
      fun _ _ => aux_sym_3631.const _,
      fun k _ _ => by show cond _ _ _ ≤ _; cases β k <;> simp, fun ω _ => ?_⟩, ?_⟩
  · exact_mod_cast (Nat.le_mul_of_pos_right _ (by omega)).trans
      ((Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.mul_le_mul_left _ hXB))
  · refine ((card_option_eq_of_sum_lem h hm ha hV ε arg rel hf s1 s2 r2 _ fun _ => rfl).mono le_rfl ?_).congr
      fun ω a => aux_eq_lem_4920 ?_
    · refine le_trans ?_ (Nat.mul_le_mul_right _ (show 2 ≤ card D by omega))
      nlinarith
    refine ⟨fun H => ⟨fun p g => ?_, fun p g r => ?_⟩, fun ⟨H1, H2⟩ k ⟨p, g⟩ j hj => ?_⟩
    · obtain ⟨k, hk⟩ := hβ false
      simpa [aux_sym_9551, hk, cell, π'] using H k (p, g) ⟨0, by show 0 < z; omega⟩ (by simp [hk])
    · obtain ⟨k, hk⟩ := hβ true
      simpa [aux_sym_9551, hk, cell, π', en] using
        H k (p, g) ⟨(en.symm r).1, by show _ < z; have := (en.symm r).2; omega⟩ (by simp [hk])
    · cases hk : β k
      · simpa [aux_sym_9551, hk, cell, π'] using H1 p g
      · simp only [hk, cond_true] at hj
        simpa [aux_sym_9551, hk, cell, π', hj] using H2 p g _
  · have : ∀ k, cond (β k) (aux_sym_5750.a + 3) 1 ≤ aux_sym_5750.a + 3 := fun k => by
      cases β k <;> simp
    exact (sum_le_sum fun k _ => sum_le_sum fun o _ =>
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 (this k)) 2).trans (by simp [mul_assoc])
  · have := Nat.cast_le (α := ℝ).2
      (pow_le_pow_left₀ zero_le' (Nat.mul_le_mul_left (card D) hXB) 2)
    push_cast at this ⊢
    nlinarith [this]
end
end aux_sym_4249.AuxNs385.AuxNs429
