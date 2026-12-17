module

public import Proofs.Finset.FinsetCardOptionEq
public import Proofs.Finset.SqrtFinsetCard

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

variable {l T T' z D₀ aux_sym_1403 km σ₁ h_step_47375 : ℕ} [hz : Fact (2 ≤ z)] {𝓜 : aux_sym_10920 l} {aux_sym_5750 : Val} {Pl U C : Type} [Fintype Pl]
  [Fintype U] [Fintype C]

abbrev aux_decl_516 (h : AuxNs2525 𝓜 aux_sym_5750) (D₀ aux_sym_1403 z : ℕ) [Fact (2 ≤ z)] (P : AuxStruct66) (p : AuxNs841) (km σ₁ h_step_47375 : ℕ) {aux_sym_5128 : Type}
    [Fintype aux_sym_5128] (f : (aux_sym_5128 → aux_sym_7815 l) → aux_sym_7418) : AuxNs6218 :=
  ⟨aux_sym_2050 h D₀ aux_sym_1403, aux_sym_5128, z, ⟨1, 0, z, .refl _, le_rfl⟩, P, p, 0, km, σ₁, h_step_47375, f⟩

def aux_sym_10849.aux_decl_385 {A : Type} (ε : zmodDef T' × zmodDef l ≃+ zmodDef T) (arg : C → A → zmodDef T × (Pl ⊕ U)) (φ : C → (A → F) → aux_sym_7418)
    (t₀ : A) : aux_sym_10849 C A Pl U → Bool → (Option A → aux_sym_7815 l) → aux_sym_7418
  | .inl c, false => fun a => aux_sym_294 (a (some c.2) = a none)
  | .inl c, true => if c.2 = t₀ then fun a => ∏ q, φ c.1 fun r => a (some r) (q + (ε.symm (arg c.1 r).1).2) else 1
  | .inr _, _ => 1

lemma aux_sym_10849.prod_eq_of_option_lem_3 {A : Type} [Fintype A] (ε : zmodDef T' × zmodDef l ≃+ zmodDef T) (arg : C → A → zmodDef T × (Pl ⊕ U))
    (φ : C → (A → F) → aux_sym_7418) (t₀ : A) (a : aux_sym_10849 C A Pl U × zmodDef T' → Option A → aux_sym_7815 l) :
    ∏ v, ∏ b, aux_sym_10849.aux_decl_385 ε arg φ t₀ v.1 b (a v) = aux_sym_294 (∀ c t g, a (.inl (c, t), g) (some t) = a (.inl (c, t), g) none) *
      ∏ g, ∏ c, ∏ q, φ c fun r => a (.inl (c, t₀), g) (some r) (q + (ε.symm (arg c r).1).2) := by
  rw [Fintype.prod_prod_type_right]
  simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_bool, aux_sym_10849.aux_decl_385, ite_apply, Pi.one_apply,
    prod_const_one, mul_one, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true, prod_eq_lem_128]
  rw [mul_comm]
  exact congrArg (· * _) (aux_eq_lem_4920 ⟨fun h c t g => h g (c, t), fun h g c => h c.1 c.2 g⟩)

lemma card_eq_lem_191 : card (@aux_sym_6599 aux_sym_5750) = aux_sym_5750.a + 3 := by simp [add_comm]

lemma card_option_eq_of_sum_lem (h : AuxNs2525 𝓜 aux_sym_5750) (hm : 2 * 2 ^ l ≤ aux_sym_1403) (ha : aux_sym_5750.a + 3 ≤ z) {P : AuxStruct66} {p : AuxNs841}
    (hV : aux_sym_5750.AuxNs149 D₀ 0 P.i₀) (ε : zmodDef T' × zmodDef l ≃+ zmodDef T) (arg : C → @aux_sym_6599 aux_sym_5750 → zmodDef T × (Pl ⊕ U))
    (rel : C → @aux_sym_1505 aux_sym_5750) {f : (zmodDef T → Pl → F) → aux_sym_7418}
    (hf : ∀ x, f x = ∑ u : zmodDef T → U → F, ∏ g, ∏ c, @aux_sym_1505.ev aux_sym_5750 (rel c) fun t =>
      Sum.elim (x (g + (arg c t).1)) (u (g + (arg c t).1)) (arg c t).2)
    {σ : Equiv.Perm (aux_sym_10849 C (@aux_sym_6599 aux_sym_5750) Pl U)} {ρ : Equiv.Perm (@aux_sym_6599 aux_sym_5750)} (s1 : ∀ p, aux_sym_10849.aux_sym_379 arg (σ p) = aux_sym_10849.aux_sym_379 arg p)
    (s2 : ∀ (β : Type) (w : _ → β), (∀ p, w p = w (σ p)) → ∀ p q, aux_sym_10849.aux_sym_379 arg q = aux_sym_10849.aux_sym_379 arg p → w p = w q)
    (r2 : ∀ (β : Type) (w : _ → β), (∀ t, w t = w (ρ t)) → ∀ t t', w t = w t') (AuxStruct77 : (Empty → F) → Prop)
    {f' : (Pl × zmodDef T' → aux_sym_7815 l) → aux_sym_7418} (hf' : ∀ x, f' x = f fun g q => x (q, (ε.symm g).1) (ε.symm g).2) :
    AuxStruct23 (aux_decl_516 h D₀ aux_sym_1403 z P p km σ₁ h_step_47375 f') 0 (card (aux_sym_10849 C (@aux_sym_6599 aux_sym_5750) Pl U × zmodDef T') * (aux_sym_5750.a + 6)) AuxStruct77 (fun _ => f')
      fun _ (a : aux_sym_10849 C (@aux_sym_6599 aux_sym_5750) Pl U × zmodDef T' → Option (@aux_sym_6599 aux_sym_5750) → aux_sym_7815 l) =>
        aux_sym_294 ((∀ p g, a (p, g) none = a (σ p, g + (aux_sym_10849.aux_sym_90 ε arg p - aux_sym_10849.aux_sym_90 ε arg (σ p))) none) ∧
          ∀ p g r, a (p, g) (some r) = a (aux_sym_10849.aux_sym_7321 ρ p, g) (some r)) := by
  have aux_sym_619 := hz.out
  refine ⟨Bool, inferInstance, fun v i _ => aux_sym_10849.aux_sym_212 v i, fun v b _ => aux_sym_10849.aux_decl_385 ε arg (fun c => @aux_sym_1505.ev aux_sym_5750 (rel c))
    (.inl 0) v.1 b, by simp [aux_sym_190.aux_decl_53]; omega, by simp [aux_sym_190.aux_decl_53]; omega,
    fun _ _ => (AuxStruct4.const _).mono (by simp [aux_sym_190.aux_decl_53]) zero_le, fun _ _ => (AuxStruct4.const _).mono (by simp [aux_sym_190.aux_decl_53]) zero_le,
    ?_, fun κ _ => ?_, fun κ o => aux_sym_10849.option_eq_lem_7 o, fun κ x => ?_⟩
  · rintro ⟨c | c, g⟩ (_ | _) _
    · exact AuxNs5922.eq h ..
    · simp only [aux_sym_10849.aux_decl_385]
      split_ifs
      exacts [AuxNs5922.aux_sym_111 h hV hm (rel c.1) some _, AuxNs5922.aux_sym_62]
    all_goals exact AuxNs5922.aux_sym_62
  · refine (sum_le_card_nsmul _ _ (card (Option (@aux_sym_6599 aux_sym_5750)) + card Bool) fun v _ =>
      add_le_add (card_le_univ _) (card_le_univ _)).trans ?_
    rw [Fintype.card_option, card_eq_lem_191, Fintype.card_bool]
    exact le_rfl
  · dsimp only
    rw [hf', hf]
    simp only [← aux_sym_10849.prod_lem_14 ε arg x (fun c => @aux_sym_1505.ev aux_sym_5750 (rel c)) (.inl 0)]
    refine (aux_sym_10849.sum_eq_lem_9 ε arg x s1 s2 r2 fun a => ∏ g, ∏ c, ∏ q, @aux_sym_1505.ev aux_sym_5750 (rel c) fun r =>
      a (.inl (c, .inl 0), g) (some r) (q + (ε.symm (arg c r).1).2)).trans (sum_congr rfl fun a _ => ?_)
    rw [prod_mul_distrib, prod_eq_lem_128, aux_sym_10849.prod_eq_of_option_lem_3, ← mul_assoc, mul_right_comm, aux_eq_lem_2442, aux_eq_lem_2442]
    exact congrArg (· * _) (aux_eq_lem_4920 ⟨fun k => ⟨⟨k.1, k.2⟩, k.3, k.4⟩, fun k => ⟨k.1.1, k.1.2, k.2.1, k.2.2⟩⟩)

lemma card_le_lem_212 {A : Type} [Fintype A] {y : ℕ} (hA : 3 ≤ card A) (hy : 1 ≤ y) (hP : card Pl ≤ y) (hU : card U ≤ y)
    (hC : card C ≤ y) : card (aux_sym_10849 C A Pl U) ≤ 2 * card A * y := by
  have := Nat.mul_le_mul_right (card A) hC
  have := Nat.mul_le_mul_right y hA
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option]
  nlinarith

theorem aux_sym_697 (h : AuxNs2525 𝓜 aux_sym_5750) (hm : 2 * 2 ^ l ≤ aux_sym_1403) (ha : aux_sym_5750.a + 3 ≤ z) {P : AuxStruct66} {p : AuxNs841}
    (hV : aux_sym_5750.AuxNs149 D₀ 0 P.i₀) {D : Type} [Fintype D] (hD : 4 ≤ card D) (ε : zmodDef T' × zmodDef l ≃+ zmodDef T) {y : ℕ}
    (hy : 1 ≤ y) (hP : card Pl ≤ y) {f : (zmodDef T → Pl → F) → aux_sym_7418} (hf : @AuxNs5964 aux_sym_5750 _ _ y f) {B : ℕ}
    (hB : B = card D * (2 * ((aux_sym_5750.a + 3) ^ 2 * y * 2 ^ T'))) :
    aux_sym_4958 (aux_decl_516 h D₀ aux_sym_1403 z P p km σ₁ h_step_47375 fun x : Pl × zmodDef T' → aux_sym_7815 l => f fun g q => x (q, (ε.symm g).1) (ε.symm g).2)
      0 D 0 B (aux_sym_5750.a + 3) (2 * (aux_sym_5750.a + 3) * y) T' B (B ^ 2) := by
  obtain ⟨U, C, _, _, arg, rel, h1, h2, h3⟩ := hf
  obtain ⟨σ, s1, s2⟩ := aux_eq_lem_3468 (aux_sym_10849.aux_sym_379 arg)
  obtain ⟨ρ, r2⟩ := aux_decl_229 (@aux_sym_6599 aux_sym_5750)
  obtain ⟨β, hβ⟩ : ∃ β : D → Bool, β.Surjective := by
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Bool) (β := D) (le_trans (by simp) hD)
    exact ⟨_, Function.invFun_surjective e.injective⟩
  obtain ⟨α, hα⟩ : ∃ α, α = aux_sym_5750.a + 3 := ⟨_, rfl⟩
  let en : Fin α ≃ @aux_sym_6599 aux_sym_5750 := (Fintype.equivFinOfCardEq (card_eq_lem_191.trans hα.symm)).symm
  have hY : card (aux_sym_10849 C (@aux_sym_6599 aux_sym_5750) Pl U) ≤ 2 * α * y := by
    simpa only [card_eq_lem_191, hα] using card_le_lem_212 (A := @aux_sym_6599 aux_sym_5750) (card_eq_lem_191 ▸ Nat.le_add_left ..) hy hP h1 h2
  have hX : card (aux_sym_10849 C (@aux_sym_6599 aux_sym_5750) Pl U × zmodDef T') * α ≤ 2 * (α ^ 2 * y * 2 ^ T') := by
    rw [Fintype.card_prod]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul hY (by simp : _ ≤ 2 ^ T'))).trans_eq (by ring)
  have hS := card_option_eq_of_sum_lem (km := km) (σ₁ := σ₁) (h_step_47375 := h_step_47375) (p := p) h hm ha hV ε arg rel h3 s1 s2 r2 (aux_sym_8606 σ₁ nofun)
    fun _ => rfl
  rw [← hα] at hB ha ⊢
  generalize hN : card (aux_sym_10849 C (@aux_sym_6599 aux_sym_5750) Pl U × zmodDef T') = aux_sym_10766 at hX hS
  have hB' : card D * (aux_sym_10766 * α) ≤ B := hB ▸ Nat.mul_le_mul_left _ hX
  have aux_sym_5852 : 4 * (aux_sym_10766 * α) ≤ B := (Nat.mul_le_mul_right _ hD).trans hB'
  have hl : ∀ k, cond (β k) α 1 ≤ α := fun k => by cases β k; exacts [by simp; omega, le_rfl]
  let π : Bool → Equiv.Perm (aux_sym_10849 C (@aux_sym_6599 aux_sym_5750) Pl U × zmodDef T') := fun b => Equiv.prodShear (cond b (aux_sym_10849.aux_sym_7321 ρ) σ) fun p =>
    Equiv.addRight (cond b 0 (aux_sym_10849.aux_sym_90 ε arg p - aux_sym_10849.aux_sym_90 ε arg (σ p)))
  let cell : Bool → Fin z → Option (@aux_sym_6599 aux_sym_5750) := fun b j =>
    cond b (if e : j.1 < α then some (en ⟨j, e⟩) else none) none
  refine ⟨_, _, ⟨(.inr none, 0)⟩, fun k => π (β k), card D * (aux_sym_10766 * α ^ 2), ?_, ⟨_, _, .refl _, hY, fun k =>
    aux_iff_lem_1564.2 ⟨_, fun p => cond (β k) 0 (aux_sym_10849.aux_sym_90 ε arg p - aux_sym_10849.aux_sym_90 ε arg (σ p)), fun _ _ => rfl⟩⟩,
    ⟨Empty, Option (@aux_sym_6599 aux_sym_5750), inferInstance, inferInstance, fun k _ => cell (β k), fun k _ _ => cond (β k) α 1, nofun,
      _, by simp, AuxNs62.aux_sym_169 _, (hS.mono le_rfl ?_).congr fun ω a => aux_eq_lem_4920 ?_, fun _ _ => aux_sym_3631.const _,
      fun k _ _ => ?_, fun ω _ => ?_⟩, ?_⟩
  · rw [hN, Nat.cast_le]
    nlinarith [Nat.zero_le (aux_sym_10766 * aux_sym_5750.a)]
  · nlinarith [Nat.zero_le (aux_sym_10766 * aux_sym_5750.a)]
  · refine (hβ.forall (p := fun b => ∀ o (j : Fin z), j.1 < cond b α 1 →
      a o (cell b j) = a (π b o) (cell b j))).symm.trans (Bool.forall_bool.trans (and_congr ?_ ?_))
    · exact ⟨fun k p g => k (p, g) ⟨0, by omega⟩ one_pos, fun k o _ _ => k o.1 o.2⟩
    · refine ⟨fun k p g r => ?_, fun k o j hj => ?_⟩
      · simpa [cell, π] using k (p, g) ⟨en.symm r, (en.symm r).2.trans_le ha⟩ (en.symm r).2
      · simpa [cell, π, show j.1 < α from hj] using k o.1 o.2 (en ⟨j, hj⟩)
  · exact hl k
  · refine (sum_le_card_nsmul _ _ (aux_sym_10766 * α ^ 2 : ℝ) fun k _ => (sum_le_card_nsmul _ _ (α ^ 2 : ℝ) fun o _ => ?_).trans
      (by rw [card_univ, hN, nsmul_eq_mul])).trans (by rw [card_univ, nsmul_eq_mul])
    exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.2 (hl k)) 2
  · rw [hN]
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) (Nat.cast_le.2 hB') 2)
    push_cast
    ring

end
end aux_sym_4249.AuxNs385.AuxNs429
