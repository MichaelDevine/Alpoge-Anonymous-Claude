module

public import Proofs.Finset.FinsetCardOptionEq4

@[expose] public section

namespace aux_sym_4249.AuxNs385.aux_sym_9762
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aux_sym_209

variable {J J' O : Type} [Fintype J] {n b B q T : ℕ}

def AuxNs1402 (B : ℕ) (c : O → Option (Fin b) → F) : Prop := ∀ o, c o none = 1 → aux_sym_8261 (fun t => c o (some t)) < B

lemma AuxNs1402.aux_sym_3818 {G P : Type} [Fintype O] {c : O → Option (Fin b) → F} (h : AuxNs1402 B c) {Ψ : O → Option (G × (J ⊕ P))}
    (hΨ : AuxNs2813 Ψ) : AuxNs1402 B (aux_sym_3818 Ψ c) := fun p e => by
  obtain ⟨o, ho⟩ := eq_of_option_lem_54 e
  rw [eq_of_option_lem_22 hΨ c ho] at e ⊢
  exact h o e

lemma aux_eq_lem_2017 (σ : J ≃ J) (p : J → Prop) : aux_decl_458 (fun s => p (σ s)) = aux_decl_458 p :=
  card_bij (fun s _ => σ s) (by simp) (by simp) fun s hs => ⟨σ.symm s, by simpa using hs, by simp⟩

lemma sum_eq_lem_797 {G : Type} [Fintype G] (p : G × J → Prop) : ∑ g, aux_decl_458 (fun a => p (g, a)) = aux_decl_458 p := by
  simp only [aux_decl_458, card_filter, Fintype.sum_prod_type]

def optionDef_111 {π : ℕ} (b : ℕ) (s : Fin B × Fin π) : Option (Fin b) → F := aux_sym_47 (aux_sym_7789 b s.1)

lemma aux_le_lem_1510 {π : ℕ} {γ : Fin b → F} (h : aux_sym_8261 γ < B) :
    π ≤ aux_decl_458 fun s : Fin B × Fin π => optionDef_111 b s = aux_sym_47 γ := by
  rw [← aux_eq_lem_14946]
  refine (card_fin π).ge.trans (card_le_card_of_injOn (fun p => (⟨_, h⟩, p)) (fun p _ => ?_) fun _ _ _ _ e => by
    simpa using e)
  exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, congrArg aux_sym_47 (aux_sym_4108 rfl).symm⟩)

lemma aux_lem_27253 {γ γ' : Fin b → F} (h : aux_sym_47 γ = aux_sym_47 γ') : γ = γ' := funext (iff_of_option_lem_8.1 h).2

section
variable {aux_sym_8606 : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → Prop}
  {φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J')}
  {σ : (J → Option (Fin b) → F) → J ≃ J} {e : J ≃ Fin n}

def aux_decl_82 (φ : (J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J'))
    (σ : (J → Option (Fin b) → F) → J ≃ J) (d : J ⊕ J' → zmodDef T) (c : zmodDef T × J → Option (Fin b) → F) :
    zmodDef T × J → Option (zmodDef T × (J ⊕ J')) :=
  aux_sym_7617 d fun g => φ (fun s => c (g, σ (fun a => c (g, a)) s)) fun a => c (g, a)

lemma ne_of_option_lem_2 {k : zmodDef T → J → Option (Fin b) → F} {c : zmodDef T × J → Option (Fin b) → F}
    {φ : zmodDef T → J → Option (J ⊕ J')} (h : ∀ g, AuxNs3684 (k g) (fun a => c (g, a)) (φ g)) (d : J ⊕ J' → zmodDef T)
    (o : zmodDef T × J) (e : c o none = 1) : aux_sym_7617 d φ o ≠ none := by
  simpa [aux_sym_7617] using (h o.1).total o.2 e

lemma sum_le_of_option_lem (h1 : ∀ k c, cardOptionDef B q k c → aux_sym_8606 k c) (h2 : ∀ k c, aux_sym_8606 k c → AuxNs3684 k c (φ k c))
    (hσ : ∀ c : J → Option (Fin b) → F, AuxNs2657 e fun s => c (σ c s)) {m : ℕ} (hm : 0 < m) (ι : ℕ → zmodDef T)
    {c : zmodDef T × J → Option (Fin b) → F} (hc : AuxNs1402 B c) :
    (∀ g, aux_sym_8606 (fun s => c (g, σ (fun a => c (g, a)) s)) fun a => c (g, a)) ∧ AuxNs2813 (aux_decl_82 φ σ (shift e m ι) c) ∧
    (∀ o, c o none = 1 → aux_decl_82 φ σ (shift e m ι) c o ≠ none) ∧
    ∀ γ g, m * aux_decl_458 (fun s => aux_sym_3818 (aux_decl_82 φ σ (shift e m ι) c) c (g, s) = aux_sym_47 γ) ≤
      ∑ j ∈ range m, aux_decl_458 (fun a => c (g - ι j, a) = aux_sym_47 γ) + m * m := by
  have g1 : ∀ g, aux_sym_8606 (fun s => c (g, σ (fun a => c (g, a)) s)) fun a => c (g, a) := fun g =>
    h1 _ _ ⟨fun a => hc (g, a), fun γ _ => by rw [aux_eq_lem_2017 _ fun a => c (g, a) = aux_sym_47 γ]; exact Nat.le_add_right ..⟩
  have g2 := fun g => h2 _ _ (g1 g)
  refine ⟨g1, AuxNs2813.aux_sym_7617 fun g => (g2 g).inj, ne_of_option_lem_2 g2 _, fun γ g => ?_⟩
  exact (sum_le_of_option_lem_5 e hm ι c _ _ g2 (fun g => hσ fun a => c (g, a)) γ g).trans_eq
    (congrArg (· + m * m) (sum_congr rfl fun j _ => aux_eq_lem_2017 _ fun a => c (g - ι j, a) = aux_sym_47 γ))
end

abbrev AuxStruct21 (J J' : Type) := ((J ⊕ J') ⊕ J') ⊕ J'

theorem aux_sym_162 {c₁ : ℕ} (hM : cardOptionDef_3 c₁) : ∃ c, ∀ (T B π q b : ℕ), 0 < q → 0 < B → B ≤ 2 ^ b → b ≤ T →
    q * B * 2 ^ (T / 2 + 3) ≤ B * π → B * π ≤ 2 ^ T →
    ∃ (J' : Type) (_ : Fintype J') (aux_sym_8606 : (zmodDef T × Fin B × Fin π → Option (Fin b) → F) → Prop)
      (Ψ : (zmodDef T × Fin B × Fin π → Option (Fin b) → F) → zmodDef T × Fin B × Fin π →
        Option (zmodDef T × AuxStruct21 (Fin B × Fin π) J')),
      q * card J' ≤ c * (Nat.log 2 q + 1) * B * (B * π) ∧
      (∀ k : zmodDef T × Fin B × Fin π → Fin b → F, (∀ γ : Fin B, #{o | aux_sym_8261 (k o) = γ} ≤ (π + 1) * 2 ^ T) →
        (∀ o, aux_sym_8261 (k o) < B) → aux_sym_8606 (fun o => aux_sym_47 (k o)) ∧ AuxNs2813 (Ψ fun o => aux_sym_47 (k o)) ∧
          (∀ o, Ψ (fun o => aux_sym_47 (k o)) o ≠ none) ∧
          ∀ o g s, Ψ (fun o => aux_sym_47 (k o)) o = some (g, .inl (.inl (.inl s))) → aux_sym_8261 (k o) = s.1) ∧
      AuxNs2885 (Fin ((T + 1) ^ 4)) (c * q ^ 2 * (B * π) * (T + 1) ^ 4) aux_sym_8606 Ψ := by
  obtain ⟨c, hS⟩ := aux_sym_8607 hM
  refine ⟨9 * c + 10 ^ 6, fun T B π q b hq hB hb hT h1 h2 => ?_⟩
  have aux_sym_5952 : card (Fin B × Fin π) = B * π := by simp
  have hq' : q * 2 ^ (T / 2 + 3) ≤ B * π := le_trans (by gcongr; exact Nat.le_mul_of_pos_right _ hB) h1
  have h_step_43330 : q ≤ B * π := (Nat.le_mul_of_pos_right _ (by positivity)).trans hq'
  obtain ⟨n, hn⟩ : ∃ n, B * π = n + 1 := ⟨B * π - 1, by omega⟩
  have aux_sym_3055 : T + 1 ≤ (T + 1) ^ 4 := Nat.le_self_pow (by simp) _
  obtain ⟨J', _, aux_sym_8606, φ, s1, -, aux_sym_7098, aux_sym_9858, aux_sym_4813⟩ := hS (Fin B × Fin π) (Fin ((T + 1) ^ 4)) b B q T (3 * (T + 1) ^ 4) hq hB
    (aux_sym_5952 ▸ h_step_43330) (aux_sym_5952 ▸ h2) (by simp; omega)
  let e : Fin B × Fin π ≃ Fin (n + 1) := Fintype.equivFinOfCardEq (aux_sym_5952.trans hn)
  have : Nonempty (Fin B × Fin π) := ⟨e.symm 0⟩
  obtain ⟨σ, hσ, h_step_10489⟩ := aux_lem_6369 (C := Option (Fin b)) e (hn ▸ h2) (by simpa)
  obtain ⟨ι₁, ι₂, hι⟩ := aux_lt_lem_561 (show T / 2 + (T - T / 2) = T by omega)
  have aux_sym_10171 := ((aux_sym_4813.sorted h_step_10489).aux_sym_7617 (shift e (2 ^ (T / 2)) ι₁)).aux_sym_158
    (((aux_sym_4813.sorted h_step_10489).aux_sym_7617 (shift e (2 ^ (T - T / 2)) ι₂)).aux_sym_158 ((aux_sym_4813.aux_decl_66 (optionDef_111 b)).aux_sym_7617 0))
  refine ⟨J', inferInstance, _, _, s1.trans (by rw [aux_sym_5952]; gcongr; omega), fun k aux_sym_5336 aux_sym_5555 => ?_, aux_sym_10171.mono ?_⟩
  swap
  · simp only [aux_sym_5952, Fintype.card_option, Fintype.card_fin, ← hn]
    have a1 : (T + 1) ^ 3 ≤ (T + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have a2 : 1 ≤ q ^ 2 := by apply Nat.one_le_pow; exact hq
    have a3 : B * π * (b + 1) ≤ B * π * (T + 1) ^ 4 := by gcongr; omega
    have aux_sym_6438 := Nat.mul_le_mul_left (B * π) a1
    have aux_sym_6135 := Nat.mul_le_mul_right (B * π * (T + 1) ^ 4) a2
    generalize (T + 1) ^ 4 = w, (T + 1) ^ 3 = w', B * π = N, q ^ 2 = Q at a3 aux_sym_6438 aux_sym_6135 ⊢
    nlinarith
  have aux_sym_7933 : AuxNs1402 B fun o => aux_sym_47 (k o) := fun o _ => aux_sym_5555 o
  obtain ⟨g1, aux_sym_7635, t1, n1⟩ := sum_le_of_option_lem aux_sym_7098 aux_sym_9858 hσ (Nat.two_pow_pos (T / 2)) ι₁ aux_sym_7933
  have l1 := aux_sym_7933.aux_sym_3818 aux_sym_7635
  obtain ⟨g2, aux_sym_4725, t2, aux_sym_6544⟩ := sum_le_of_option_lem aux_sym_7098 aux_sym_9858 hσ (Nat.two_pow_pos (T - T / 2)) ι₂ l1
  have aux_sym_1247 := l1.aux_sym_3818 aux_sym_4725
  set Ψ₁ := aux_decl_82 φ σ (shift e (2 ^ (T / 2)) ι₁) fun o => aux_sym_47 (k o)
  set x₁ := aux_sym_3818 Ψ₁ fun o => aux_sym_47 (k o)
  set Ψ₂ := aux_decl_82 φ σ (shift e (2 ^ (T - T / 2)) ι₂) x₁
  set x₂ := aux_sym_3818 Ψ₂ x₁
  have aux_sym_8244 : ∀ g, aux_sym_8606 (optionDef_111 b) fun a => x₂ (g, a) := fun g => aux_sym_7098 _ _ ⟨fun a => aux_sym_1247 (g, a), fun γ hγ => by
    have e0 : ∑ g, aux_decl_458 (fun a => aux_sym_47 (k (g, a)) = aux_sym_47 γ) ≤ (π + 1) * (2 ^ (T / 2) * 2 ^ (T - T / 2)) := by
      rw [sum_eq_lem_797 fun o => aux_sym_47 (k o) = aux_sym_47 γ, ← pow_add, show T / 2 + (T - T / 2) = T by omega, ← aux_eq_lem_14946]
      exact (card_le_card fun o ho => by simpa using congrArg aux_sym_8261 (aux_lem_27253 (mem_filter.1 ho).2)).trans (aux_sym_5336 ⟨_, hγ⟩)
    have e1 := le_of_sum_lem_10 (Nat.two_pow_pos _) (Nat.two_pow_pos _) ι₁ ι₂ hι _ _ _ e0 (n1 γ) (aux_sym_6544 γ) g
    have e2 := aux_le_lem_1510 (π := π) hγ
    have aux_sym_7858 : 2 ^ (T - T / 2) ≤ 2 ^ (T / 2 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have aux_sym_755 : 1 + 2 ^ (T / 2) + 2 ^ (T - T / 2) ≤ 2 ^ (T / 2 + 3) := by
      have := Nat.two_pow_pos (T / 2); simp only [pow_succ] at aux_sym_7858 ⊢; omega
    rw [aux_sym_5952]
    exact (Nat.mul_le_mul_left q (e1.trans (by omega))).trans ((mul_add q _ _).le.trans (Nat.add_le_add_left hq' _))⟩
  have aux_sym_9946 := fun g => aux_sym_9858 _ _ (aux_sym_8244 g)
  refine ⟨⟨g1, g2, aux_sym_8244⟩, aux_sym_7635.aux_sym_158 (aux_sym_4725.aux_sym_158 (AuxNs2813.aux_sym_7617 fun g => (aux_sym_9946 g).inj)), fun o => aux_ne_lem_126 (t1 o rfl) fun p hp => ?_,
    fun o g s h => ?_⟩
  · have a1 : x₁ p none = 1 := congrFun (eq_of_option_lem_22 aux_sym_7635 _ hp) none
    exact aux_ne_lem_126 (t2 p a1) fun p' hp' => ne_of_option_lem_2 aux_sym_9946 _ _ ((congrFun (eq_of_option_lem_22 aux_sym_4725 _ hp') none).trans a1)
  · obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.1 (aux_iff_lem_1849.1 h)
    obtain ⟨p', hp', h⟩ := Option.bind_eq_some_iff.1 (aux_iff_lem_1849.1 h)
    have := ((eq_of_option_lem_22 aux_sym_4725 x₁ hp').trans (eq_of_option_lem_22 aux_sym_7635 _ hp)).symm.trans ((aux_sym_9946 p'.1).key _ _ (aux_lem_5666.1 h).1).1
    rw [aux_lem_27253 this, aux_sym_845 (s.1.2.trans_le hb)]

end
end aux_sym_4249.AuxNs385.aux_sym_9762
