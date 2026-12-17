module
public import Proofs.Finset.FinsetCardOptionEq9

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
    (hΨ : AuxNs2813 Ψ) : AuxNs1402 B (aux_sym_3818 Ψ c) := by
  intro o ho
  obtain ⟨o', e⟩ := eq_of_option_lem_54 ho
  rw [eq_of_option_lem_22 hΨ c e] at ho ⊢
  exact h o' ho

lemma aux_eq_lem_2017 (σ : J ≃ J) (p : J → Prop) : aux_decl_458 (fun s => p (σ s)) = aux_decl_458 p := by
  unfold aux_decl_458
  exact Finset.card_equiv σ (by simp)

lemma sum_eq_lem_797 {G : Type} [Fintype G] (p : G × J → Prop) : ∑ g, aux_decl_458 (fun a => p (g, a)) = aux_decl_458 p := by
  simp only [aux_decl_458, Finset.card_filter, Fintype.sum_prod_type]

def optionDef_111 {π : ℕ} (b : ℕ) (s : Fin B × Fin π) : Option (Fin b) → F := aux_sym_47 (aux_sym_7789 b s.1)

lemma aux_le_lem_1510 {π : ℕ} {γ : Fin b → F} (h : aux_sym_8261 γ < B) :
    π ≤ aux_decl_458 fun s : Fin B × Fin π => optionDef_111 b s = aux_sym_47 γ := by
  have := Finset.card_le_card_of_injOn (s := (univ : Finset (Fin π)))
    (t := {s : Fin B × Fin π | optionDef_111 b s = aux_sym_47 γ}) (fun p => ((⟨aux_sym_8261 γ, h⟩ : Fin B), p))
    (by
      intro p _
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, congrArg aux_sym_47 (aux_sym_4108 rfl).symm⟩) (by intro p _ p' _ e; simpa using e)
  simpa [aux_decl_458] using this

lemma aux_lem_27253 {γ γ' : Fin b → F} (h : aux_sym_47 γ = aux_sym_47 γ') : γ = γ' := by
  funext t
  simpa [aux_sym_47] using congrFun h (some t)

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
  have hg : ∀ g, aux_sym_8606 (fun s => c (g, σ (fun a => c (g, a)) s)) fun a => c (g, a) := fun g =>
    h1 _ _ ⟨fun a => hc (g, a), fun γ _ => by dsimp only; rw [aux_eq_lem_2017 (σ fun a => c (g, a)) (fun a => c (g, a) = aux_sym_47 γ)]; omega⟩
  have h_step_27897 := fun g => h2 _ _ (hg g)
  refine ⟨hg, AuxNs2813.aux_sym_7617 fun g => (h_step_27897 g).inj, fun o => ne_of_option_lem_2 h_step_27897 _ o, fun γ g => ?_⟩
  have := sum_le_of_option_lem_5 e hm ι c _ _ h_step_27897 (fun g => hσ fun a => c (g, a)) γ g
  rwa [Finset.sum_congr rfl fun j _ => aux_eq_lem_2017 (σ fun a => c (g - ι j, a)) (fun a => c (g - ι j, a) = aux_sym_47 γ)] at this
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
  obtain ⟨c₀, hc₀⟩ := aux_sym_8607 hM
  refine ⟨9 * c₀ + 10 ^ 6, fun T B π q b hq hB h_step_16121 h_step_6004 h_step_1270 h_step_36673 => ?_⟩
  have hp2 : 1 ≤ 2 ^ (T / 2 + 3) := Nat.one_le_two_pow
  have h_step_43330 : q ≤ B * π := le_trans (by
    calc q = q * 1 * 1 := by ring
      _ ≤ q * B * 2 ^ (T / 2 + 3) := by gcongr; omega) h_step_1270
  have aux_sym_2708 : T + 1 ≤ (T + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
  obtain ⟨J', _, aux_sym_8606, φ, hJ', -, h1, h2, hst⟩ := hc₀ (Fin B × Fin π) (Fin ((T + 1) ^ 4)) b B q T (3 * (T + 1) ^ 4)
    hq hB (by simpa using h_step_43330) (by simpa using h_step_36673) (by simp; omega)
  obtain ⟨n, hn⟩ : ∃ n, B * π = n + 1 := Nat.exists_eq_add_one.mpr (by omega)
  have : Nonempty (Fin B × Fin π) := ⟨(⟨0, hB⟩, ⟨0, by rcases Nat.eq_zero_or_pos π with h | h <;> simp_all⟩)⟩
  let e : Fin B × Fin π ≃ Fin (n + 1) := Fintype.equivFinOfCardEq (by simpa using hn)
  obtain ⟨σ, hσ, h_step_4386⟩ := aux_lem_6369 (C := Option (Fin b)) e (T := T) (hn ▸ h_step_36673) (by simpa using h_step_6004)
  obtain ⟨ι₁, ι₂, hι⟩ := aux_lt_lem_561 (T := T) (T₁ := T / 2) (T₂ := T - T / 2) (by omega)
  have hA := ((hst.sorted h_step_4386).aux_sym_7617 (shift e (2 ^ (T / 2)) ι₁ : _ ⊕ J' → zmodDef T))
  have hB' := ((hst.sorted h_step_4386).aux_sym_7617 (shift e (2 ^ (T - T / 2)) ι₂ : _ ⊕ J' → zmodDef T))
  have hC := (hst.aux_decl_66 (optionDef_111 (π := π) b)).aux_sym_7617 (0 : _ ⊕ J' → zmodDef T)
  refine ⟨J', inferInstance, _, _,
    le_trans hJ' (by simp only [Fintype.card_prod, Fintype.card_fin]; gcongr; omega), ?_, (hA.aux_sym_158 (hB'.aux_sym_158 hC)).mono ?_⟩
  · intro k h_step_45713 hk
    set c0 : zmodDef T × (Fin B × Fin π) → Option (Fin b) → F := fun o => aux_sym_47 (k o) with hc0
    have h_step_14704 : AuxNs1402 B c0 := fun o _ => hk o
    obtain ⟨g1, p1, t1, n1⟩ := sum_le_of_option_lem h1 h2 hσ (m := 2 ^ (T / 2)) (by positivity) ι₁ h_step_14704
    have aux_sym_9303 := h_step_14704.aux_sym_3818 p1
    obtain ⟨g2, p2, t2, aux_sym_6544⟩ := sum_le_of_option_lem h1 h2 hσ (m := 2 ^ (T - T / 2)) (by positivity) ι₂ aux_sym_9303
    have hL2 := aux_sym_9303.aux_sym_3818 p2
    set c1 := aux_sym_3818 (aux_decl_82 φ σ (shift e (2 ^ (T / 2)) ι₁) c0) c0 with hc1
    set c2 := aux_sym_3818 (aux_decl_82 φ σ (shift e (2 ^ (T - T / 2)) ι₂) c1) c1 with aux_sym_514
    have h_step_21241 : 1 + 2 ^ (T / 2) + 2 ^ (T - T / 2) ≤ 2 ^ (T / 2 + 3) := by
      have a1 : 2 ^ (T - T / 2) ≤ 2 ^ (T / 2) * 2 :=
        (Nat.pow_le_pow_right (by norm_num) (show T - T / 2 ≤ T / 2 + 1 by omega)).trans_eq (pow_succ _ _)
      have a2 : 2 ^ (T / 2 + 3) = 2 ^ (T / 2) * 8 := by rw [pow_add]; norm_num
      have a3 := Nat.one_le_two_pow (n := T / 2)
      omega
    have aux_sym_8244 : ∀ g, aux_sym_8606 (optionDef_111 b) fun a => c2 (g, a) := by
      intro g
      refine h1 _ _ ⟨fun a => hL2 (g, a), fun γ hγ => ?_⟩
      have hsum : ∑ g, aux_decl_458 (fun a => c0 (g, a) = aux_sym_47 γ) ≤ (π + 1) * (2 ^ (T / 2) * 2 ^ (T - T / 2)) := by
        rw [sum_eq_lem_797 (fun o => c0 o = aux_sym_47 γ), ← pow_add, show T / 2 + (T - T / 2) = T by omega]
        refine le_trans (Finset.card_le_card ?_) (h_step_45713 ⟨aux_sym_8261 γ, hγ⟩)
        intro o
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun h => congrArg aux_sym_8261 (aux_lem_27253 h)
      have h_step_256 := le_of_sum_lem_10 (by positivity) (by positivity) ι₁ ι₂ hι (fun g => aux_decl_458 fun a => c0 (g, a) = aux_sym_47 γ)
        (fun g => aux_decl_458 fun a => c1 (g, a) = aux_sym_47 γ) (fun g => aux_decl_458 fun a => c2 (g, a) = aux_sym_47 γ) hsum (fun g => n1 γ g)
        (fun g => aux_sym_6544 γ g) g
      have hP := aux_le_lem_1510 (π := π) hγ
      simp only [Fintype.card_prod, Fintype.card_fin]
      have aux_sym_5336 := Nat.mul_le_mul_left q h_step_256
      have aux_sym_5555 := Nat.mul_le_mul_left q hP
      have aux_sym_3657 := Nat.mul_le_mul_left q h_step_21241
      have aux_sym_9236 : q * 2 ^ (T / 2 + 3) ≤ q * B * 2 ^ (T / 2 + 3) := by
        rw [mul_comm q B, mul_assoc]; exact Nat.le_mul_of_pos_left _ hB
      exact (aux_sym_5336.trans_eq (by ring : q * (π + 1 + 2 ^ (T / 2) + 2 ^ (T - T / 2)) =
        q * π + q * (1 + 2 ^ (T    / 2) + 2 ^ (T - T / 2)))).trans (add_le_add aux_sym_5555 ((aux_sym_3657.trans aux_sym_9236).trans h_step_1270))
    have hM3 := fun g => h2 _ _ (aux_sym_8244 g)
    refine ⟨⟨g1, g2, aux_sym_8244⟩, AuxNs2813.aux_sym_158 p1 (AuxNs2813.aux_sym_158 p2 (AuxNs2813.aux_sym_7617 fun g => (hM3 g).inj)), fun o => ?_, fun o g s h => ?_⟩
    · refine aux_ne_lem_126 (t1 o rfl) fun p hp => aux_ne_lem_126 (t2 p ?_) fun p' hp' => ne_of_option_lem_2 hM3 0 p' ?_
      · rw [hc1, eq_of_option_lem_22 p1 c0 hp]; rfl
      · rw [aux_sym_514, eq_of_option_lem_22 p2 c1 hp', hc1, eq_of_option_lem_22 p1 c0 hp]; rfl
    · rw [aux_iff_lem_1849, Option.bind_eq_some_iff] at h
      obtain ⟨p, hp, h⟩ := h
      rw [aux_iff_lem_1849, Option.bind_eq_some_iff] at h
      obtain ⟨p', hp', h⟩ := h
      rw [aux_lem_5666] at h
      have hk' := ((hM3 p'.1).key p'.2 s h.1).1
      change c2 p' = optionDef_111 b s at hk'
      rw [aux_sym_514, eq_of_option_lem_22 p2 c1 hp', hc1, eq_of_option_lem_22 p1 c0 hp] at hk'
      rw [aux_lem_27253 hk', aux_sym_845 (s.1.isLt.trans_le h_step_16121)]
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
    rw [← hn]
    have aux_sym_5336 : B * π * (b + 1) ≤ B * π * (T + 1) ^ 4 := Nat.mul_le_mul_left _ (by omega)
    have aux_sym_5555 : B * π * (T + 1) ^ 3 ≤ B * π * (T + 1) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by norm_num))
    have aux_sym_3657 : B * π * (T + 1) ^ 4 ≤ q ^ 2 * (B * π * (T + 1) ^ 4) := Nat.le_mul_of_pos_left _ (by positivity)
    generalize B * π = X at aux_sym_5336 aux_sym_5555 aux_sym_3657 ⊢
    generalize (T + 1) ^ 4 = Y at aux_sym_5336 aux_sym_5555 aux_sym_3657 ⊢
    generalize (T + 1) ^ 3 = Z at aux_sym_5336 aux_sym_5555 aux_sym_3657 ⊢
    generalize q ^ 2 = Q at aux_sym_5336 aux_sym_5555 aux_sym_3657 ⊢
    nlinarith [Nat.zero_le (X * Y)]

end
end aux_sym_4249.AuxNs385.aux_sym_9762
