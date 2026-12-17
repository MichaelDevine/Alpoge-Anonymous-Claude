module

public import Proofs.Finset.FinsetCardOption37
public import Proofs.Finset.FinsetCardSumLe7
public import Proofs.Finset.FinsetCardSum8

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs57
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419)
open Fintype (card)
noncomputable section

lemma aux_sym_3141 {A B : Type} [Fintype A] [Fintype B] (a : A × B → F) : wt a = ∑ i, wt fun j => a (i, j) := by
  simp only [wt, card_filter, Fintype.sum_prod_type]

lemma aux_sym_2596 [Val] {T : ℕ} {ι : Type} [Fintype ι] {aux_sym_2504 : Frame} {h i : ℕ} {p q : AuxNs6451} {f : (zmodDef T → ι → F) → aux_sym_7418}
    (H : Box aux_sym_2504 h i p f) (e : p.aux_sym_2 = q.aux_sym_2) (h1 : p.cm ≤ q.cm) (h2 : p.s ≤ q.s) (h3 : p.α ≤ q.α) (h4 : p.S ≤ q.S) :
    Box aux_sym_2504 h i q f := by
  obtain ⟨S, _, B, a, b, c, d⟩ := H
  have := Nat.mul_le_mul_right (2 ^ T) h1
  exact ⟨S, _, B, a.trans h4, b.mono h2 h3 fun _ _ => rfl,
    fun x => ⟨(c x).1.trans (pow_le_pow_right₀ one_le_two this), e ▸ (c x).2⟩, fun c' hc => e ▸ d c' (by omega)⟩

lemma card_sum_le_lem_31 {aux_sym_8743 : Type} [Fintype aux_sym_8743] {b : aux_sym_8743 → ℝ} {act fl : aux_sym_8743 → ℕ} {S : ℝ} {N w x σ aux_sym_4937 Δ ν : ℕ}
    (hb : ∀ t, b t ≤ 2 * S + 9 * N * w - act t * w / 4 + 2 * (x + 2) * w * fl t) (hact : 64 * aux_sym_4937 ≤ ∑ t, act t)
    (hfl : ∑ t, fl t ≤ 4 * σ) (hσ : 8 * (x + 2) * σ ≤ aux_sym_4937) (h_step_55217 : card aux_sym_8743 * N ≤ aux_sym_4937) (hΔ : Δ ≤ aux_sym_4937 * w)
    (hν : ν ≤ aux_sym_4937 * w) : ∑ t, b t ≤ 2 * (card aux_sym_8743 * S - Δ - ν) := by
  refine (sum_le_sum fun t _ => hb t).trans ?_
  rw [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_div, ← sum_mul, ← mul_sum,
    ← Nat.cast_sum, ← Nat.cast_sum]
  have h1 : 2 * (x + 2) * (∑ t, fl t) * w ≤ aux_sym_4937 * w :=
    Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ hfl).trans (by linarith))
  have h2 := Nat.mul_le_mul_right w hact
  have h3 := Nat.mul_le_mul_right w h_step_55217
  rify at h1 h2 h3 hΔ hν
  push_cast
  linarith

variable {T : ℕ} {Q X A₁ A₂ Y : Type}

def aux_sym_21 (z : X → F) (a : A₁ ⊕ A₂ → F) : (X ⊕ A₁) ⊕ A₂ → F :=
  Sum.elim (Sum.elim z fun j => a (.inl j)) fun j => a (.inr j)
def auxDef_7094 (e : Q → X → Y) (q : Q) : (X ⊕ A₁) ⊕ A₂ → Y ⊕ Q × (A₁ ⊕ A₂) :=
  Sum.elim (Sum.elim (fun v => .inl (e q v)) fun j => .inr (q, .inl j)) fun j => .inr (q, .inr j)
lemma aux_eq_lem_11013 (e : Q → X → Y) (q : Q) (y : Y → F) (u : Q × (A₁ ⊕ A₂) → F) :
    (fun v => Sum.elim y u (auxDef_7094 e q v)) = aux_sym_21 (fun v => y (e q v)) fun j => u (q, j) :=
  funext fun v => by rcases v with (_ | _) | _ <;> rfl

lemma sum_eq_lem_563 {A : Type} [Fintype Q] [Fintype A] (f : (zmodDef T × Q → A → F) → aux_sym_7418) :
    ∑ u : zmodDef T → Q × A → F, f (fun t j => u t.1 (t.2, j)) = ∑ y, f y :=
  Fintype.sum_equiv ⟨fun u t j => u t.1 (t.2, j), fun y g p => y (g, p.1) p.2, fun _ => rfl, fun _ => rfl⟩ _ _
    fun _ => rfl

def aux_sym_5701 {aux_sym_8743 A aux_sym_6424 : Type} [Fintype aux_sym_8743] [Fintype aux_sym_6424] (fl : Bool × Bool → aux_sym_6424 → A) (σ : ℕ) (y : aux_sym_8743 → A → F) : Prop :=
  ∀ c, ∑ t, wt (fun j => y t (fl c j)) ≤ σ

lemma card_prod_lem_4 [Val] [Fintype Q] {aux_sym_6424 : Type} [Fintype aux_sym_6424] {s : ℕ} {aux_sym_9593 : ((X ⊕ A₁) ⊕ A₂ → F) → aux_sym_7418} (h : aux_sym_5976 s aux_sym_9593)
    (e : Q → X → Y) (fl : Bool × Bool → aux_sym_6424 → A₁ ⊕ A₂) (σ : ℕ) (hT : card (Q × aux_sym_6424) ≤ 2 ^ T) :
    auxDef_2463 (4 * (10 ^ 5 * (card (Q × aux_sym_6424) + (T + 1) ^ 2)) + card Q * s) 0
      fun x : zmodDef T → Y ⊕ Q × (A₁ ⊕ A₂) → F => aux_sym_294 (aux_sym_5701 fl σ fun (t : zmodDef T × Q) j => x t.1 (.inr (t.2, j))) *
        ∏ t : zmodDef T × Q, aux_sym_9593 fun v => x t.1 (auxDef_7094 e t.2 v) := by
  refine ((aux_sym_4497.aux_decl_100 fun c : Bool × Bool => aux_sym_4497.aux_decl_157 (card_sum_le_lem_45 (ι := Y ⊕ Q × (A₁ ⊕ A₂))
    (a := fun x (p : Q × aux_sym_6424) => x (.inr (p.1, fl c p.2))) (fun _ => .aux_sym_353 _) σ hT)).mul
    (aux_sym_4497.aux_decl_367 (card_prod_lem_3 fun q => aux_lem_20789 h (auxDef_7094 e q)))).mono (by simp) (by simp) fun _ x => ?_
  simp only [prod_eq_lem_128, aux_sym_5701, aux_sym_3141, Fintype.sum_prod_type, Fintype.prod_prod_type]

lemma prod_eq_lem_77 [Fintype Q] {J AuxStruct224 Kv S : Type} (z : zmodDef T → Q × J × ((Bool ⊕ AuxStruct224) ⊕ Kv) → F) (a b : zmodDef T → Q × S → F) :
    prodDef_5 z * aux_sym_294 (a = b) = ∏ t, aux_sym_7730 (fun j => aux_decl_319 (aux_decl_351 z a b) t (.inl j)) *
      aux_sym_294 (∀ j, aux_decl_319 (aux_decl_351 z a b) t (.inr (false, j)) = aux_decl_319 (aux_decl_351 z a b) t (.inr (true, j))) := by
  rw [prod_mul_distrib, prod_eq_lem_128, Fintype.prod_prod_type]
  exact congrArg₂ _ rfl (aux_eq_lem_4920 ⟨fun e _ _ => by subst e; rfl, fun e => funext₂ fun g p => e (g, p.1) p.2⟩)

theorem aux_decl_615 [Val] {aux_sym_2504 : Frame} {h i x w s C E N k τ W σ m : ℕ} {p : AuxNs841} {p' : AuxNs6451}
    (HI : AuxNs6609 aux_sym_2504.D i p x w s C) (hF : aux_sym_2504.Flat i (i + 3) h) (Q J AuxStruct224 : Type) [Fintype Q] [Fintype J] [Fintype AuxStruct224]
    (hQ : card Q ≤ W) (aux_sym_5952 : card J ≤ N) (hN : N ≤ 2 ^ k) (hK : card AuxStruct224 ≤ τ) (hk : 2 * k ≤ τ) (hC : C ≤ E)
    (hE : 1 ≤ E) (hw : E * (τ + 1) ≤ w) (hT : W * (E * N) ≤ 2 ^ T) (hp : p.AuxNs1035 h (2 ^ T * W * (E * N)) σ)
    (hσ : 8 * (x + 2) * σ ≤ 2 ^ T * W * N) (hΔ : aux_sym_2504.Δ ≤ 2 ^ T * W * N * w)
    (hm : W * (E * N * w + E * N * (s + w) + E * N * (p.m + 2)) ≤ m)
    (aux_sym_4525 : ∀ (J' : Type) [Fintype J'], card J' ≤ 100 * (x + 2) ^ 2 * N →
      ∃ aux_sym_8606 : (zmodDef T × Q × J' → F) → Prop, (∀ S, wt S ≤ 64 * N * W * 2 ^ T → aux_sym_8606 S) ∧
        Box aux_sym_2504 h (i + 3) p' fun y : zmodDef T → Q × J' × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w) → F =>
          aux_sym_294 (aux_sym_8606 fun r => y r.1 (r.2.1, r.2.2, .inl (.inl true))) * prodDef_5 y) :
    Box aux_sym_2504 h i (⟨3, m + W * (E * N * w), 4 * (10 ^ 5 * (W * (E * N) + (T + 1) ^ 2)) + W * (E * N * (s + w)) +
      W * (E * N * w), 0, W * (N * (x * w))⟩ + p') (prodDef_5 (T := T) (Q := Q) (J := J) (AuxStruct224 := AuxStruct224) (Kv := aux_sym_5109 x w)) := by
  obtain ⟨A₁, A₂, J', aux_sym_6424, AuxStruct196, _, _, _, _, _, F₁, aux_sym_9593, r, f₁, f₂, nm, aux_sym_10311, aux_sym_2291, cF, cN, hL, h_step_25519, hr, E₁, E₂, hnm, h_step_26491⟩ :=
    HI J AuxStruct224 N k τ aux_sym_5952 hN hK hk ((Nat.mul_le_mul_right _ hC).trans hw)
  obtain ⟨aux_sym_8606, hG, hB⟩ := aux_sym_4525 J' aux_sym_2291
  choose b hb h_step_27619 using h_step_26491
  have h_step_12645 : C * N ≤ E * N := Nat.mul_le_mul_right _ hC
  have h_step_29673 : card (A₁ ⊕ A₂) ≤ E * N * w := by simpa using aux_sym_10311.trans (Nat.mul_le_mul_right _ h_step_12645)
  have cs : C * N * (s + w) ≤ E * N * (s + w) := Nat.mul_le_mul_right _ h_step_12645
  have h_step_9387 : card (zmodDef T × Q) ≤ 2 ^ T * W := by simpa using hQ
  have h_step_18741 : card (Q × aux_sym_6424) ≤ W * (E * N) := by simpa using Nat.mul_le_mul hQ (cF.trans h_step_12645)
  have h_step_2443 : ∀ z, AuxNs6840 0 (i + 2) (aux_sym_9593 z * aux_sym_7730 (r z)) ∧ aux_sym_2804 aux_sym_2504.D (aux_sym_9593 z * aux_sym_7730 (r z)) ≤ 2 ^ (E * N * (s + w)) := fun z =>
    ⟨((h_step_25519 z).1.mono (by omega) le_rfl).mul (AuxNs5954.aux_sym_294 _).aux_sym_2, aux_le_lem_1846.trans ((mul_le_of_le_one_right
      (aux_sym_6881 _ _) (aux_le_lem_3759 _)).trans ((h_step_25519 z).2.trans (pow_le_pow_right₀ one_le_two cs)))⟩
  let fl : Bool × Bool → aux_sym_6424 → A₁ ⊕ A₂ := fun c j => cond c.1 (.inr (f₂ c.2 j)) (.inl (f₁ c.2 j))
  refine aux_sym_2596 (Box.aux_lem_140 (m := m) (e := 3) _ (fun y p => r (fun v => y (auxDef_7094 aux_sym_240 p.1 v)) p.2) (fun p => (hr p.2).aux_sym_9758 _)
    (card_prod_lem_4 hL aux_sym_240 fl σ (h_step_18741.trans hT)) (fun y => ⟨?_, ?_⟩) (fun c hc => ?_) hB) rfl ?_ ?_ le_rfl ?_
  · refine aux_le_lem_1846.trans ((mul_le_of_le_one_left (aux_sym_6881 _ _) (aux_le_lem_3759 _)).trans ?_)
    refine (prod_le_of_finset_lem_17 _ _).trans ((prod_le_prod₀ (fun _ _ => aux_sym_6881 _ _) fun _ _ => (h_step_25519 _).2).trans ?_)
    rw [prod_const, card_univ, ← pow_mul]
    refine pow_le_pow_right₀ one_le_two ((Nat.mul_le_mul cs h_step_9387).trans ?_)
    rw [mul_comm (2 ^ T), ← mul_assoc, mul_comm _ W]
    exact Nat.mul_le_mul_right _ (le_trans (Nat.mul_le_mul_left _ (by omega)) hm)
  · exact (AuxNs5954.aux_sym_294 _).aux_sym_2.mul (AuxNs6840.aux_decl_100 fun _ _ => (h_step_25519 _).1.mono (by omega) (by omega))
  · have hc' : c + card (zmodDef T × Q) * (E * N * w + E * N * (s + w) + E * N * (p.m + 2)) + aux_sym_2504.s ≤ h := by
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_left ((Nat.mul_le_mul_right _ h_step_9387).trans ?_) _) _) hc
      rw [mul_assoc, mul_comm]
      exact Nat.mul_le_mul_right _ hm
    have R₁ := sum_prod_of_card_lem_6 (E₁.mono (Nat.le_mul_of_pos_left N hE) ((Nat.mul_le_mul_left _ (by omega)).trans cs))
      (E₂.mono h_step_12645 cs) (hF.aux_sym_60 le_rfl (by omega) (by omega)) (m' := E * N * w)
      (by rw [card_eq_lem_186, ZMod.card]; exact Nat.pow_le_pow_right two_pos (le_trans (by simp) h_step_29673)) hc'
      (aux_lem_10133 hp (Nat.mul_le_mul_right _ h_step_9387)) fun z => aux_decl_319 (aux_decl_351 z.1 z.2.1 z.2.2)
    have R₂ := sum_prod_of_card_lem_3 (T := T) (Q := Q) (c := c) (i := i + 2) (hF.aux_sym_60 (by omega) (by omega) le_rfl)
      (fun z a => aux_sym_9593 (aux_sym_21 z a) * aux_sym_7730 (r (aux_sym_21 z a))) (fun z a => nm (aux_sym_21 z a)) b (fun _ _ => h_step_2443 _)
      (m' := E * N * w) (by rw [card_eq_lem_186, ZMod.card]; exact Nat.pow_le_pow_right two_pos h_step_29673)
      (by rw [mul_add] at hc'; omega) (fun ν c => (hb ν c).congr fun z => aux_sym_10983 _) (fun _ y => aux_sym_5701 fl σ y)
      (fun z y => aux_sym_8606 fun t => r (aux_sym_21 (z (t.1, t.2.1)) (y (t.1, t.2.1))) (t.2.2, .inl (.inl true)))
      (fun z y z' y' e => ⟨fun H c => ?_, fun H => ?_⟩) fun z y aux_sym_2926 aux_sym_6568 nz => ?_
    · refine (R₁.trans (R₂.congr (fun z a a' => ?_) fun _ _ _ => rfl)).congr (fun z a a' => prod_eq_lem_77 ..)
        fun z a a' => ?_
      · rw [sum_eq_lem_218]
        refine sum_congr rfl fun y₁ _ => sum_congr rfl fun y₂ _ => congrArg₂ _ (aux_eq_lem_4920 ?_) rfl
        rw [aux_sym_5701, Prod.forall, Bool.forall_bool]
        rfl
      · rw [← sum_eq_lem_563]
        refine sum_congr rfl fun u _ => ?_
        simp only [prodDef_5, aux_eq_lem_11013, prod_mul_distrib, ← aux_eq_lem_2442, Fintype.prod_prod_type]
        exact mul_mul_mul_comm ..
    · refine le_trans (sum_le_sum fun t _ => le_of_eq (congrArg wt (funext fun j => ?_))) (H c)
      rcases c with ⟨_ | _, c⟩
      exacts [((hnm _ _ (e t)).2 c j).1.symm, ((hnm _ _ (e t)).2 c j).2.symm]
    · simpa only [(hnm _ _ (e _)).1] using H
    · refine (card_sum_le_lem_31 (Δ := aux_sym_2504.Δ) (ν := card (zmodDef T × Q) * card AuxStruct196) (fun t => h_step_27619 _ _ rfl (nz t)) ?_ ?_ hσ
        (Nat.mul_le_mul_right _ h_step_9387) hΔ ?_).trans_eq ?_
      · have := not_le.1 (mt (hG _) aux_sym_6568)
        rw [aux_sym_3141, show 64 * N * W * 2 ^ T = 64 * (2 ^ T * W * N) by ring] at this
        simpa only [aux_sym_3141, Fintype.sum_prod_type] using this.le
      · have := sum_le_card_nsmul univ _ σ fun c _ => aux_sym_2926 c
        rw [sum_comm, card_univ, Fintype.card_prod, Fintype.card_bool, smul_eq_mul] at this
        refine le_trans (le_of_eq (sum_congr rfl fun t _ => ?_)) this
        rw [Fintype.sum_prod_type, sum_add_distrib, add_comm]
        symm
        rw [Fintype.sum_bool]
        rfl
      · rw [mul_assoc _ N]
        refine Nat.mul_le_mul h_step_9387 (cN.trans ?_)
        rw [mul_comm C, mul_assoc]
        exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hC).trans hw)
      · simp only [Fintype.card_prod, Fintype.card_fin, card_eq_lem_186, ZMod.card]
        push_cast
        ring
  · exact Nat.add_le_add_right (Nat.add_le_add_left (by simpa using Nat.mul_le_mul hQ h_step_29673) _) _
  · refine Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add ?_ (Nat.mul_le_mul hQ cs))
      (by simpa using Nat.mul_le_mul hQ h_step_29673)) _
    omega
  · exact Nat.add_le_add_right (by simpa using Nat.mul_le_mul hQ (Nat.mul_le_mul_right (x * w) aux_sym_5952)) _

end
end aux_sym_4249.AuxNs385.AuxNs57
