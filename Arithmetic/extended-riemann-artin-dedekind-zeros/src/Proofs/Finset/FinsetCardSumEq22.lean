module
public import Proofs.Finset.FinsetCardOption87
public import Proofs.ZMod.ZmodFinsetCardLe13
public import Proofs.Finset.FinsetCardSum8
import Proofs.ZMod.ZmodFinsetCard10

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs57
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419)
open Fintype (card)
noncomputable section

lemma aux_sym_3141 {A B : Type} [Fintype A] [Fintype B] (a : A × B → F) : wt a = ∑ i, wt fun j => a (i, j) := by
  simp only [wt, Finset.card_filter]
  exact Fintype.sum_prod_type _

lemma aux_sym_2596 [Val] {T : ℕ} {ι : Type} [Fintype ι] {aux_sym_2504 : Frame} {h i : ℕ} {p q : AuxNs6451} {f : (zmodDef T → ι → F) → aux_sym_7418}
    (H : Box aux_sym_2504 h i p f) (e : p.aux_sym_2 = q.aux_sym_2) (h1 : p.cm ≤ q.cm) (h2 : p.s ≤ q.s) (h3 : p.α ≤ q.α) (h4 : p.S ≤ q.S) :
    Box aux_sym_2504 h i q f := by
  obtain ⟨S, _, B, hS, hB, hn, hr⟩ := H
  refine ⟨S, inferInstance, B, hS.trans h4, aux_sym_4497.mono hB h2 h3 fun _ _ => rfl, fun x => ⟨(hn x).1.trans
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ h1)), e ▸ (hn x).2⟩, fun c hc => ?_⟩
  rw [← e]
  exact hr c (by have := Nat.mul_le_mul_right (2 ^ T) h1; omega)

lemma card_sum_le_lem_31 {aux_sym_8743 : Type} [Fintype aux_sym_8743] {b : aux_sym_8743 → ℝ} {act fl : aux_sym_8743 → ℕ} {S : ℝ} {N w x σ aux_sym_4937 Δ ν : ℕ}
    (hb : ∀ t, b t ≤ 2 * S + 9 * N * w - act t * w / 4 + 2 * (x + 2) * w * fl t) (hact : 64 * aux_sym_4937 ≤ ∑ t, act t)
    (hfl : ∑ t, fl t ≤ 4 * σ) (hσ : 8 * (x + 2) * σ ≤ aux_sym_4937) (h_step_55217 : card aux_sym_8743 * N ≤ aux_sym_4937) (hΔ : Δ ≤ aux_sym_4937 * w)
    (hν : ν ≤ aux_sym_4937 * w) : ∑ t, b t ≤ 2 * (card aux_sym_8743 * S - Δ - ν) := by
  have h_step_36100 : (64 * aux_sym_4937 : ℝ) ≤ ∑ t, (act t : ℝ) := by exact_mod_cast hact
  have h_step_41583 : ∑ t, (fl t : ℝ) ≤ 4 * σ := by exact_mod_cast hfl
  have hσ' : (8 * (x + 2) * σ : ℝ) ≤ aux_sym_4937 := by exact_mod_cast hσ
  have h_step_11478 : (card aux_sym_8743 * N : ℝ) ≤ aux_sym_4937 := by exact_mod_cast h_step_55217
  have h_step_49070 : (Δ : ℝ) ≤ aux_sym_4937 * w := by exact_mod_cast hΔ
  have hν' : (ν : ℝ) ≤ aux_sym_4937 * w := by exact_mod_cast hν
  have hw : (0 : ℝ) ≤ w := by positivity
  have e : ∑ t, (2 * S + 9 * N * w - act t * w / 4 + 2 * (x + 2) * w * fl t : ℝ) =
      card aux_sym_8743 * (2 * S + 9 * N * w) - w / 4 * ∑ t, (act t : ℝ) + 2 * (x + 2) * w * ∑ t, (fl t : ℝ) := by
    rw [Finset.sum_congr rfl fun t _ => show (2 * S + 9 * N * w - act t * w / 4 + 2 * (x + 2) * w * fl t : ℝ) =
      (2 * S + 9 * N * w) - w / 4 * act t + 2 * (x + 2) * w * fl t by ring, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum, ← Finset.mul_sum, Finset.card_univ, nsmul_eq_mul]
  have h1 := (Finset.sum_le_sum fun t _ => hb t).trans e.le
  nlinarith [mul_le_mul_of_nonneg_left h_step_36100 hw, mul_le_mul_of_nonneg_left h_step_41583 (by positivity : (0 : ℝ) ≤ 2 * (x + 2) * w),
    mul_le_mul_of_nonneg_right hσ' hw, mul_le_mul_of_nonneg_right h_step_11478 hw]

variable {T : ℕ} {Q X A₁ A₂ Y : Type}

def aux_sym_21 (z : X → F) (a : A₁ ⊕ A₂ → F) : (X ⊕ A₁) ⊕ A₂ → F :=
  Sum.elim (Sum.elim z fun j => a (.inl j)) fun j => a (.inr j)
def auxDef_7094 (e : Q → X → Y) (q : Q) : (X ⊕ A₁) ⊕ A₂ → Y ⊕ Q × (A₁ ⊕ A₂) :=
  Sum.elim (Sum.elim (fun v => .inl (e q v)) fun j => .inr (q, .inl j)) fun j => .inr (q, .inr j)
lemma aux_eq_lem_11013 (e : Q → X → Y) (q : Q) (y : Y → F) (u : Q × (A₁ ⊕ A₂) → F) :
    (fun v => Sum.elim y u (auxDef_7094 e q v)) = aux_sym_21 (fun v => y (e q v)) fun j => u (q, j) := by
  funext v; rcases v with (v | j) | j <;> rfl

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
  have hb : aux_sym_4497 (card (Bool × Bool) * (10 ^ 5 * (card (Q × aux_sym_6424) + (T + 1) ^ 2))) (card (Bool × Bool) * 0)
      fun (_ : Unit) (x : zmodDef T → Y ⊕ Q × (A₁ ⊕ A₂) → F) =>
        ∏ c : Bool × Bool, aux_sym_294 (∑ g, wt (fun k : Q × aux_sym_6424 => x g (.inr (k.1, fl c k.2))) ≤ σ) :=
    aux_sym_4497.aux_decl_100 fun c => aux_sym_4497.aux_decl_157 (card_sum_le_lem_45 (fun _ => ⟨_, id, fun _ => rfl⟩) σ hT)
  have hl : aux_sym_4497 (card Q * s) 0 fun (_ : Unit) (x : zmodDef T → Y ⊕ Q × (A₁ ⊕ A₂) → F) =>
      ∏ g, ∏ q, aux_sym_9593 fun v => x g (auxDef_7094 e q v) := aux_sym_4497.aux_decl_367 (card_prod_lem_3 fun q => aux_lem_20789 h (auxDef_7094 e q))
  refine aux_sym_4497.mono (hb.mul hl) (by simp) (by simp) fun _ x => ?_
  rw [aux_sym_5701, ← prod_eq_lem_128 (K := aux_sym_7418)]
  congr 1
  · refine Finset.prod_congr rfl fun c _ => aux_eq_lem_4920 (K := aux_sym_7418) ?_
    simp only [Fintype.sum_prod_type, aux_sym_3141]
  · exact (Fintype.prod_prod_type fun t : zmodDef T × Q => aux_sym_9593 fun v => x t.1 (auxDef_7094 e t.2 v)).symm

lemma prod_eq_lem_77 [Fintype Q] {J AuxStruct224 Kv S : Type} (z : zmodDef T → Q × J × ((Bool ⊕ AuxStruct224) ⊕ Kv) → F) (a b : zmodDef T → Q × S → F) :
    prodDef_5 z * aux_sym_294 (a = b) = ∏ t, aux_sym_7730 (fun j => aux_decl_319 (aux_decl_351 z a b) t (.inl j)) *
      aux_sym_294 (∀ j, aux_decl_319 (aux_decl_351 z a b) t (.inr (false, j)) = aux_decl_319 (aux_decl_351 z a b) t (.inr (true, j))) := by
  simp only [prodDef_5, aux_decl_319, aux_decl_351, aux_sym_240, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, Bool.cond_false,
    Bool.cond_true, Finset.prod_mul_distrib, Fintype.prod_prod_type, prod_eq_lem_128]
  congr 1
  exact aux_eq_lem_4920 ⟨fun h _ _ => congrFun (congrFun h _) _, fun h => funext fun g => funext fun x => h (g, x.1) x.2⟩

private lemma aux_lem_27031 (P : Prop) {lo hi : ℕ} : AuxNs6840 lo hi (aux_sym_294 P : aux_sym_7418) := by
  unfold aux_sym_294; split_ifs
  · simpa using AuxNs6840.aux_lem_279 (lo := lo) (hi := hi) 1
  · exact AuxNs6840.aux_sym_256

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
  obtain ⟨A₁, A₂, J', aux_sym_6424, AuxStruct196, _, _, _, _, _, F₁, aux_sym_9593, r, f₁, f₂, nm, hA, hJ', h_step_53365, h_step_10881, h_step_29835, hLc, hr, aux_sym_10280, E2, hnm, h_step_26491⟩ :=
    HI J AuxStruct224 N k τ aux_sym_5952 hN hK hk (le_trans (Nat.mul_le_mul_right _ hC) hw)
  obtain ⟨aux_sym_8606, h_step_48755, hB⟩ := aux_sym_4525 J' hJ'
  choose aux_sym_1749 h_step_51704 hbb' using h_step_26491
  have h_step_4828 : card (zmodDef T) = 2 ^ T := by simp
  have aux_sym_10311 : card Q * (card A₁ + card A₂) ≤ W * (E * N * w) :=
    Nat.mul_le_mul hQ (hA.trans (by gcongr))
  have aux_sym_9065 : card Q * (C * N * (s + w)) ≤ W * (E * N * (s + w)) := Nat.mul_le_mul hQ (by gcongr)
  have cF : card Q * card aux_sym_6424 ≤ W * (E * N) := Nat.mul_le_mul hQ (h_step_53365.trans (by gcongr))
  have hm' : W * (E * N * (s + w)) ≤ m :=
    (Nat.mul_le_mul_left W (by omega : E * N * (s + w) ≤ E * N * w + E * N * (s + w) + E * N * (p.m + 2))).trans hm
  let fl : Bool × Bool → aux_sym_6424 → A₁ ⊕ A₂ := fun c j => cond c.1 (.inr (f₂ c.2 j)) (.inl (f₁ c.2 j))
  have aux_sym_3383 := card_prod_lem_4 (T := T) h_step_29835 (aux_sym_240 (Q := Q) (Λ := J × ((Bool ⊕ AuxStruct224) ⊕ aux_sym_5109 x w)) (S := J × aux_sym_5109 x w)) fl σ
    (by rw [Fintype.card_prod]; exact cF.trans hT)
  have hr' : ∀ aux_sym_2730 : Q × J' × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w), Comp.aux_sym_9419
      fun v : ((Q × J × ((Bool ⊕ AuxStruct224) ⊕ aux_sym_5109 x w) ⊕ Bool × Q × J × aux_sym_5109 x w) ⊕ Q × (A₁ ⊕ A₂) → F) =>
        r (fun u => v (auxDef_7094 aux_sym_240 aux_sym_2730.1 u)) aux_sym_2730.2 := fun aux_sym_2730 => by
    obtain ⟨i₀, φ, hφ⟩ := hr aux_sym_2730.2
    exact ⟨auxDef_7094 aux_sym_240 aux_sym_2730.1 i₀, φ, fun v => hφ _⟩
  have H := Box.aux_lem_140 (f := prodDef_5 (T := T) (Q := Q) (J := J) (AuxStruct224 := AuxStruct224) (Kv := aux_sym_5109 x w)) (e := 3) (m := m) _ _ hr' aux_sym_3383
    ?_ ?_ hB
  · have := Nat.mul_le_mul hQ (Nat.mul_le_mul_right (x * w) aux_sym_5952)
    refine aux_sym_2596 H rfl ?_ ?_ le_rfl ?_ <;> dsimp only [HAdd.hAdd, Add.add] <;>
      simp only [Nat.add_eq, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] <;> omega
  · intro y
    refine ⟨AuxNs228.aux_lem_13999.trans ((AuxNs228.card_prod_le_lem_7 fun t => (hLc _).2).trans
      (pow_le_pow_right₀ (by norm_num) ?_)), (aux_lem_27031 _).mul (AuxNs6840.aux_decl_100 fun t _ => (hLc _).1.mono (Nat.zero_le _) (by omega))⟩
    rw [Fintype.card_prod, h_step_4828, mul_assoc, mul_comm m]
    exact Nat.mul_le_mul_left _ (aux_sym_9065.trans hm')
  · intro c hc
    have aux_sym_514 : c + card (zmodDef T × Q) * (E * N * w + E * N * (s + w) + E * N * (p.m + 2)) + aux_sym_2504.s ≤ h := by
      have : card (zmodDef T × Q) * (E * N * w + E * N * (s + w) + E * N * (p.m + 2)) ≤ m * 2 ^ T := by
        rw [Fintype.card_prod, h_step_4828, mul_assoc, mul_comm m]
        exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hQ).trans hm)
      omega
    have h_step_18285 : C * N * w ≤ E * N * w := by gcongr
    have aux_sym_7689 := sum_prod_of_card_lem_6 (Z := zmodDef T → Q × (J × ((Bool ⊕ AuxStruct224) ⊕ aux_sym_5109 x w)) → F) (aux_sym_3548 := zmodDef T → Q × (J × aux_sym_5109 x w) → F)
      (aux_sym_8743 := zmodDef T × Q) (m' := E * N * w) (σ := σ)
      (aux_sym_10280.mono (u' := E * N) (m' := E * N * (s + w)) (Nat.le_mul_of_pos_left N hE)
        (Nat.mul_le_mul (Nat.mul_le_mul_right _ hC) (by omega)))
      (E2.mono (u' := E * N) (m' := E * N * (s + w)) (by gcongr) (by gcongr))
      (hF.aux_sym_60 le_rfl (by omega) (by omega))
      (by rw [Fintype.card_fun, (by simp : card F = 2)]; exact pow_le_pow_right₀ (by norm_num) (by omega)) aux_sym_514
      (aux_lem_10133 hp (by rw [Fintype.card_prod, h_step_4828]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hQ)))
      fun q t => aux_decl_319 (aux_decl_351 q.1 q.2.1 q.2.2) t
    have hc3 : c + card (zmodDef T × Q) * (C * N * w + C * N * (s + w)) ≤ h := by
      have : card (zmodDef T × Q) * (C * N * w + C * N * (s + w)) ≤ m * 2 ^ T := by
        rw [Fintype.card_prod, h_step_4828, mul_assoc, mul_comm m]
        exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul hQ (show C * N * w + C * N * (s + w) ≤ E * N * w + E * N * (s + w)
          by gcongr)).trans ((Nat.mul_le_mul_left W (by omega)).trans hm))
      omega
    have key : ∀ φ : (A₁ ⊕ A₂ → F) → aux_sym_7418, ∑ a, φ a = ∑ a₁, ∑ a₂, φ (Sum.elim a₁ a₂) := fun φ => by
      rw [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ _) _ _ fun a => congrArg φ (funext fun j => by cases j <;> rfl)
    let AuxStruct77 : (zmodDef T × Q → auxDef_263 J AuxStruct224 x w → F) → (zmodDef T × Q → A₁ ⊕ A₂ → F) → Prop := fun z y =>
      aux_sym_8606 fun rr => r (aux_sym_21 (z (rr.1, rr.2.1)) (y (rr.1, rr.2.1))) (rr.2.2, .inl (.inl true))
    have hP : ∀ (z : zmodDef T × Q → auxDef_263 J AuxStruct224 x w → F) (a : zmodDef T × Q → A₁ ⊕ A₂ → F) z' a',
        (∀ t, nm (aux_sym_21 (z t) (a t)) = nm (aux_sym_21 (z' t) (a' t))) → (aux_sym_5701 fl σ a → aux_sym_5701 fl σ a') ∧ (AuxStruct77 z' a' → AuxStruct77 z a) := by
      intro z a z' a' hn
      have ha : ∀ t c j, a t (fl c j) = a' t (fl c j) := fun t c j => by
        obtain ⟨b, c⟩ := c
        cases b
        exacts [((hnm _ _ (hn t)).2 c j).1, ((hnm _ _ (hn t)).2 c j).2]
      refine ⟨fun hb c => by simpa only [ha] using hb c, fun hg => ?_⟩
      have e : (fun rr : zmodDef T × Q × J' => r (aux_sym_21 (z (rr.1, rr.2.1)) (a (rr.1, rr.2.1))) (rr.2.2, .inl (.inl true))) =
          fun rr => r (aux_sym_21 (z' (rr.1, rr.2.1)) (a' (rr.1, rr.2.1))) (rr.2.2, .inl (.inl true)) :=
        funext fun rr => (hnm _ _ (hn _)).1 _
      show aux_sym_8606 _
      rw [e]
      exact hg
    refine aux_sym_4500.trans (k := 2) (k' := 1) (aux_sym_4500.congr aux_sym_7689 (fun z a b => ?_) (fun z a b => ?_))
      (aux_sym_4500.congr (sum_prod_of_card_lem_3 (T := T) (Q := Q) (i := i + 2) (m := C * N * (s + w)) (m' := C * N * w)
        (hF.aux_sym_60 (by omega) (by omega) le_rfl) (fun z a => aux_sym_9593 (aux_sym_21 z a) * aux_sym_7730 (r (aux_sym_21 z a))) (fun z a => nm (aux_sym_21 z a)) aux_sym_1749
        (fun z a => ⟨((hLc _).1.mono (Nat.zero_le _) le_rfl).mul (aux_lem_27031 _),
          by rw [mul_comm]; exact AuxNs228.aux_lem_13999.trans (hLc _).2⟩)
        (by simpa using pow_le_pow_right₀ (by norm_num : 1 ≤ 2) hA) hc3 (fun ν c => by simp only [key]; exact h_step_51704 ν c) (fun _ y => aux_sym_5701 fl σ y) AuxStruct77 hP ?_)
        (fun z a b => rfl) (fun z a b => ?_))
    · exact prod_eq_lem_77 z a b
    · rw [sum_eq_lem_218]
      refine Fintype.sum_congr _ _ fun y₁ => Fintype.sum_congr _ _ fun y₂ => ?_
      congr 1
      refine aux_eq_lem_4920 (K := aux_sym_7418) ?_
      simp only [aux_sym_5701, AuxNs2327, fl, Prod.forall, Bool.forall_bool, Bool.cond_false, Bool.cond_true, Sum.elim_inl,
        Sum.elim_inr]
    · intro z a aux_sym_7917 hg h_step_41509
      have h_step_3489 : C * N * (τ + 1) ≤ N * w := by
        calc C * N * (τ + 1) = N * (C * (τ + 1)) := by ring
          _ ≤ N * w := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hC).trans hw)
      have hS := card_sum_le_lem_31 (aux_sym_8743 := zmodDef T × Q) (S := (card J : ℝ) * (x * w)) (N := N) (w := w) (x := x) (σ := σ)
        (aux_sym_4937 := 2 ^ T * W * N) (Δ := aux_sym_2504.Δ) (ν := card (zmodDef T × Q) * card AuxStruct196)
        (b := fun t => aux_sym_1749 (nm (aux_sym_21 (z t) (a t))) false + aux_sym_1749 (nm (aux_sym_21 (z t) (a t))) true)
        (act := fun t => wt fun j => r (aux_sym_21 (z t) (a t)) (j, .inl (.inl true)))
        (fl := fun t => ∑ c, ((wt fun j => a t (.inl (f₁ c j))) + wt fun j => a t (.inr (f₂ c j))))
        (fun t => hbb' _ _ rfl (h_step_41509 t)) ?_ ?_ hσ ?_ hΔ ?_
      · refine hS.trans (le_of_eq ?_)
        simp only [Fintype.card_prod, Fintype.card_fin, h_step_4828]
        push_cast
        ring
      · have := lt_of_not_ge (mt (h_step_48755 _) hg)
        simp only [aux_sym_3141] at this
        simp only [Fintype.sum_prod_type]
        linarith
      · rw [Finset.sum_comm]
        simp only [Finset.sum_add_distrib, Fintype.sum_bool]
        have h1 := aux_sym_7917 (false, false)
        have h2 := aux_sym_7917 (false, true)
        have h3 := aux_sym_7917 (true, false)
        have h4 := aux_sym_7917 (true, true)
        simp only [fl, Bool.cond_false, Bool.cond_true] at h1 h2 h3 h4
        omega
      · rw [Fintype.card_prod, h_step_4828]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hQ)
      · rw [Fintype.card_prod, h_step_4828, show 2 ^ T * W * N * w = 2 ^ T * W * (N * w) by ring]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hQ) (h_step_10881.trans h_step_3489)
    · rw [← sum_eq_lem_563]
      refine Fintype.sum_congr _ _ fun u => ?_
      have hi : ∀ t, aux_decl_319 (aux_decl_351 z a b) t = fun v => aux_decl_351 z a b t.1 (aux_sym_240 t.2 v) := fun _ => rfl
      simp only [aux_eq_lem_11013, prodDef_5, hi, AuxStruct77, Sum.elim_inr, Fintype.prod_prod_type, Finset.prod_mul_distrib, ← aux_eq_lem_2442]
      ring

end
end aux_sym_4249.AuxNs385.AuxNs57
