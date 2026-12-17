module
public import Proofs.ZMod.ZmodFinsetCard21
public import Proofs.Finset.FinsetCardSumEq23

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs1120
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aux_sym_209

variable {AuxStruct224 Kv : Type} {η : ℕ}

abbrev aux_sym_8743 (η : ℕ) := zmodDef η × zmodDef η
abbrev aux_sym_9112 (η : ℕ) := zmodDef η × F × zmodDef η
lemma card_eq_lem_205 : card (aux_sym_8743 η) = 2 ^ (2 * η) := by
  simp [two_mul, pow_add]
lemma card_eq_lem_78 : card (aux_sym_9112 η) = 2 * 2 ^ (2 * η) := by
  simp [two_mul, pow_add]; ring
def aux_sym_2944 (c : aux_sym_8743 η → Bool ⊕ AuxStruct224 → F) (m : aux_sym_8743 η → zmodDef η) (i : aux_sym_8743 η) : aux_sym_9112 η := (i.1, aux_sym_957 c i, m i)
def aux_sym_6388 (c : aux_sym_8743 η → Bool ⊕ AuxStruct224 → F) (m : aux_sym_8743 η → zmodDef η) : aux_sym_9112 η → Option (Bool × Fin η) → F :=
  aux_sym_192 (AuxStruct247 c) (aux_sym_2944 c m) fun i => optionDef_79 (aux_decl_685 i.2 (lead c Prod.fst i))

lemma aux_lem_23902 {c : aux_sym_8743 η → Bool ⊕ AuxStruct224 → F} {m : aux_sym_8743 η → zmodDef η} (h : AuxNs5963 c Prod.fst m) (i j : aux_sym_8743 η) (a : AuxStruct247 c i)
    (b : AuxStruct247 c j) (e : aux_sym_2944 c m i = aux_sym_2944 c m j) : i = j := by
  simp only [aux_sym_2944, Prod.mk.injEq] at e
  exact h i j a b e.1 e.2.1 e.2.2

lemma aux_iff_lem_732 {V : Type} [Zero V] {c : aux_sym_8743 η → Bool ⊕ AuxStruct224 → F} {m : aux_sym_8743 η → zmodDef η} (h : aux_sym_1152 c)
    (hm : ∀ i, AuxStruct247 c i → m (aux_decl_364 c i) = m i) (hn : AuxNs5963 c Prod.fst m) (v : aux_sym_8743 η → V) (u : aux_sym_9112 η → V) :
    ((∀ s, aux_sym_6388 c m s none ≠ 1 → u s = 0) ∧
      (∀ μ : zmodDef η, auxDef_5885 (fun n : zmodDef η ⊕ F × zmodDef η =>
          Sum.elim (fun _ => 0) (fun n => aux_sym_6388 c m (n.2, n.1, μ) none) n = 1)
        (Sum.elim (fun _ => 0) Prod.fst) (Sum.elim (fun _ => 0) fun n t => aux_sym_6388 c m (n.2, n.1, μ) (some (true, t)))
        (Sum.elim (fun _ => 0) fun n => u (n.2, n.1, μ))) ∧
      ∀ a : zmodDef η, auxDef_5885 (fun n => Sum.elim (fun n => c (a, n) (.inl true)) (fun n => aux_sym_6388 c m (a, n) none) n = 1)
        (Sum.elim (fun _ => 0) fun _ => 1) (Sum.elim id fun n t => aux_sym_6388 c m (a, n) (some (false, t)))
        (Sum.elim (fun n => v (a, n)) fun n => u (a, n))) ↔
    u = aux_sym_192 (AuxStruct247 c) (aux_sym_2944 c m) v ∧ ∀ i, AuxStruct247 c i → v i = v (aux_decl_364 c i) := by
  have hν : ∀ i j, AuxStruct247 c i → AuxStruct247 c j → aux_sym_2944 c m i = aux_sym_2944 c m j → i = j := aux_lem_23902 hn
  have h_step_24349 : ∀ s, aux_sym_6388 c m s none = 1 ↔ ∃ i, AuxStruct247 c i ∧ aux_sym_2944 c m i = s := fun s =>
    aux_iff_lem_124 (ac := AuxStruct247 c) (ν := aux_sym_2944 c m) (v := fun i => optionDef_79 (aux_decl_685 i.2 (lead c Prod.fst i))) (r := none)
      (fun _ => rfl) s
  have hat : ∀ i, AuxStruct247 c i → aux_sym_6388 c m (aux_sym_2944 c m i) = optionDef_79 (aux_decl_685 i.2 (lead c Prod.fst i)) := fun i a => aux_lem_6367 hν a
  have hB := aux_iff_lem_1658 (c := c) (G := zmodDef η) (X := zmodDef η) (AuxStruct196 := zmodDef η) (V := V) h m Prod.fst Prod.fst
    (ta := fun _ _ => (0 : zmodDef η))
    (fb := fun g n => aux_sym_6388 c m (n.2, n.1, g) none) (tb := fun g n t => aux_sym_6388 c m (n.2, n.1, g) (some (true, t)))
    (va := fun _ _ => (0 : V)) (vb := fun g n => u (n.2, n.1, g))
    (fun g n => by
      rw [h_step_24349]
      constructor
      · rintro ⟨i, a, e⟩
        simp only [aux_sym_2944, Prod.ext_iff] at e
        exact ⟨i, a, e.2.2, Prod.ext e.2.1 e.1⟩
      · rintro ⟨i, a, rfl, rfl⟩
        exact ⟨i, a, rfl⟩)
    hm (fun i a => by funext t; show aux_sym_6388 c m (aux_sym_2944 c m i) _ = _; rw [hat i a]; rfl)
    (fun i j a b h1 h2 h3 => hn i j a b h3 h2 h1)
  have hA := aux_iff_lem_2062 (ac := AuxStruct247 c) (G := zmodDef η) (A := zmodDef η) (B := F × zmodDef η) (T := zmodDef η) (V := V)
    Prod.fst Prod.snd (fun i => (aux_sym_957 c i, m i))
    (fa := fun g n => c (g, n) (.inl true)) (fb := fun g n => aux_sym_6388 c m (g, n) none) (ta := fun _ => id)
    (tb := fun g n t => aux_sym_6388 c m (g, n) (some (false, t))) (va := fun g n => v (g, n)) (vb := fun g n => u (g, n))
    (fun g n => ⟨fun a => ⟨(g, n), a, rfl, rfl⟩, by rintro ⟨i, a, rfl, rfl⟩; exact a⟩)
    (fun g n => by
      rw [h_step_24349]
      constructor
      · rintro ⟨i, a, e⟩
        simp only [aux_sym_2944, Prod.ext_iff] at e
        exact ⟨i, a, e.1, Prod.ext e.2.1 e.2.2⟩
      · rintro ⟨i, a, rfl, rfl⟩
        exact ⟨i, a, rfl⟩)
    (fun i a => by funext t; show aux_sym_6388 c m (aux_sym_2944 c m i) _ = _; rw [hat i a]; rfl)
    (fun i j _ _ h1 h2 => Prod.ext h1 h2)
  rw [aux_lem_25298 hν]
  constructor
  · rintro ⟨h0, hc, hg⟩
    have hC := hA.1 hg
    have hM := hB.1 hc
    refine ⟨⟨fun i a => (hC i a).symm, fun s hs => h0 s fun e => hs ((h_step_24349 s).1 e)⟩, fun i a => ?_⟩
    calc v i = u (aux_sym_2944 c m i) := hC i a
      _ = u (aux_sym_2944 c m (aux_decl_364 c i)) := hM i a
      _ = v (aux_decl_364 c i) := (hC _ (aux_lem_5897 h a)).symm
  · rintro ⟨⟨hu, h0⟩, hmt⟩
    refine ⟨fun s hs => h0 s fun e => hs ((h_step_24349 s).2 e), hB.2 fun i a => ?_, hA.2 fun i a => (hu i a).symm⟩
    calc u (aux_sym_2944 c m i) = v i := hu i a
      _ = v (aux_decl_364 c i) := hmt i a
      _ = u (aux_sym_2944 c m (aux_decl_364 c i)) := (hu _ (aux_lem_5897 h a)).symm

variable [Fintype AuxStruct224] [Fintype Kv]

lemma card_option_eq_lem_3 (hc : cardDef_48) (AuxStruct224 : Type) [Fintype AuxStruct224] (η : ℕ) : ∃ col : (aux_sym_8743 η → Bool ⊕ AuxStruct224 → F) → aux_sym_8743 η → zmodDef η,
    (∀ c, aux_sym_1152 c → (∀ i, AuxStruct247 c i → col c (aux_decl_364 c i) = col c i) ∧ AuxNs5963 c Prod.fst (col c)) ∧
    ∀ (ι : Type) (c : (ι → F) → aux_sym_8743 η → Bool ⊕ AuxStruct224 → F) (o : (ι → F) → aux_sym_9112 η → Option (Bool × Fin η) → F),
      (∀ j t, aux_sym_9419 (c · j t)) → (∀ s t, aux_sym_9419 (o · s t)) →
      aux_sym_5976 (3 * 10 ^ 14 * 2 ^ (2 * η) * (card AuxStruct224 + η + 1) ^ 5) fun x => aux_sym_294 (o x = aux_sym_6388 (c x) (col (c x)) ∧ aux_sym_1152 (c x)) := by
  obtain ⟨col, h_step_18200, h_step_33321⟩ := card_eq_lem_93 hc (aux_sym_8743 η) AuxStruct224 (Fin η) (σ := 2 * η) (η := η) card_eq_lem_205.le (by omega)
  refine ⟨fun c => col c Prod.fst, fun c aux_sym_6589 => ?_, fun ι c o hc ho => ?_⟩
  · exact ⟨(h_step_33321 c _ aux_sym_6589).1, (h_step_33321 c _ aux_sym_6589).2 Prod.snd fun i j _ _ h1 _ h2 => Prod.ext h1 h2⟩
  have : Nonempty ι := by obtain ⟨i, -⟩ := hc (0, 0) (.inl true); exact ⟨i⟩
  have aux_sym_6589 : ∀ i, aux_sym_9419 fun y : ι ⊕ Bool × aux_sym_8743 η × Fin η → F => y i := fun i => ⟨i, id, fun _ => rfl⟩
  have hk : ∀ a : F, aux_sym_9419 fun _ : ι ⊕ Bool × aux_sym_8743 η × Fin η → F => a :=
    fun a => ⟨.inl (Classical.arbitrary ι), fun _ => a, fun _ => rfl⟩
  have hl : ∀ {f : (ι → F) → F}, aux_sym_9419 f → aux_sym_9419 fun y : ι ⊕ Bool × aux_sym_8743 η × Fin η → F => f fun i => y (.inl i) := by
    rintro f ⟨i, φ, h⟩; exact ⟨.inl i, φ, fun y => h _⟩
  have hM : 3 * 2 ^ (2 * η) ≤ 2 ^ (2 * η + 2) := by rw [pow_add]; omega
  have h1 := h_step_18200 (ι ⊕ Bool × aux_sym_8743 η × Fin η) (fun y => c fun i => y (.inl i)) (fun _ j => j.1)
    (fun y j t => y (.inr (false, j, t)))
    (fun j t => hl (hc j t)) (fun _ _ => hk _) (fun _ _ => aux_sym_6589 _)
  have h2 := of_card_lem_88 (ι := ι ⊕ Bool × aux_sym_8743 η × Fin η) (c := fun y => c fun i => y (.inl i)) (aux_sym_5829 := fun _ j t => j.1 t)
    (w := fun y j t => y (.inr (true, j, t)))
    (fun j t => hl (hc j t)) (fun _ _ => hk _) (fun _ _ => aux_sym_6589 _) (M := 3 * 2 ^ (2 * η)) (k := 2 * η + 2)
    (b := 9 * (card AuxStruct224 + η + 1)) (by rw [card_eq_lem_205]; omega) hM (by simp; omega)
  have h3 := of_card_option_lem_2 (ι := ι ⊕ Bool × aux_sym_8743 η × Fin η) (act := fun y i => c (fun i => y (.inl i)) i (.inl true))
    (ν := fun y i => (i.1, c (fun i => y (.inl i)) i (.inl false), fun t => y (.inr (false, i, t))))
    (val := fun y i r => aux_decl_685 i.2 (fun t => y (.inr (true, i, t))) r) auxDef_11574 (out := fun y => o fun i => y (.inl i))
    (fun i => hl (hc i _))
    (fun i t => aux_lem_31268 (g := fun _ => i.1) (m := fun y t => y (.inr (false, i, t))) (fun _ => hk _) (hl (hc i _))
      (fun _ => aux_sym_6589 _) t)
    (fun i r => aux_lem_18718 (fun _ => hk _) (fun _ => aux_sym_6589 _) r) (fun s t => hl (ho s t)) (M := 3 * 2 ^ (2 * η))
    (k := 2 * η + 2) (b := 9 * (card AuxStruct224 + η + 1)) (by rw [card_eq_lem_205, card_eq_lem_78]; omega) hM (by simp; omega)
  have := card_lem_40 (aux_lem_26413 (aux_lem_26413 h1 h2) h3)
    (fun x q => cond q.1 (lead (c x) Prod.fst q.2.1 q.2.2) (col (c x) Prod.fst q.2.1 q.2.2))
    (q := fun x => o x = aux_sym_6388 (c x) (col (c x) Prod.fst) ∧ aux_sym_1152 (c x)) fun x b => by
      constructor
      · rintro ⟨⟨e1, e2⟩, aux_sym_7858⟩
        obtain ⟨hw, aux_sym_6589⟩ := aux_iff_lem_292.1 e2
        obtain rfl : b = fun q => cond q.1 (lead (c x) Prod.fst q.2.1 q.2.2) (col (c x) Prod.fst q.2.1 q.2.2) := by
          funext q
          obtain ⟨_ | _, j, t⟩ := q
          · exact congrFun (congrFun e1 j) t
          · exact congrFun (congrFun hw j) t
        have hn := (h_step_33321 (c x) _ aux_sym_6589).2 Prod.snd fun i j _ _ h1 _ h2 => Prod.ext h1 h2
        exact ⟨rfl, (iff_of_option_lem aux_injective_lem_172 fun i j a b e => aux_lem_23902 hn i j a b e).1 aux_sym_7858, aux_sym_6589⟩
      · rintro ⟨rfl, e, aux_sym_6589⟩
        have hn := (h_step_33321 (c x) _ aux_sym_6589).2 Prod.snd fun i j _ _ h1 _ h2 => Prod.ext h1 h2
        exact ⟨⟨rfl, aux_iff_lem_292.2 ⟨rfl, aux_sym_6589⟩⟩, (iff_of_option_lem aux_injective_lem_172 fun i j a b e => aux_lem_23902 hn i j a b e).2 e⟩
  refine aux_lem_18852 this ?_
  rw [Fintype.card_prod, Fintype.card_prod, card_eq_lem_205, Fintype.card_bool, Fintype.card_fin]
  generalize 2 ^ (2 * η) = N
  generalize card AuxStruct224 = a
  have e1 : (a + η + 2 * η + 1) ^ 5 ≤ 243 * (a + η + 1) ^ 5 := by
    calc _ ≤ (3 * (a + η + 1)) ^ 5 := Nat.pow_le_pow_left (by omega) _
      _ = _ := by ring
  have e2 : (a + η + 1) ^ 3 ≤ (a + η + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have aux_sym_7858 : η ≤ (a + η + 1) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
  nlinarith [Nat.mul_le_mul_left N e1, Nat.mul_le_mul_left N e2, Nat.mul_le_mul_left N aux_sym_7858]

abbrev aux_decl_471 (η : ℕ) (Kv : Type) := aux_sym_9112 η × (Option (Bool × Fin η) ⊕ Kv)

def aux_decl_319 (x : aux_sym_8743 η × ((Bool ⊕ AuxStruct224) ⊕ Kv) ⊕ aux_decl_471 η Kv → F) (p : Bool × zmodDef η) :
    (zmodDef η ⊕ F × zmodDef η) × ((Bool ⊕ Fin η) ⊕ Kv) → F :=
  cond p.1
    (auxDef_4425 (Sum.elim (fun _ => 0) fun n => x (.inr ((n.2, n.1, p.2), .inl none))) (Sum.elim (fun _ => 0) Prod.fst)
      (Sum.elim (fun _ => 0) fun n t => x (.inr ((n.2, n.1, p.2), .inl (some (true, t)))))
      (Sum.elim (fun _ => 0) fun n k => x (.inr ((n.2, n.1, p.2), .inr k))))
    (auxDef_4425 (Sum.elim (fun n => x (.inl ((p.2, n), .inl (.inl true)))) fun n => x (.inr ((p.2, n), .inl none)))
      (Sum.elim (fun _ => 0) fun _ => 1) (Sum.elim id fun n t => x (.inr ((p.2, n), .inl (some (false, t)))))
      (Sum.elim (fun n k => x (.inl ((p.2, n), .inr k))) fun n k => x (.inr ((p.2, n), .inr k))))

lemma aux_lem_17296 (p n) : aux_sym_9419 fun x : aux_sym_8743 η × ((Bool ⊕ AuxStruct224) ⊕ Kv) ⊕ aux_decl_471 η Kv → F => aux_decl_319 x p n := by
  have aux_sym_6589 : ∀ i, aux_sym_9419 fun x : aux_sym_8743 η × ((Bool ⊕ AuxStruct224) ⊕ Kv) ⊕ aux_decl_471 η Kv → F => x i := fun i => ⟨i, id, fun _ => rfl⟩
  have hc : ∀ a : F, aux_sym_9419 fun _ : aux_sym_8743 η × ((Bool ⊕ AuxStruct224) ⊕ Kv) ⊕ aux_decl_471 η Kv → F => a :=
    fun a => ⟨.inl ((0, 0), .inl (.inl true)), fun _ => a, fun _ => rfl⟩
  obtain ⟨_ | _, μ⟩ := p <;> refine aux_sym_2430 ?_ ?_ ?_ ?_ n <;> rintro (_ | _) <;> (try intro) <;>
    first | exact hc _ | exact aux_sym_6589 _

lemma aux_lem_851 (hc : cardDef_48) (AuxStruct224 Kv : Type) [Fintype AuxStruct224] [Fintype Kv] (η : ℕ) :
    ∃ L : (aux_sym_8743 η × ((Bool ⊕ AuxStruct224) ⊕ Kv) ⊕ aux_decl_471 η Kv → F) → aux_sym_7418,
      aux_sym_5976 (3 * 10 ^ 14 * 2 ^ (2 * η) * (card AuxStruct224 + η + 1) ^ 5 + 2 * 2 ^ (2 * η) * card Kv) L ∧ (∀ x, AuxNs5954 (L x)) ∧
      ∀ x, aux_sym_7730 x = ∑ a, L (Sum.elim x a) * ∏ p, aux_sym_7730 (aux_decl_319 (Sum.elim x a) p) := by
  obtain ⟨col, h_step_33321, h_step_18200⟩ := card_option_eq_lem_3 hc AuxStruct224 η
  have aux_sym_6589 : ∀ i, aux_sym_9419 fun y : aux_sym_8743 η × ((Bool ⊕ AuxStruct224) ⊕ Kv) ⊕ aux_decl_471 η Kv → F => y i := fun i => ⟨i, id, fun _ => rfl⟩
  refine ⟨fun y => aux_sym_294 ((fun s o => y (.inr (s, .inl o))) = aux_sym_6388 (fun j k => y (.inl (j, .inl k)))
      (col fun j k => y (.inl (j, .inl k))) ∧ aux_sym_1152 fun j k => y (.inl (j, .inl k))) *
    aux_sym_294 (∀ q : aux_sym_9112 η × Kv, y (.inr (q.1, .inl none)) ≠ 1 → y (.inr (q.1, .inr q.2)) = 0), ?_,
    fun _ => (AuxNs5954.aux_sym_294 _).mul (AuxNs5954.aux_sym_294 _), fun x => ?_⟩
  ·
    refine aux_sym_5976.mono (aux_sym_5976.mul (h_step_18200 _ (fun y j k => y (.inl (j, .inl k))) (fun y s o => y (.inr (s, .inl o)))
      (fun _ _ => aux_sym_6589 _) (fun _ _ => aux_sym_6589 _)) (card_lem_107 fun q : aux_sym_9112 η × Kv => aux_sym_8141 (aux_sym_6589 (.inr (q.1, .inl none)))
        (aux_sym_6589 (.inr (q.1, .inr q.2))) (aux_sym_6589 (.inr (q.1, .inl none))) fun a b _ => a ≠ 1 → b = 0)) ?_ fun _ => rfl
    rw [Fintype.card_prod, card_eq_lem_78]
    ring_nf
    rfl
  set c : aux_sym_8743 η → Bool ⊕ AuxStruct224 → F := fun j k => x (j, .inl k)
  set v : aux_sym_8743 η → Kv → F := fun i k => x (i, .inr k)
  rw [aux_eq_lem_14350]
  simp only [Fintype.prod_prod_type, Fintype.prod_bool, aux_decl_319, Bool.cond_true, Bool.cond_false, aux_eq_lem_14481, prod_eq_lem_128,
    aux_eq_lem_2442, Sum.elim_inl, Sum.elim_inr]
  refine (ZmodFinsetNs5.sum_eq_lem_914 (fun q => Sum.elim (aux_sym_6388 c (col c) q.1) (aux_sym_192 (AuxStruct247 c) (aux_sym_2944 c (col c)) v q.1) q.2)
    fun a => ?_).symm
  constructor
  · rintro ⟨⟨⟨hca, h_step_35170⟩, h0⟩, hP⟩
    have h_step_26302 : ∀ s o, a (s, .inl o) = aux_sym_6388 c (col c) s o := fun s o => congrFun (congrFun hca s) o
    obtain ⟨hm, hn⟩ := h_step_33321 c h_step_35170
    simp only [h_step_26302] at hP h0
    obtain ⟨hu, hmt⟩ := (aux_iff_lem_732 h_step_35170 hm hn v fun s k => a (s, .inr k)).1
      ⟨fun s hs => funext fun k => h0 (s, k) hs, hP.1, hP.2⟩
    refine ⟨funext fun q => ?_, h_step_35170, hmt⟩
    obtain ⟨s, o | k⟩ := q
    · exact h_step_26302 s o
    · exact congrFun (congrFun hu s) k
  · rintro ⟨rfl, h_step_35170, hmt⟩
    obtain ⟨hm, hn⟩ := h_step_33321 c h_step_35170
    obtain ⟨h0, hP⟩ := (aux_iff_lem_732 h_step_35170 hm hn v (aux_sym_192 (AuxStruct247 c) (aux_sym_2944 c (col c)) v)).2 ⟨rfl, hmt⟩
    exact ⟨⟨⟨rfl, h_step_35170⟩, fun q hq => congrFun (h0 q.1 hq) q.2⟩, hP⟩

theorem card_lem_106 (hc : cardDef_48) (T η : ℕ) (Q J AuxStruct224 Kv : Type) [Fintype Q] [Fintype J] [Fintype AuxStruct224] [Fintype Kv]
    (aux_sym_5952 : card J ≤ 2 ^ (2 * η)) :
    AuxNs5492 (10 ^ 15 * card Q * 2 ^ (2 * η) * (card Kv + (card AuxStruct224 + η + 1) ^ 5)) 0
      (20 * card Q * 2 ^ (2 * η) * (card Kv + card AuxStruct224 + η + 1)) (prodDef_5 (T := T) (Q := Q) (J := J) (AuxStruct224 := AuxStruct224) (Kv := Kv))
      (prodDef_5 (Q := Q × Bool × zmodDef η) (J := Fin 3 × zmodDef η) (AuxStruct224 := Fin η) (Kv := Kv)) := by
  rcases isEmpty_or_nonempty Q with hQ | hQ
  ·
    let r : (Q × J × ((Bool ⊕ AuxStruct224) ⊕ Kv) → F) → (Q × Bool × zmodDef η) × (Fin 3 × zmodDef η) × ((Bool ⊕ Fin η) ⊕ Kv) → F :=
      fun _ k => isEmptyElim k.1.1
    have e : prodDef_5 (T := T) (Q := Q) (J := J) (AuxStruct224 := AuxStruct224) (Kv := Kv) = fun x =>
        prodDef_5 (T := T) (Q := Q × Bool × zmodDef η) (J := Fin 3 × zmodDef η) (AuxStruct224 := Fin η) (Kv := Kv) fun h => r (x h) := by
      funext x; simp [prodDef_5]
    rw [e]
    exact (AuxNs5492.comp r fun k => isEmptyElim k.1.1).mono (Nat.zero_le _) le_rfl (Nat.zero_le _)
  obtain ⟨L, hL, hsg, h_step_36575⟩ := aux_lem_851 hc AuxStruct224 Kv η
  have h1 := of_card_lem_54 (T := T) (Q := Q) (Kv := Kv) (J := J) (J' := aux_sym_8743 η) (AuxStruct224 := AuxStruct224) (h_step_12394 := AuxStruct224) (aux_sym_5952.trans card_eq_lem_205.ge)
    le_rfl
  have h2 := card_prod_of_sum_lem_3 (T := T) (Q := Q) (f := aux_sym_7730 (J := aux_sym_8743 η) (AuxStruct224 := AuxStruct224) (Kv := Kv)) (g := aux_sym_7730) (r := aux_decl_319) hL hsg
    (fun p n => aux_lem_17296 p n) h_step_36575
  have h3 := of_card_lem_54 (T := T) (Q := Q × Bool × zmodDef η) (Kv := Kv) (J := zmodDef η ⊕ F × zmodDef η) (J' := Fin 3 × zmodDef η)
    (AuxStruct224 := Fin η) (h_step_12394 := Fin η) (by simp; omega) le_rfl
  refine ((h1.trans h2).trans h3).mono ?_ le_rfl ?_
  all_goals
    have h_step_30228 : card (aux_decl_471 η Kv) = 2 * 2 ^ (2 * η) * (2 * η + 1 + card Kv) := by
      rw [Fintype.card_prod, card_eq_lem_78]; simp
    have hP : 1 ≤ card Q * 2 ^ (2 * η) := Nat.one_le_iff_ne_zero.2 (by positivity)
    rw [h_step_30228] at *
    generalize 2 ^ (2 * η) = N at *
    generalize card Q = q at *
  · have hK : 1 ≤ (card AuxStruct224 + η + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
    nlinarith [Nat.mul_le_mul hP hK]
  · nlinarith

end
end aux_sym_4249.AuxNs385.AuxNs1120
