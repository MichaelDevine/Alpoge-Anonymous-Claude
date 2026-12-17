module

public import Proofs.Finset.FinsetCardOption22
public import Proofs.Finset.FinsetCardSumEq6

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
lemma card_eq_lem_205 : card (aux_sym_8743 η) = 2 ^ (2 * η) := by simp [two_mul, pow_add]
lemma card_eq_lem_78 : card (aux_sym_9112 η) = 2 * 2 ^ (2 * η) := by
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_fun, Fintype.card_fin, two_mul η, pow_add]
  ring
def aux_sym_2944 (c : aux_sym_8743 η → Bool ⊕ AuxStruct224 → F) (m : aux_sym_8743 η → zmodDef η) (i : aux_sym_8743 η) : aux_sym_9112 η := (i.1, aux_sym_957 c i, m i)
def aux_sym_6388 (c : aux_sym_8743 η → Bool ⊕ AuxStruct224 → F) (m : aux_sym_8743 η → zmodDef η) : aux_sym_9112 η → Option (Bool × Fin η) → F :=
  aux_sym_192 (AuxStruct247 c) (aux_sym_2944 c m) fun i => optionDef_79 (aux_decl_685 i.2 (lead c Prod.fst i))

lemma aux_lem_23902 {c : aux_sym_8743 η → Bool ⊕ AuxStruct224 → F} {m : aux_sym_8743 η → zmodDef η} (h : AuxNs5963 c Prod.fst m) (i j : aux_sym_8743 η) (a : AuxStruct247 c i)
    (b : AuxStruct247 c j) (e : aux_sym_2944 c m i = aux_sym_2944 c m j) : i = j :=
  h i j a b (congrArg (·.1) e) (congrArg (·.2.1) e) (congrArg (·.2.2) e)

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
  have fl : ∀ s, aux_sym_6388 c m s none = 1 ↔ ∃ i, AuxStruct247 c i ∧ aux_sym_2944 c m i = s := aux_iff_lem_124 (r := none) fun _ => rfl
  have aux_sym_2072 : ∀ i, AuxStruct247 c i → aux_sym_6388 c m (aux_sym_2944 c m i) = optionDef_79 (aux_decl_685 i.2 (lead c Prod.fst i)) := fun i a =>
    aux_lem_6367 (aux_lem_23902 hn) a
  rw [aux_iff_lem_1658 h m Prod.fst Prod.fst, aux_iff_lem_2062 (ac := AuxStruct247 c) Prod.fst Prod.snd fun i => (aux_sym_957 c i, m i),
    aux_lem_25298 (aux_lem_23902 hn)]
  · simp only [ne_eq, fl]
    constructor
    · rintro ⟨z, e1, e2⟩
      exact ⟨⟨fun i a => (e2 i a).symm, z⟩, fun i a => (e2 i a).trans ((e1 i a).trans (e2 _ (aux_lem_5897 h a)).symm)⟩
    · rintro ⟨⟨e2, z⟩, e1⟩
      exact ⟨z, fun i a => (e2 i a).trans ((e1 i a).trans (e2 _ (aux_lem_5897 h a)).symm), fun i a => (e2 i a).symm⟩
  · exact fun g n => ⟨fun a => ⟨(g, n), a, rfl, rfl⟩, by rintro ⟨i, a, rfl, rfl⟩; exact a⟩
  · exact fun g n => (fl _).trans (by simp only [aux_sym_2944, Prod.ext_iff])
  · exact fun i a => funext fun t => congrFun (aux_sym_2072 i a) (some (false, t))
  · exact fun i j _ _ e e' => Prod.ext e e'
  · exact fun g n => (fl _).trans (exists_congr fun i => by simp only [aux_sym_2944, Prod.ext_iff]; tauto)
  · exact hm
  · exact fun i a => funext fun t => congrFun (aux_sym_2072 i a) (some (true, t))
  · exact fun i j a b e r g => hn i j a b g r e

variable [Fintype AuxStruct224] [Fintype Kv]

lemma card_option_eq_lem_3 (hc : cardDef_48) (AuxStruct224 : Type) [Fintype AuxStruct224] (η : ℕ) : ∃ col : (aux_sym_8743 η → Bool ⊕ AuxStruct224 → F) → aux_sym_8743 η → zmodDef η,
    (∀ c, aux_sym_1152 c → (∀ i, AuxStruct247 c i → col c (aux_decl_364 c i) = col c i) ∧ AuxNs5963 c Prod.fst (col c)) ∧
    ∀ (ι : Type) (c : (ι → F) → aux_sym_8743 η → Bool ⊕ AuxStruct224 → F) (o : (ι → F) → aux_sym_9112 η → Option (Bool × Fin η) → F),
      (∀ j t, aux_sym_9419 (c · j t)) → (∀ s t, aux_sym_9419 (o · s t)) →
      aux_sym_5976 (3 * 10 ^ 14 * 2 ^ (2 * η) * (card AuxStruct224 + η + 1) ^ 5) fun x => aux_sym_294 (o x = aux_sym_6388 (c x) (col (c x)) ∧ aux_sym_1152 (c x)) := by
  have aux_sym_5952 : card (aux_sym_8743 η) = 2 ^ (2 * η) := card_eq_lem_205
  obtain ⟨col, h1, h2⟩ := card_eq_lem_93 hc (aux_sym_8743 η) AuxStruct224 (Fin η) (σ := 2 * η) (η := η) aux_sym_5952.le (by omega)
  have h3 := fun c (h : aux_sym_1152 c) => (h2 c Prod.fst h).2 Prod.snd fun i j _ _ e _ e' => Prod.ext e e'
  refine ⟨fun c => col c Prod.fst, fun c h => ⟨(h2 c _ h).1, h3 c h⟩, fun ι c o lc lo => ?_⟩
  have : Nonempty ι := ⟨(lo (0, 0, 0) none).choose⟩
  have lb : ∀ b j t, aux_sym_9419 fun x : ι ⊕ Bool × aux_sym_8743 η × Fin η → F => x (.inr (b, j, t)) := fun _ _ _ => .aux_sym_353 _
  have h_step_23899 : ∀ j t, aux_sym_9419 fun x : ι ⊕ Bool × aux_sym_8743 η × Fin η → F => c (fun i => x (.inl i)) j t :=
    fun j t => (lc j t).aux_sym_9758 Sum.inl
  have hM : 3 * 2 ^ (2 * η) ≤ 2 ^ (2 * η + 2) := by rw [pow_add]; omega
  refine aux_lem_18852 (card_lem_40 (aux_lem_26413 (aux_lem_26413 (h1 _ _ (fun _ => Prod.fst) _ h_step_23899 (fun _ _ => .const _) (lb false))
    (of_card_lem_88 (M := 3 * 2 ^ (2 * η)) (b := 9 * (card AuxStruct224 + η + 1)) (aux_sym_5829 := fun _ => Prod.fst) h_step_23899 (fun _ _ => .const _)
      (lb true) (card_eq_lem_205.le.trans (by omega)) hM (by simp; omega)))
    (of_card_option_lem_2 (M := 3 * 2 ^ (2 * η)) (b := 9 * (card AuxStruct224 + η + 1))
      (ν := fun x => aux_sym_2944 (c fun i => x (.inl i)) fun j t => x (.inr (false, j, t)))
      (val := fun x i => aux_decl_685 i.2 fun t => x (.inr (true, i, t))) auxDef_11574 (fun j => h_step_23899 j (.inl true))
      (fun j => aux_lem_31268 (fun _ => .const _) (h_step_23899 j _) (lb false j)) (fun j => aux_lem_18718 (fun _ => .const _) (lb true j))
      (fun s t => (lo s t).aux_sym_9758 Sum.inl) ((congrArg₂ (· + ·) card_eq_lem_205 card_eq_lem_78).le.trans (by omega)) hM (by simp; omega)))
    (fun x p => cond p.1 (lead (c x) Prod.fst p.2.1 p.2.2) (col (c x) Prod.fst p.2.1 p.2.2)) fun x b => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr, aux_iff_lem_292]
    constructor
    · rintro ⟨⟨e1, e2, h⟩, aux_sym_7858⟩
      rw [e1, iff_of_option_lem aux_injective_lem_172 (aux_lem_23902 (h3 _ h))] at aux_sym_7858
      refine ⟨funext ?_, ?_, h⟩
      · rintro ⟨_ | _, j, t⟩
        exacts [congrFun₂ e1 j t, congrFun₂ e2 j t]
      · simpa only [aux_sym_6388, ← e2] using aux_sym_7858
    · rintro ⟨rfl, e, h⟩
      exact ⟨⟨rfl, rfl, h⟩, (iff_of_option_lem aux_injective_lem_172 (aux_lem_23902 (h3 _ h))).2 e⟩
  · simp only [Fintype.card_prod (Bool), Fintype.card_prod (aux_sym_8743 η), aux_sym_5952, Fintype.card_bool, Fintype.card_fin]
    have a1 : (card AuxStruct224 + η + 2 * η + 1) ^ 5 ≤ (3 * (card AuxStruct224 + η + 1)) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have a2 : (card AuxStruct224 + η + 1) ^ 3 ≤ (card AuxStruct224 + η + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    have a3 : η ≤ (card AuxStruct224 + η + 1) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by omega) _)
    rw [mul_pow] at a1
    rw [mul_pow]
    generalize (card AuxStruct224 + η + 1) ^ 5 = y, (card AuxStruct224 + η + 1) ^ 3 = z, (card AuxStruct224 + η + 2 * η + 1) ^ 5 = w,
      2 ^ (2 * η) = n at *
    nlinarith [Nat.mul_le_mul_left n a1, Nat.mul_le_mul_left n a2, Nat.mul_le_mul_left n a3]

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
  have : Nonempty (aux_sym_8743 η × ((Bool ⊕ AuxStruct224) ⊕ Kv) ⊕ aux_decl_471 η Kv) := ⟨.inr ((0, 0, 0), .inl none)⟩
  rcases p with ⟨_ | _, a⟩ <;> refine aux_sym_2430 ?_ ?_ ?_ ?_ n <;> rintro (j | j) <;> intros <;>
    first | exact .aux_sym_353 _ | exact .const _

lemma aux_lem_851 (hc : cardDef_48) (AuxStruct224 Kv : Type) [Fintype AuxStruct224] [Fintype Kv] (η : ℕ) :
    ∃ L : (aux_sym_8743 η × ((Bool ⊕ AuxStruct224) ⊕ Kv) ⊕ aux_decl_471 η Kv → F) → aux_sym_7418,
      aux_sym_5976 (3 * 10 ^ 14 * 2 ^ (2 * η) * (card AuxStruct224 + η + 1) ^ 5 + 2 * 2 ^ (2 * η) * card Kv) L ∧ (∀ x, AuxNs5954 (L x)) ∧
      ∀ x, aux_sym_7730 x = ∑ a, L (Sum.elim x a) * ∏ p, aux_sym_7730 (aux_decl_319 (Sum.elim x a) p) := by
  obtain ⟨col, h1, h2⟩ := card_option_eq_lem_3 hc AuxStruct224 η
  refine ⟨_, aux_lem_18852 (aux_lem_26413 (h2 _ (fun x j t => x (.inl (j, .inl t))) (fun x s t => x (.inr (s, .inl t)))
    (fun _ _ => .aux_sym_353 _) fun _ _ => .aux_sym_353 _) (card_lem_107 fun s : aux_sym_9112 η => card_lem_107 fun k : Kv => aux_sym_8141
      (.aux_sym_353 (.inr (s, .inl none))) (.aux_sym_353 (.inr (s, .inr k))) (.aux_sym_353 (.inr (s, .inr k))) fun a b _ => a ≠ 1 → b = 0))
    (by rw [card_eq_lem_78, mul_one]), fun x => AuxNs5954.aux_sym_294 _, fun x => ?_⟩
  simp only [Fintype.prod_prod_type, Fintype.prod_bool, aux_decl_319, Bool.cond_true, Bool.cond_false, aux_eq_lem_14481, prod_eq_lem_128,
    aux_eq_lem_2442, aux_eq_lem_14350 x, Sum.elim_inl, Sum.elim_inr]
  generalize hc : (fun j t => x (j, .inl t)) = c
  simp only [congrFun₂ hc]
  let v : aux_sym_8743 η → Kv → F := fun i k => x (i, .inr k)
  refine (ZmodFinsetNs5.sum_eq_lem_914 (fun p => p.2.elim (aux_sym_6388 c (col c) p.1) (aux_sym_192 (AuxStruct247 c) (aux_sym_2944 c (col c)) v p.1)) fun a => ?_).symm
  have key := fun h : aux_sym_1152 c => aux_iff_lem_732 h (h1 c h).1 (h1 c h).2 v fun s k => a (s, .inr k)
  constructor
  · rintro ⟨⟨⟨e, h⟩, z⟩, H⟩
    simp only [congrFun₂ e] at z H
    obtain ⟨e1, e2⟩ := (key h).1 ⟨fun s n => funext fun k => z s k n, H⟩
    refine ⟨funext ?_, h, e2⟩
    rintro ⟨s, t | k⟩
    exacts [congrFun₂ e s t, congrFun₂ e1 s k]
  · rintro ⟨rfl, h, e2⟩
    obtain ⟨z, H⟩ := (key h).2 ⟨rfl, e2⟩
    exact ⟨⟨⟨rfl, h⟩, fun s k n => congrFun (z s n) k⟩, H⟩

theorem card_lem_106 (hc : cardDef_48) (T η : ℕ) (Q J AuxStruct224 Kv : Type) [Fintype Q] [Fintype J] [Fintype AuxStruct224] [Fintype Kv]
    (aux_sym_5952 : card J ≤ 2 ^ (2 * η)) :
    AuxNs5492 (10 ^ 15 * card Q * 2 ^ (2 * η) * (card Kv + (card AuxStruct224 + η + 1) ^ 5)) 0
      (20 * card Q * 2 ^ (2 * η) * (card Kv + card AuxStruct224 + η + 1)) (prodDef_5 (T := T) (Q := Q) (J := J) (AuxStruct224 := AuxStruct224) (Kv := Kv))
      (prodDef_5 (Q := Q × Bool × zmodDef η) (J := Fin 3 × zmodDef η) (AuxStruct224 := Fin η) (Kv := Kv)) := by
  rcases isEmpty_or_nonempty Q with _ | _
  · exact ⟨Empty, inferInstance, _, fun _ p => isEmptyElim p.1.1, by simp, aux_sym_4497.aux_decl_367 aux_lem_2250,
      fun x => AuxNs5954.aux_decl_100 fun _ => AuxNs5954.aux_sym_62, fun p => isEmptyElim p.1.1, fun x => by simp [prodDef_5]⟩
  obtain ⟨L, l1, aux_sym_1247, aux_sym_2187⟩ := aux_lem_851 hc AuxStruct224 Kv η
  have H := ((of_card_lem_54 (T := T) (Q := Q) (Kv := Kv) (aux_sym_5952.trans card_eq_lem_205.ge) (le_refl (card AuxStruct224))).trans
    (card_prod_of_sum_lem_3 aux_decl_319 l1 aux_sym_1247 aux_lem_17296 aux_sym_2187)).trans
    (of_card_lem_54 (Q := Q × Bool × zmodDef η) (J' := Fin 3 × zmodDef η) (h_step_12394 := Fin η) (by simp; omega) le_rfl)
  have hq : 1 ≤ card Q := Fintype.card_pos
  have hn : 1 ≤ 2 ^ (2 * η) := Nat.one_le_two_pow
  have hy : 1 ≤ (card AuxStruct224 + η + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
  refine H.mono ?_ le_rfl ?_
  · generalize (card AuxStruct224 + η + 1) ^ 5 = y, 2 ^ (2 * η) = n, card Q = q, card Kv = v at *
    nlinarith [Nat.mul_le_mul (Nat.mul_le_mul hq hn) hy, Nat.zero_le (q * n * v)]
  · rw [Fintype.card_prod, card_eq_lem_78]
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    generalize 2 ^ (2 * η) = n, card Q = q, card Kv = v, card AuxStruct224 = τ at *
    nlinarith [Nat.mul_le_mul hq hn, Nat.zero_le (q * n * v), Nat.zero_le (q * n * τ), Nat.zero_le (q * n * η)]

end
end aux_sym_4249.AuxNs385.AuxNs1120
