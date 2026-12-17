module

public import Proofs.Finset.FinsetCardSumDefs4
public import Proofs.Finset.FinsetCardSum57

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs57
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419)
open Fintype (card)
noncomputable section

lemma card_sum_lem_3 {aux_sym_8743 Λ A AuxStruct196 : Type} [Fintype aux_sym_8743] [Fintype A] [Fintype AuxStruct196] {sd : Λ → Bool} (G : (Λ → F) → A → aux_sym_7418)
    (nm : (Λ → F) → A → AuxStruct196 → F) (b : (AuxStruct196 → F) → ℝ)
    (hb : ∀ ν, AuxNs200 sd (b ν) fun z => ∑ a, aux_sym_294 (nm z a = ν) * G z a) (P : (aux_sym_8743 → Λ → F) → (aux_sym_8743 → A) → Prop)
    (hP : ∀ z a z' a', (∀ t, nm (z t) (a t) = nm (z' t) (a' t)) → P z a → P z' a') {B : ℝ}
    (hB : ∀ z a, P z a → (∀ t, G (z t) (a t) ≠ 0) → ∑ t, b (nm (z t) (a t)) ≤ B) :
    AuxNs200 (fun p : aux_sym_8743 × Λ => sd p.2) (B + (card aux_sym_8743 * card AuxStruct196 : ℕ)) fun z =>
      ∑ a : aux_sym_8743 → A, aux_sym_294 (P (fun t l => z (t, l)) a) * ∏ t, G (fun l => z (t, l)) (a t) := by
  let aux_sym_8471 : (aux_sym_8743 → AuxStruct196 → F) → Prop := fun ν =>
    ∃ z a, (∀ t, nm (z t) (a t) = ν t) ∧ P z a ∧ ∀ t, G (z t) (a t) ≠ 0
  have one : ∀ ν, AuxNs200 (fun p : aux_sym_8743 × Λ => sd p.2) B fun z => aux_sym_294 (aux_sym_8471 ν) *
      ∏ t, ∑ a, aux_sym_294 (nm (fun l => z (t, l)) a = ν t) * G (fun l => z (t, l)) a := fun ν => by
    by_cases hν : aux_sym_8471 ν
    · obtain ⟨z, a, e, p, g⟩ := id hν
      refine ((AuxNs200.aux_decl_100 fun t => (hb (ν t)).aux_sym_9758 (t, ·) fun _ => rfl).mono ?_).congr fun _ => by
        rw [aux_eq_lem_2840 hν, one_mul]
      simpa only [e] using hB z a p g
    · exact AuxNs200.aux_sym_256.congr fun _ => by rw [aux_sym_7818 hν, zero_mul]
  refine (AuxNs200.aux_sym_10853 (by simp [← pow_mul, mul_comm]) one).congr fun z => ?_
  simp only [← sum_prod_eq_lem_34, mul_sum, prod_mul_distrib, prod_eq_lem_128, ← funext_iff]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp only [mul_left_comm (aux_sym_294 (aux_sym_8471 _)), sum_eq_lem_914]
  by_cases g : ∀ t, G (fun l => z (t, l)) (a t) ≠ 0
  · exact congrArg (· * _)
      (aux_eq_lem_4920 ⟨fun p => ⟨_, _, fun _ => rfl, p, g⟩, fun ⟨z', a', e, p, _⟩ => hP _ _ _ _ e p⟩)
  · obtain ⟨t, ht⟩ := not_forall.1 g
    rw [prod_eq_zero (mem_univ t) (not_not.1 ht), mul_zero, mul_zero]

variable {T : ℕ} {Q Λ S : Type}

def aux_sym_240 (q : Q) : Λ ⊕ Bool × S → Q × Λ ⊕ Bool × Q × S := Sum.map (q, ·) fun p => (p.1, q, p.2)
def aux_decl_319 (x : zmodDef T → Q × Λ ⊕ Bool × Q × S → F) (t : zmodDef T × Q) : Λ ⊕ Bool × S → F := fun v => x t.1 (aux_sym_240 t.2 v)

lemma card_lem_30 [Fintype Q] [Fintype S] {Δ : ℕ} {B : ℝ} {Φ : ((zmodDef T × Q) × (Λ ⊕ Bool × S) → F) → aux_sym_7418} (c : Bool)
    (H : AuxNs200 (fun p => Sum.elim (fun _ => false) (fun q : Bool × S => q.1 == c) p.2) B Φ)
    (hB : B ≤ (card (Q × S) * 2 ^ T : ℕ) - Δ) :
    AuxNs3503 (card (zmodDef T → Q × S → F) / 2 ^ Δ) (fun (q : (zmodDef T → Q × Λ → F) × (zmodDef T → Q × S → F)) b =>
      Φ fun p => aux_decl_319 (aux_decl_351 q.1 (cond c q.2 b) (cond c b q.2)) p.1 p.2) := by
  refine ((AuxNs3503.comp H (fun q p => aux_decl_319 (aux_decl_351 q.1 q.2 q.2) p.1 p.2) fun b p => aux_decl_319 (aux_decl_351 0 b b) p.1 p.2).mono
    ?_).congr fun q b => congrArg Φ (funext fun p => ?_)
  · refine (Real.rpow_le_rpow_of_exponent_le one_le_two hB).trans_eq ?_
    rw [Real.rpow_sub two_pos, Real.rpow_natCast, Real.rpow_natCast, card_eq_lem_186, card_eq_lem_186]
    simp [pow_mul]
  · rcases p with ⟨t, l | ⟨_ | _, s⟩⟩ <;> cases c <;> rfl

lemma sum_prod_of_card_lem_3 [Fintype Q] [Fintype Λ] [Fintype S] {A AuxStruct196 : Type} [Fintype A] [Fintype AuxStruct196] {aux_sym_2504 : Frame}
    {h i c m m' : ℕ} (hF : aux_sym_2504.Flat i (i + 1) h) (G : (Λ ⊕ Bool × S → F) → A → aux_sym_7418)
    (nm : (Λ ⊕ Bool × S → F) → A → AuxStruct196 → F) (b : (AuxStruct196 → F) → Bool → ℝ)
    (hG : ∀ z a, AuxNs6840 0 i (G z a) ∧ aux_sym_2804 aux_sym_2504.D (G z a) ≤ 2 ^ m) (hA : card A ≤ 2 ^ m')
    (hc : c + card (zmodDef T × Q) * (m' + m) ≤ h)
    (hb : ∀ ν c, AuxNs200 (Sum.elim (fun _ => false) fun q : Bool × S => q.1 == c) (b ν c)
      fun z => ∑ a, aux_sym_294 (nm z a = ν) * G z a)
    (aux_sym_5701 AuxStruct77 : (zmodDef T × Q → Λ ⊕ Bool × S → F) → (zmodDef T × Q → A) → Prop)
    (hP : ∀ z a z' a', (∀ t, nm (z t) (a t) = nm (z' t) (a' t)) → (aux_sym_5701 z a → aux_sym_5701 z' a') ∧ (AuxStruct77 z' a' → AuxStruct77 z a))
    (hB : ∀ z a, aux_sym_5701 z a → ¬ AuxStruct77 z a → (∀ t, G (z t) (a t) ≠ 0) →
      ∑ t, (b (nm (z t) (a t)) false + b (nm (z t) (a t)) true) ≤
        2 * ((card (Q × S) * 2 ^ T : ℕ) - aux_sym_2504.Δ - (card (zmodDef T × Q) * card AuxStruct196 : ℕ))) :
    aux_sym_4500 aux_sym_2504 h i 1 c
      (fun z a a' => ∑ y, aux_sym_294 (aux_sym_5701 (aux_decl_319 (aux_decl_351 z a a')) y) * ∏ t, G (aux_decl_319 (aux_decl_351 z a a') t) (y t))
      fun z a a' => ∑ y, aux_sym_294 (aux_sym_5701 (aux_decl_319 (aux_decl_351 z a a')) y ∧ AuxStruct77 (aux_decl_319 (aux_decl_351 z a a')) y) *
        ∏ t, G (aux_decl_319 (aux_decl_351 z a a') t) (y t) := by
  let sd : (zmodDef T × Q → Λ ⊕ Bool × S → F) → (zmodDef T × Q → A) → Bool := fun z a =>
    decide (∑ t, b (nm (z t) (a t)) true ≤ ∑ t, b (nm (z t) (a t)) false)
  let P := fun c z a => aux_sym_5701 z a ∧ ¬ AuxStruct77 z a ∧ sd z a = c
  have cut := fun c => card_lem_30 (Δ := aux_sym_2504.Δ) c (card_sum_lem_3 G nm (b · c) (hb · c) (P c)
    (B := (card (Q × S) * 2 ^ T : ℕ) - aux_sym_2504.Δ - (card (zmodDef T × Q) * card AuxStruct196 : ℕ))
    (fun z a z' a' e p => ⟨(hP _ _ _ _ e).1 p.1, mt (hP _ _ _ _ e).2 p.2.1, by simpa only [sd, e] using p.2.2⟩)
    fun z a p g => by
      have := hB z a p.1 p.2.1 g
      have e := p.2.2
      rw [sum_add_distrib] at this
      cases c <;> simp only [sd, decide_eq_true_eq, decide_eq_false_iff_not, not_le] at e <;> linarith)
    (by linarith)
  have aux_sym_2 : ∀ (R : (zmodDef T × Q → A) → Prop) (z : zmodDef T × Q → _), AuxNs6840 0 i (∑ y, aux_sym_294 (R y) * ∏ t, G (z t) (y t)) :=
    fun R z => AuxNs6840.aux_sym_39 fun _ _ => (AuxNs5954.aux_sym_294 _).aux_sym_2.mul (AuxNs6840.aux_decl_100 fun _ _ => (hG _ _).1)
  have aux_sym_10648 : ∀ (R : (zmodDef T × Q → A) → Prop) (z : zmodDef T × Q → _),
      aux_sym_2804 aux_sym_2504.D (∑ y, aux_sym_294 (R y) * ∏ t, G (z t) (y t)) ≤ 2 ^ (card (zmodDef T × Q) * (m' + m)) := fun R z => by
    refine (sum_le_of_finset_lem_74 _ _).trans ((sum_le_card_nsmul _ _ ((2 ^ m) ^ card (zmodDef T × Q)) fun y _ => ?_).trans ?_)
    · refine aux_le_lem_1846.trans ((mul_le_of_le_one_left (aux_sym_6881 _ _) (aux_le_lem_3759 _)).trans ?_)
      refine (prod_le_of_finset_lem_17 _ _).trans ((prod_le_prod₀ (fun _ _ => aux_sym_6881 _ _) fun _ _ => (hG _ _).2).trans_eq ?_)
      rw [prod_const, card_univ]
    · rw [card_univ, card_eq_lem_186, nsmul_eq_mul, mul_comm _ (m' + m), pow_mul, pow_add, mul_pow]
      gcongr
      exact_mod_cast Nat.pow_le_pow_left hA _
  refine aux_sym_4500.drop (aux_sym_4818 := fun z a a' => ∑ y, aux_sym_294 (P false (aux_decl_319 (aux_decl_351 z a a')) y) * ∏ t, G (aux_decl_319 (aux_decl_351 z a a') t) (y t))
    (aux_sym_10287 := fun z a a' => ∑ y, aux_sym_294 (P true (aux_decl_319 (aux_decl_351 z a a')) y) * ∏ t, G (aux_decl_319 (aux_decl_351 z a a') t) (y t)) hF
    (fun z a a' => ?_) (fun _ _ _ => ⟨aux_sym_2 _ _, aux_sym_2 _ _, aux_sym_2 _ _⟩) (fun _ _ _ => ⟨aux_sym_10648 _ _, aux_sym_10648 _ _⟩) hc (cut false).swap
    (cut true)
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [← add_mul, ← add_mul]
  generalize aux_decl_319 (aux_decl_351 z a a') = x
  by_cases h1 : aux_sym_5701 x y <;> by_cases h2 : AuxStruct77 x y <;> cases h3 : sd x y <;> simp [P, h1, h2, h3]

end
end aux_sym_4249.AuxNs385.AuxNs57
