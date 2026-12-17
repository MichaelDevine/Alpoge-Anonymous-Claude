module

public import Proofs.Finset.FinsetCardSumDefs2
public import Proofs.Finset.FinsetCardProd5

@[expose] public section

namespace aux_sym_4249.AuxNs385.aux_sym_4546
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aux_sym_209

lemma card_lem_167 {T s : ℕ} {ι B : Type} [Fintype B] {p : (zmodDef T → ι ⊕ B → F) → Prop} {q : (zmodDef T → ι → F) → Prop}
    (h : AuxNs5964 s fun x => aux_sym_294 (p x)) (f : (zmodDef T → ι → F) → zmodDef T → B → F)
    (e : ∀ x b, p (fun g => Sum.elim (x g) (b g)) ↔ b = f x ∧ q x) : AuxNs5964 (card B + s) fun x => aux_sym_294 (q x) :=
  aux_lem_11290 (sum_lem_71 h) le_rfl fun x => (AuxNs385.ZmodFinsetNs5.sum_eq_lem_914 _ (e x)).symm

lemma of_card_lem_22 {T s a : ℕ} {ι κ A : Type} [Fintype A] {f : (zmodDef T → ι → F) → aux_sym_7418} {g : (zmodDef T → κ → F) → aux_sym_7418}
    {P : (zmodDef T → ι → F) → Prop} (U : (zmodDef T → ι → F) → zmodDef T → A → F) (hA : card A ≤ a)
    (hL : auxDef_2463 s 0 fun x : zmodDef T → ι ⊕ A → F =>
      aux_sym_294 (P (fun h i => x h (.inl i)) ∧ (fun h i => x h (.inr i)) = U fun h i => x h (.inl i)))
    (r : (ι ⊕ A → F) → κ → F) (hr : ∀ k, aux_sym_9419 (r · k)) (e : ∀ x, P x → f x = g fun h => r (Sum.elim (x h) (U x h))) :
    AuxNs5492 s 0 a (fun x => aux_sym_294 (P x) * f x) g := by
  refine ⟨A, inferInstance, _, r, hA, hL, fun _ => AuxNs5954.aux_sym_294 _, hr, fun x => ?_⟩
  simp only [Sum.elim_inl, Sum.elim_inr, aux_eq_lem_15625, mul_assoc, ← mul_sum]
  rw [sum_eq_lem_921 (U x) fun u => g fun h => r (Sum.elim (x h) (u h))]
  by_cases h : P x
  · rw [e x h]
  · rw [aux_sym_7818 h, zero_mul, zero_mul]

lemma aux_le_lem_4597 {c d j W a t k T P q n : ℕ} (hq : q ≤ W) (hn : n ≤ c * (j + 1) * P * a) (hT : T ≤ a * (t + 1))
    (a0 : 0 < a) (P0 : 0 < P) :
    q * (1 + n * (2 + t)) + (q * (c * (j + 1) ^ 2 * P * a * (t + k + 1)) +
      d * (j + 1) ^ 4 * W * (n * (2 + t) + T + 1)) ≤
      (d + 1) * (3 * c + 2) * (j + 1) ^ 5 * P * W * a * (t + k + 1) := by
  obtain ⟨u, hu⟩ : ∃ u, u = P * a * (t + k + 1) := ⟨_, rfl⟩
  have u1 : a * (t + 1) ≤ u := by
    rw [hu, mul_assoc]; exact le_trans (by gcongr; omega) (Nat.le_mul_of_pos_left _ P0)
  have u0 : 0 < a * (t + 1) := by positivity
  have h1 : n * (2 + t) ≤ 2 * c * (j + 1) * u :=
    (Nat.mul_le_mul hn (show 2 + t ≤ 2 * (t + k + 1) by omega)).trans_eq (by rw [hu]; ring)
  have h2 : u ≤ (j + 1) * u := Nat.le_mul_of_pos_left _ (by omega)
  have h3 : n * (2 + t) + T + 1 ≤ (2 * c + 2) * ((j + 1) * u) := by linarith
  have aux_sym_2364 : ∀ e ≤ 4, (j + 1) ^ e ≤ (j + 1) ^ 4 := fun e h => Nat.pow_le_pow_right (by omega) h
  have h4 : q * (1 + n * (2 + t)) ≤ W * ((j + 1) ^ 4 * ((2 * c + 2) * ((j + 1) * u))) :=
    Nat.mul_le_mul hq (le_trans (by omega) (h3.trans (Nat.le_mul_of_pos_left _ (by positivity))))
  have h5 : q * (c * (j + 1) ^ 2 * P * a * (t + k + 1)) ≤ W * (c * ((j + 1) ^ 4 * ((j + 1) * u))) :=
    Nat.mul_le_mul hq (le_trans (le_of_eq (by rw [hu]; ring))
      (Nat.mul_le_mul_left c (Nat.mul_le_mul_right ((j + 1) * u) (aux_sym_2364 1 (by omega)))))
  have aux_sym_10106 := Nat.mul_le_mul_left (d * (j + 1) ^ 4 * W) h3
  rw [show (d + 1) * (3 * c + 2) * (j + 1) ^ 5 * P * W * a * (t + k + 1) =
    (d + 1) * (3 * c + 2) * (W * ((j + 1) ^ 4 * ((j + 1) * u))) by rw [hu]; ring]
  have : 0 ≤ d * c * (W * ((j + 1) ^ 4 * ((j + 1) * u))) := Nat.zero_le _
  linarith

lemma aux_decl_615 : ∃ c, ∀ (T W a j k κ : ℕ) (Q J AuxStruct224 Kv : Type) [Fintype Q] [Fintype J] [Fintype AuxStruct224] [Fintype Kv],
    card Q ≤ W → card J ≤ 2 ^ j * a → a ≤ 2 ^ k → 0 < a → κ ≤ j → 2 ^ (T / 2 + 1 + j) ≤ W → W ≤ 2 ^ T →
    T ≤ a * (card AuxStruct224 + card Kv + 1) →
    ∃ (Q₁ J₁ : Type) (_ : Fintype Q₁) (_ : Fintype J₁) (aux_sym_8606 : (zmodDef T × Q × J → F) → Prop)
      (Z : (zmodDef T → Q × J × AuxStruct297 AuxStruct224 Kv → F) → zmodDef T → Q₁ × J₁ × AuxStruct297 AuxStruct224 Kv → F),
      2 ^ κ * card Q₁ ≤ c * (j + 1) ^ 3 * W ∧ card J₁ ≤ c * (j + 1) * 2 ^ κ * a ∧
      (∀ S, wt S ≤ a * W * 2 ^ T → aux_sym_8606 S) ∧
      (∀ x, aux_sym_8606 (fun p => x p.1 (p.2.1, p.2.2, aux_sym_47)) → prodDef_5 (Z x) =
        ∏ g, ∏ q, if AuxNs2220 a κ (wt fun i => x g (q, i, aux_sym_47)) then aux_sym_7730 fun p => x g (q, p) else 1) ∧
      AuxNs5964 (c * (j + 1) ^ 5 * 2 ^ j * W * a * (card AuxStruct224 + card Kv + k + 1))
        fun x : zmodDef T → Q × J × AuxStruct297 AuxStruct224 Kv ⊕ Q₁ × J₁ × AuxStruct297 AuxStruct224 Kv → F =>
          aux_sym_294 (aux_sym_8606 (fun p => x p.1 (.inl (p.2.1, p.2.2, aux_sym_47))) ∧
            (fun g p => x g (.inr p)) = Z fun g p => x g (.inl p)) := by
  obtain ⟨c, H⟩ := card_le_lem_415
  obtain ⟨d, D⟩ := aux_decl_912
  refine ⟨(d + 1) * (3 * c + 2), fun T W a j k κ Q J AuxStruct224 Kv _ _ _ _ hQ aux_sym_5952 hk a0 hκ hW hW' hT => ?_⟩
  obtain ⟨J₁, _, Y, aux_sym_2778, y2, h_step_28263⟩ := H a j k κ J AuxStruct224 Kv aux_sym_5952 hk a0 hκ
  obtain ⟨Q₁, _, AuxStruct77, ν, d1, d2, d3, aux_sym_5663⟩ := D T W j κ Q (J₁ × AuxStruct297 AuxStruct224 Kv) hQ hκ hW hW'
  let fl : (zmodDef T × Q × J → F) → zmodDef T × Q → F := fun S p => aux_sym_294 (AuxNs2220 a κ (wt fun i => S (p.1, p.2, i)))
  let fx : (zmodDef T → Q × J × AuxStruct297 AuxStruct224 Kv → F) → zmodDef T × Q → F := fun x => fl fun p => x p.1 (p.2.1, p.2.2, aux_sym_47)
  refine ⟨Q₁, J₁, inferInstance, inferInstance, fun S => AuxStruct77 (fl S),
    fun x g p => aux_sym_864 (fx x) (ν (fx x)) (fun r => Y (fun s => x r.1 (r.2, s)) p.2) (g, p.1),
    d1.trans (by gcongr; nlinarith), aux_sym_2778.trans (by gcongr; nlinarith), fun S h => d2 _ ?_, fun x h => ?_, ?_⟩
  · rw [mul_assoc] at h ⊢
    exact aux_sym_1738 a0 (by simpa [mul_comm] using hQ) S h
  · rw [prodDef_5, ← Fintype.prod_prod_type', ← Fintype.prod_prod_type']
    refine (prod_eq_lem_43 (d3 _ h) (fun r => Y fun s => x r.1 (r.2, s)) aux_sym_7730 (aux_eq_lem_9141 fun _ => zero_ne_one)).trans
      (prod_congr rfl fun r _ => ?_)
    by_cases q : AuxNs2220 a κ (wt fun i => x r.1 (r.2, i, aux_sym_47))
    · rw [ite_eq_left q, ite_eq_left (aux_eq_lem_2840 q), y2 _ q]
    · rw [ite_eq_right q, ite_eq_right fun o => q (aux_sym_9302.1 o)]
  refine aux_sym_267.mono (card_lem_167 (B := Q × (Unit ⊕ J₁ × AuxStruct297 AuxStruct224 Kv)) (aux_lem_11290 (aux_lem_7235 (aux_sym_267.loc (card_lem_107 fun q : Q =>
    aux_lem_20789 h_step_28263 (Sum.elim (fun s => .inl (.inl (q, s))) fun s => .inr (q, s))))
    (aux_lem_22940 (f := fun x => Sum.elim (fun q => x (.inr (q, .inl ()))) fun p =>
      p.1.elim (fun q => x (.inr (q, .inr p.2))) fun q => x (.inl (.inr (q, p.2)))) aux_sym_5663 ?_)) le_rfl
      fun x => by rw [prod_eq_lem_128, aux_eq_lem_2442])
    (fun x g p => Sum.elim (fun _ => fx (fun g s => x g (.inl s)) (g, p.1)) (Y fun s => x g (.inl (p.1, s))) p.2)
    fun x b => ?_) ?_
  · rintro (q | ⟨q | q, p⟩) <;> exact .aux_sym_353 _
  · simp only [Sum.elim_inl, Sum.elim_inr]
    refine (and_congr_left' ⟨fun h => funext₂ fun g p => congrFun (h g p.1) p.2, fun h g q => h ▸ rfl⟩).trans
      (and_congr_right ?_)
    rintro rfl
    exact and_congr_right' ⟨fun h => funext₂ fun g p => h g p.1 p.2, fun h g q p => congrFun₂ h g (q, p)⟩
  · have e : card (AuxStruct297 AuxStruct224 Kv) = 2 + (card AuxStruct224 + card Kv) := by simp [add_assoc]
    simp only [Fintype.card_prod, e, Fintype.card_sum (α := Unit),           Fintype.card_unit]
    exact aux_le_lem_4597 hQ (aux_sym_2778.trans (by gcongr)) hT a0 (Nat.two_pow_pos      j)

end
end aux_sym_4249.AuxNs385.aux_sym_4546
