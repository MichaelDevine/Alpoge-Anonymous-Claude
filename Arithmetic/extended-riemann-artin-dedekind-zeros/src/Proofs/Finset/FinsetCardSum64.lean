module
public import Proofs.Finset.FinsetCardSumDefs4
public import Proofs.Finset.FinsetCardProd10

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
  aux_lem_11290 (sum_lem_71 h) le_rfl fun x => (ZmodFinsetNs5.sum_eq_lem_914 (f x) (e x)).symm

lemma of_card_lem_22 {T s a : ℕ} {ι κ A : Type} [Fintype A] {f : (zmodDef T → ι → F) → aux_sym_7418} {g : (zmodDef T → κ → F) → aux_sym_7418}
    {P : (zmodDef T → ι → F) → Prop} (U : (zmodDef T → ι → F) → zmodDef T → A → F) (hA : card A ≤ a)
    (hL : auxDef_2463 s 0 fun x : zmodDef T → ι ⊕ A → F =>
      aux_sym_294 (P (fun h i => x h (.inl i)) ∧ (fun h i => x h (.inr i)) = U fun h i => x h (.inl i)))
    (r : (ι ⊕ A → F) → κ → F) (hr : ∀ k, aux_sym_9419 (r · k)) (e : ∀ x, P x → f x = g fun h => r (Sum.elim (x h) (U x h))) :
    AuxNs5492 s 0 a (fun x => aux_sym_294 (P x) * f x) g := by
  refine ⟨A, inferInstance, _, r, hA, hL, fun x => AuxNs5954.aux_sym_294 _, hr, fun x => ?_⟩
  show aux_sym_294 (P x) * f x = ∑ u, aux_sym_294 (P x ∧ u = U x) * g fun h => r (Sum.elim (x h) (u h))
  by_cases hP : P x
  · simp only [hP, true_and, sum_eq_lem_921]
    simp [aux_sym_294, e x hP]
  · simp [hP, aux_sym_294]

lemma aux_le_lem_4597 {c d j W a t k T P q n : ℕ} (hq : q ≤ W) (hn : n ≤ c * (j + 1) * P * a) (hT : T ≤ a * (t + 1))
    (a0 : 0 < a) (P0 : 0 < P) :
    q * (1 + n * (2 + t)) + (q * (c * (j + 1) ^ 2 * P * a * (t + k + 1)) +
      d * (j + 1) ^ 4 * W * (n * (2 + t) + T + 1)) ≤
      (d + 1) * (3 * c + 2) * (j + 1) ^ 5 * P * W * a * (t + k + 1) := by
  set L := j + 1 with hL
  set u := P * a * (t + k + 1) with hu
  have L1 : 1 ≤ L := by omega
  have u1 : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hn' : n * (2 + t) ≤ 2 * c * L * u := by
    calc n * (2 + t) ≤ c * L * P * a * (2 * (t + k + 1)) := Nat.mul_le_mul hn (by omega)
      _ = 2 * c * L * u := by rw [hu]; ring
  have hT' : T ≤ L * u := by
    calc T ≤ a * (t + 1) := hT
      _ ≤ 1 * (P * a * (t + k + 1)) := by
        rw [one_mul, mul_assoc]; exact Nat.le_mul_of_pos_left _ P0 |>.trans' (Nat.mul_le_mul_left _ (by omega))
      _ ≤ L * u := Nat.mul_le_mul_right _ L1
  have hs : n * (2 + t) + T + 1 ≤ (2 * c + 2) * L * u := by nlinarith
  have aux_sym_3740 : L ≤ L ^ 5 := Nat.le_self_pow (by norm_num) _
  have L2 : L ^ 2 ≤ L ^ 5 := Nat.pow_le_pow_right L1 (by norm_num)
  have e1 : q * (1 + n * (2 + t)) ≤ W * ((1 + 2 * c) * L ^ 5 * u) := by
    apply Nat.mul_le_mul hq
    nlinarith [Nat.mul_le_mul_left (2 * c) (Nat.mul_le_mul aux_sym_3740 (le_refl u))]
  have e2 : q * (c * L ^ 2 * P * a * (t + k + 1)) ≤ W * (c * L ^ 5 * u) := by
    apply Nat.mul_le_mul hq
    rw [hu]; have := Nat.mul_le_mul_left c L2
    calc c * L ^ 2 * P * a * (t + k + 1) = c * L ^ 2 * (P * a * (t + k + 1)) := by ring
      _ ≤ c * L ^ 5 * (P * a * (t + k + 1)) := Nat.mul_le_mul_right _ this
  have aux_sym_7858 : d * L ^ 4 * W * (n * (2 + t) + T + 1) ≤ W * (d * (2 * c + 2) * L ^ 5 * u) := by
    calc d * L ^ 4 * W * (n * (2 + t) + T + 1) ≤ d * L ^ 4 * W * ((2 * c + 2) * L * u) := Nat.mul_le_mul_left _ hs
      _ = W * (d * (2 * c + 2) * L ^ 5 * u) := by ring
  calc _ ≤ W * ((1 + 2 * c) * L ^ 5 * u) + (W * (c * L ^ 5 * u) + W * (d * (2 * c + 2) * L ^ 5 * u)) :=
        Nat.add_le_add e1 (Nat.add_le_add e2 aux_sym_7858)
    _ = ((1 + 3 * c) + d * (2 * c + 2)) * (L ^ 5 * W * u) := by ring
    _ ≤ (d + 1) * (3 * c + 2) * (L ^ 5 * W * u) := Nat.mul_le_mul_right _ (by nlinarith)
    _ = _ := by rw [hu]; ring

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
  obtain ⟨c, hc⟩ := card_le_lem_415
  obtain ⟨d, hd⟩ := aux_decl_912
  refine ⟨(d + 1) * (3 * c + 2), fun T W a j k κ Q J AuxStruct224 Kv _ _ _ _ hQ aux_sym_5952 hak a0 hκ aux_sym_6200 aux_sym_4620 hT => ?_⟩
  obtain ⟨J₁, _, Y, aux_sym_2778, y2, h_step_28263⟩ := hc a j k κ J AuxStruct224 Kv aux_sym_5952 hak a0 hκ
  obtain ⟨Q₁, _, AuxStruct77, ν, d1, d2, d3, aux_sym_5663⟩ := hd T W j κ Q (J₁ × AuxStruct297 AuxStruct224 Kv) hQ hκ aux_sym_6200 aux_sym_4620
  have cd : c ≤ (d + 1) * (3 * c + 2) := by nlinarith
  have aux_sym_4684 : d ≤ (d + 1) * (3 * c + 2) := by nlinarith
  let fl : (zmodDef T → Q × J × AuxStruct297 AuxStruct224 Kv → F) → zmodDef T × Q → F :=
    fun x p => aux_sym_294 (AuxNs2220 a κ (wt fun i => x p.1 (p.2, i, aux_sym_47)))
  let Z : (zmodDef T → Q × J × AuxStruct297 AuxStruct224 Kv → F) → zmodDef T → Q₁ × J₁ × AuxStruct297 AuxStruct224 Kv → F :=
    fun x g p => aux_sym_864 (fl x) (ν (fl x)) (fun r => Y (fun i => x r.1 (r.2, i)) p.2) (g, p.1)
  refine ⟨Q₁, J₁, inferInstance, inferInstance,
    fun S => AuxStruct77 fun p => aux_sym_294 (AuxNs2220 a κ (wt fun i => S (p.1, p.2, i))), Z, ?_, ?_, ?_, ?_, ?_⟩
  · exact d1.trans (Nat.mul_le_mul_right W (Nat.mul_le_mul_right _ aux_sym_4684))
  · exact aux_sym_2778.trans (Nat.mul_le_mul_right a (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ cd)))
  · intro S hS
    apply d2
    have hb : Fintype.card (zmodDef T) = 2 ^ T := by simp
    have hN : Fintype.card (zmodDef T) * Fintype.card Q ≤ W * 2 ^ T := by
      rw [hb, Nat.mul_comm W]; exact Nat.mul_le_mul_left _ hQ
    have := aux_sym_1738 (κ := κ) a0 hN S (by rw [← Nat.mul_assoc]; exact hS)
    rwa [← Nat.mul_assoc] at this
  · intro x hG
    have hinj := d3 (fl x) hG
    have h0 : aux_sym_7730 (0 : J₁ × AuxStruct297 AuxStruct224 Kv → F) = 1 := aux_eq_lem_9141 fun i => by simp
    have key := prod_eq_lem_43 (P := zmodDef T × Q₁) hinj (fun r => Y fun i => x r.1 (r.2, i)) aux_sym_7730 h0
    rw [Fintype.prod_prod_type, Fintype.prod_prod_type] at key
    refine key.trans (Finset.prod_congr rfl fun g _ => Finset.prod_congr rfl fun q _ => ?_)
    by_cases hc' : AuxNs2220 a κ (wt fun i => x g (q, i, aux_sym_47))
    · simp [fl, aux_sym_294, hc', y2 (fun p => x g (q, p)) hc']
    · simp [fl, aux_sym_294, hc']
  ·
    let aux_sym_1009 : Q ⊕ (Q ⊕ Q₁) × (J₁ × AuxStruct297 AuxStruct224 Kv) →
        (Q × J × AuxStruct297 AuxStruct224 Kv ⊕ Q₁ × J₁ × AuxStruct297 AuxStruct224 Kv) ⊕ Q × (Unit ⊕ J₁ × AuxStruct297 AuxStruct224 Kv) :=
      Sum.elim (fun q => .inr (q, .inl ()))
        (fun p => Sum.elim (fun q => .inr (q, .inr p.2)) (fun q' => .inl (.inr (q', p.2))) p.1)
    have hA : AuxNs5964 (Fintype.card Q * (c * (j + 1) ^ 2 * 2 ^ j * a * (Fintype.card AuxStruct224 + Fintype.card Kv + k + 1)))
        fun y : zmodDef T → (Q × J × AuxStruct297 AuxStruct224 Kv ⊕ Q₁ × J₁ × AuxStruct297 AuxStruct224 Kv) ⊕ Q × (Unit ⊕ J₁ × AuxStruct297 AuxStruct224 Kv) → F =>
          ∏ g, aux_sym_294 (∀ q, (fun o => y g (.inr (q, o))) =
            Sum.elim (fun _ => aux_sym_294 (AuxNs2220 a κ (wt fun i => y g (.inl (.inl (q, i, aux_sym_47))))))
              (Y fun i => y g (.inl (.inl (q, i))))) :=
      aux_sym_8938.loc (card_lem_107 (J := Q) fun q => aux_lem_20789 h_step_28263 (Sum.elim
        (fun i => (Sum.inl (Sum.inl (q, i)) : (Q × J × AuxStruct297 AuxStruct224 Kv ⊕ Q₁ × J₁ × AuxStruct297 AuxStruct224 Kv) ⊕ Q × (Unit ⊕ J₁ × AuxStruct297 AuxStruct224 Kv)))
        (fun b => Sum.inr (q, b))))
    have hD : AuxNs5964 (d * (j + 1) ^ 4 * W * (Fintype.card (J₁ × AuxStruct297 AuxStruct224 Kv) + T + 1))
        fun y : zmodDef T → (Q × J × AuxStruct297 AuxStruct224 Kv ⊕ Q₁ × J₁ × AuxStruct297 AuxStruct224 Kv) ⊕ Q × (Unit ⊕ J₁ × AuxStruct297 AuxStruct224 Kv) → F =>
          aux_sym_294 (AuxStruct77 (fun p => y p.1 (aux_sym_1009 (.inl p.2))) ∧ ∀ g q m, y g (aux_sym_1009 (.inr (.inr q, m))) =
            aux_sym_864 (fun p => y p.1 (aux_sym_1009 (.inl p.2))) (ν fun p => y p.1 (aux_sym_1009 (.inl p.2)))
              (fun p => y p.1 (aux_sym_1009 (.inr (.inl p.2, m)))) (g, q)) :=
      aux_sym_8938.comp aux_sym_5663 (f := fun w o => w (aux_sym_1009 o)) fun o => ⟨aux_sym_1009 o, id, fun _ => rfl⟩
    have h := aux_lem_11290 (aux_sym_8938.mul hA hD) le_rfl fun y => by rw [← prod_eq_lem_133, ← aux_eq_lem_15625]
    refine aux_sym_8938.mono (card_lem_167 h (fun x g aux_sym_5581 => Sum.elim
      (fun _ => aux_sym_294 (AuxNs2220 a κ (wt fun i => x g (.inl (aux_sym_5581.1, i, aux_sym_47))))) (Y fun i => x g (.inl (aux_sym_5581.1, i))) aux_sym_5581.2)
      fun x b => ⟨fun ⟨hA', hD'⟩ => ?_, fun ⟨hb, hG, aux_sym_5944⟩ => ?_⟩) ?_
    · have hb : b = fun g aux_sym_5581 => Sum.elim
          (fun _ => aux_sym_294 (AuxNs2220 a κ (wt fun i => x g (.inl (aux_sym_5581.1, i, aux_sym_47))))) (Y fun i => x g (.inl (aux_sym_5581.1, i))) aux_sym_5581.2 := by
        funext g aux_sym_5581
        exact congrFun (hA' g aux_sym_5581.1) aux_sym_5581.2
      subst hb
      exact ⟨rfl, hD'.1, funext fun g => funext fun p => hD'.2 g p.1 p.2⟩
    · subst hb
      exact ⟨fun g q => funext fun o => by cases o <;> rfl, hG,
        fun g q m => congrFun (congrFun aux_sym_5944 g) (q, m)⟩
    · have hn : Fintype.card J₁ ≤ c * (j + 1) * 2 ^ j * a :=
        aux_sym_2778.trans (Nat.mul_le_mul_right a (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hκ)))
      have := aux_le_lem_4597 (c := c) (d := d) (k := k) hQ hn hT a0 (by positivity)
      simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_unit, Fintype.card_bool]
      linarith

end
end aux_sym_4249.AuxNs385.aux_sym_4546
