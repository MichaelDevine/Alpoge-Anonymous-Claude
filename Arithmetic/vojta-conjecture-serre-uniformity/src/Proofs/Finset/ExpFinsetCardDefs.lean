module

public import Proofs.Finset.FinsetCardOption38
public import Proofs.General.AuxLemmas135
public import Proofs.Finset.FinsetCardSum28

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs228
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J : Type} [Fintype J] {π : Equiv.Perm J} {R L : Type} [Fintype R] [Fintype L] {k τ w D i : ℕ} {p : AuxNs841}
  {γ : ℝ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 × Fin k ↪ Fin w) (e₃ : Bool ⊕ R ↪ Fin w)
  {A : Bool → (aux_sym_5465 (Bool ⊕ R) w ⊕ Bool × L → F) → aux_sym_7418} {c : J → Option (Bool × Fin τ) → F}

structure AuxStruct6 (D i : ℕ) (p : AuxNs841) (γ : ℝ) (A : Bool → (aux_sym_5465 (Bool ⊕ R) w ⊕ Bool × L → F) → aux_sym_7418) : Prop where
  mask : auxDef_13779 A
  aux_sym_10761 : ∀ b a θ y, A b (Sum.elim (Sum.elim a θ) y) ≠ 0 → aux_sym_6589 a ≤ 1
  aux_sym_9805 : ∀ y : Bool × Bool × L → F, AuxNs2322 D i p (∀ b k, y (b, false, k) = y (!b, true, k)) fun t =>
    ∑ a, aux_sym_294 (aux_sym_10362 a t) * ∑ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q))
  cut : ∀ a, AuxNs200 (fun q : Bool × Bool × L => q.2.1) (2 * card L + 4 * w - wt a * w + 2 * γ * aux_sym_6589 a)
    fun y => ∑ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q))

def aux_sym_4293 {T : Type} (y : (J × aux_sym_9112 (Bool ⊕ R)) × ((Bool ⊕ T) ⊕ Fin w) → F) (b : Bool) : ℕ :=
  #{p : J × Bool | y ((p.1, .inr (p.2, some (.inl b))), .inl (.inl true)) = 1 ∧
    y ((p.1, .inr (p.2, some (.inl b))), .inl (.inl false)) = 1}

lemma aux_iff_lem_385 {a : Bool ⊕ R → F} (h : aux_sym_6589 a ≤ 1) : ∃ t, ∀ t', aux_sym_10362 a t' ↔ t' = t := by
  have two : ¬ (a (.inl false) = 1 ∧ a (.inl true) = 1) := fun ⟨h0, h1⟩ => by
    have : aux_sym_6589 a = 2 := by simp [aux_sym_6589, wt, card_filter, -sum_boole, h0, h1]
    omega
  rcases aux_sym_5877 (a (.inl false)) with h0 | h0 <;> rcases aux_sym_5877 (a (.inl true)) with h1 | h1
  · exact ⟨none, by rintro (_ | _ | _) <;> simp [aux_sym_10362, h0, h1]⟩
  · exact ⟨some true, by rintro (_ | _ | _) <;> simp [aux_sym_10362, h0, h1]⟩
  · exact ⟨some false, by rintro (_ | _ | _) <;> simp [aux_sym_10362, h0, h1]⟩
  · exact absurd ⟨h0, h1⟩ two

lemma AuxStruct6.exp (h : AuxStruct6 D i p γ A) : AuxNs408 D i p 1 0
    (fun y : Bool × Bool × L → F => aux_sym_294 (∀ b k, y (b, false, k) = y (!b, true, k)))
    (fun y (μ : aux_sym_5465 (Bool ⊕ R) w → F) => ∏ b, A b (Sum.elim μ fun q => y (b, q)))
    fun _ μ b => if μ (.inl (.inl b)) = 1 then 1 else 0 := by
  refine (AuxNs408.aux_sym_62 h.aux_sym_9805).congr (fun _ => rfl) fun y n => ?_
  simp only [sum_eq_lem_922 (U := Bool ⊕ R), Sum.elim_inl]
  have swap : ∀ (S : (Bool ⊕ R → F) → aux_sym_7418) (I : optionDef_97 → aux_sym_7418),
      ∑ t, I t * ∑ a, aux_sym_294 (aux_sym_10362 a t) * S a = ∑ a, (∑ t, I t * aux_sym_294 (aux_sym_10362 a t)) * S a := fun S I => by
    simp only [mul_sum, sum_mul, mul_assoc]; exact sum_comm
  rw [swap]
  refine sum_congr rfl fun a _ => ?_
  refine (mul_sum _ _ (aux_sym_294 ((fun b => if a (.inl b) = 1 then 1 else 0) = n))).symm.trans ?_
  refine mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun z => ?_)
  obtain ⟨θ, -, z⟩ := exists_ne_zero_of_sum_ne_zero z
  obtain ⟨t, ht⟩ := aux_iff_lem_385 (h.aux_sym_10761 _ _ _ _ (prod_ne_zero_iff.1 z true (mem_univ _)))
  simp only [ht, mul_comm _ (aux_sym_294 (_ = t)), sum_eq_lem_921]
  simp only [(ht t).2 rfl _, aux_sym_9302]

lemma aux_lem_6987 {X X' B : Type} [Fintype B] {u m : ℕ} {f : X → aux_sym_7418} {f' : X → B → aux_sym_7418} {n : X → B → Bool → ℕ}
    (h : AuxNs408 D i p u m f f' n) (r : X' → X) :
    AuxNs408 D i p u m (fun x => f (r x)) (fun x => f' (r x)) fun x => n (r x) := fun x => h (r x)

lemma aux_lem_25130 (h : AuxStruct6 D i p γ A) (C : aux_sym_1921 π) (r : J × Bool) : AuxNs408 D i p 1 0
    (fun X : J × Bool → Bool × L → F =>
      aux_sym_294 (∀ b k, X (cond b (C.aux_sym_8561 r) r) (false, k) = X (cond (!b) (C.aux_sym_8561 r) r) (true, k)))
    (fun X μ => C.aux_sym_283 A X r μ) fun _ μ b => if C.aux_sym_8561 r ≠ r ∧ μ (.inl (.inl b)) = 1 then 1 else 0 := by
  by_cases n : C.aux_sym_8561 r = r
  · refine ((AuxNs408.const (m := 0) (f := fun X : J × Bool → Bool × L → F => aux_sym_294 (∀ k, X r (false, k) = X r (true, k)))
      (fun _ => (AuxNs5954.aux_sym_294 _).aux_sym_2) fun _ => aux_le_lem_3759 _ |>.trans_eq (pow_zero _).symm).mono zero_le_one le_rfl).congr
      (fun X => by simp [n]) fun X k => ?_
    simp [aux_sym_1921.aux_sym_283, n, ← mul_sum, aux_eq_lem_15625]
  · refine (aux_lem_6987 h.exp fun X q => X (cond q.1 (C.aux_sym_8561 r) r) q.2).congr (fun _ => rfl) fun X k => ?_
    simp only [aux_sym_1921.aux_sym_283, n, ite_false, Ne, not_false_eq_true, true_and]

lemma aux_iff_lem_1574 (C : aux_sym_1921 π) (X : J × Bool → Bool × L → F) :
    (∀ (r : C.aux_sym_96) b k, X (cond b (C.aux_sym_8561 r) r) (false, k) = X (cond (!b) (C.aux_sym_8561 r) r) (true, k)) ↔
      ∀ p k, X p (false, k) = X (C.aux_sym_8561 p) (true, k) := by
  refine ⟨fun h p => ?_, fun h r b => ?_⟩
  · rcases C.aux_sym_5137 p with t | t
    · simpa [t] using h (C.rep p) false
    · simpa [t, C.aux_eq_lem_13882] using h (C.rep p) true
  · cases b
    exacts [h r, by simpa [C.aux_eq_lem_13882] using h (C.aux_sym_8561 r)]

lemma eq_of_card_lem_29 (hk : card J ≤ 2 ^ k) (C : aux_sym_1921 π) (m : J × Bool → aux_sym_5465 (Bool ⊕ R) w → F) (b) :
    aux_sym_4293 (C.aux_sym_120 e₁ e₂ e₃ c m) b = #{p : J × Bool | C.aux_sym_8154 p.2 p.1 ∧ m p (.inl (.inl b)) = 1} := by
  refine congrArg _ (filter_congr fun p _ => ?_)
  simp only [aux_sym_1921.aux_sym_120, ne_of_card_lem_2 e₁ e₂ e₃ hk, eq_of_card_lem_23 e₁ e₂ e₃ hk, aux_sym_9302, Option.elim]
  exact and_comm.trans (and_congr_right fun t => by simp [C.aux_ne_lem_83 t])

lemma sum_ne_of_card_lem (hk : card J ≤ 2 ^ k) (C : aux_sym_1921 π) (μ : C.aux_sym_96 → aux_sym_5465 (Bool ⊕ R) w → F) (b) :
    aux_sym_4293 (C.aux_sym_120 e₁ e₂ e₃ c fun p => μ (C.rep p)) b =
      ∑ r : C.aux_sym_96, if C.aux_sym_8561 r ≠ r ∧ μ r (.inl (.inl b)) = 1 then 1 else 0 := by
  rw [eq_of_card_lem_29 e₁ e₂ e₃ hk, card_filter, sum_pair C.aux_sym_71]
  refine sum_congr (by ext; simp) fun r _ => ?_
  rw [C.aux_eq_lem_10100, C.aux_eq_lem_15356]
  by_cases n : C.aux_sym_8561 r = r
  · simp [n, r.2]
  · have := (C.aux_iff_lem_1471 (mt (C.aux_iff_lem_1839 _).2 n)).2 r.2
    simp only [n, r.2, Ne]
    simp [aux_sym_1921.aux_sym_8561, this]

theorem card_eq_lem_206 (hk : card J ≤ 2 ^ k) (h : AuxStruct6 D i p γ A) (hc : AuxNs5963 c π) :
    AuxNs408 D i p (2 * card J) (card J * card L)
      (fun x : J × Bool × L → F => aux_sym_294 (∀ y i, x (y, false, i) = x (π y, true, i)))
      (fun x y => aux_sym_10171 e₁ e₂ e₃ A c x y * aux_sym_7730 y) fun _ y => aux_sym_4293 y := by
  obtain ⟨C⟩ := aux_nonempty_lem_66 π
  refine (((AuxNs408.aux_decl_100 fun r : C.aux_sym_96 => aux_lem_25130 h C r).aux_sym_234 (m' := card J * card L) (fun _ _ => 1) aux_sym_180
    (fun _ _ => AuxNs5954.aux_sym_62.aux_sym_2) fun _ => by simp).mono ?_ (by simp)).congr (fun x => ?_) fun x n => ?_
  · exact (mul_one _).trans_le ((Fintype.card_subtype_le _).trans_eq (by simp [mul_comm]))
  · simp only [one_mul, prod_eq_lem_128, aux_iff_lem_1574, sum_eq_lem_637 C]
  · simp only [sum_prod_of_card_lem_4 e₁ e₂ e₃ hk h.mask hc C, Fintype.sum_prod_type, one_mul, funext (sum_ne_of_card_lem e₁ e₂ e₃ hk C _)]

theorem le_of_card_lem_10 (hk : card J ≤ 2 ^ k) (h : auxDef_13779 A) (hc : AuxNs5963 c π) {x y}
    (n : aux_sym_10171 e₁ e₂ e₃ A c x y * aux_sym_7730 y ≠ 0) (b) :
    wt (fun r : J × Bool => y ((r.1, .inr (r.2, some (.inl b))), .inl (.inl true))) ≤ 2 * aux_sym_4293 y b := by
  obtain ⟨C⟩ := aux_nonempty_lem_66 π
  obtain ⟨m, hm, rfl⟩ := eq_of_card_lem_24 e₁ e₂ e₃ hk h hc C n
  rw [eq_of_card_lem_29 e₁ e₂ e₃ hk, two_mul]
  refine (card_le_card (t := _ ∪ image C.aux_sym_8561 _) fun r hr => ?_).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  simp only [mem_filter, mem_univ, true_and, aux_sym_1921.aux_sym_120, ne_of_card_lem_2 e₁ e₂ e₃ hk, Option.elim] at hr
  have ne : C.σ r.2 r.1 ≠ r.1 := aux_lem_23864 (left_ne_zero_of_mul_eq_one hr)
  rw [aux_eq_lem_2840 ne, one_mul] at hr
  simp only [mem_union, mem_image, mem_filter, mem_univ, true_and]
  by_cases t : C.aux_sym_8154 r.2 r.1
  · exact .inl ⟨t, hr⟩
  · exact .inr ⟨C.aux_sym_8561 r, ⟨(C.aux_iff_lem_1471 ne).2 t, by rw [← hm]; exact hr⟩, C.aux_eq_lem_13882 r⟩

theorem ne_zero_of_card_lem (hk : card J ≤ 2 ^ k) (h : auxDef_13779 A) (hc : AuxNs5963 c π) : ∃ ρ : J → Bool → F, ∀ x y,
    aux_sym_10171 e₁ e₂ e₃ A c x y * aux_sym_7730 y ≠ 0 → ∀ j s o, y ((j, .inr (s, o)), .inl (.inl false)) = ρ j s := by
  obtain ⟨C⟩ := aux_nonempty_lem_66 π
  refine ⟨fun j s => aux_sym_294 (C.aux_sym_8154 s j), fun x y n j s o => ?_⟩
  obtain ⟨m, -, rfl⟩ := eq_of_card_lem_24 e₁ e₂ e₃ hk h hc C n
  exact eq_of_card_lem_23 e₁ e₂ e₃ hk C ..

end
end aux_sym_4249.AuxNs385.AuxNs228
