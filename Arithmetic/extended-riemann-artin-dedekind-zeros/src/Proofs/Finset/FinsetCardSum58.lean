module

public import Proofs.Finset.FinsetCardSum75

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs5553
open Finset aux_sym_10366 Classical
open W (F)
open Comp (aux_sym_9419)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w : ℕ} {γ : ℝ} {J AuxStruct224 T : Type} [Fintype J] [Fintype AuxStruct224] [Fintype T]
  (A : AuxNs4452 x w) (aux_sym_9593 : auxDef_8004 J AuxStruct224 T x w) (c : J → Bool ⊕ AuxStruct224 → F)

abbrev auxDef_861 (J AuxStruct224 : Type) (x w : ℕ) := J × ((Bool ⊕ AuxStruct224) ⊕ aux_sym_5109 x w) ⊕ Bool × J × aux_sym_5109 x w
def sumProdDef_12 : Prop := ∀ h a m,
  AuxNs200 (Sum.elim (fun q : Bool × (aux_sym_5109 x w ⊕ AuxStruct242 x w) => q.2.elim (fun _ => false) fun r => !q.1 && r.1
          == h)
          fun q : Bool × aux_sym_5109 x w => q.1 == h)
    (x * w - ∑ c : Fin (x + 2), (if m (h, c) = 1 then (c.1 * w : ℝ) else 0) + 2 * w)
    fun y => ∑ θ, ∏ b, A b (Sum.elim (Sum.elim (Sum.elim a m) θ)
      (Sum.elim (fun q => y (.inl (b, q))) fun q => y (.inr q)))
def aux_sym_5421 (x w : ℕ) (α : J × auxDef_6292 (x + 1) → F) : ℝ :=
  (x + 2) * w * wt (fun r : J × Bool × Bool => α (r.1, .inl r.2)) - wt α * w / 4
def sumDef_43 (γ : ℝ) : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ AuxStruct224) → F), aux_sym_1152 (fun j k => c (j, k))
    →
  ∀ α : J × auxDef_6292 (x + 1) → F, AuxNs200 (fun r : J × aux_sym_5109 κ w => decide (c (r.1, .inl false) = 1))
    (wt (fun j => c (j, .inl true)) * (κ.1 * w / 2 + 2 * w) + γ + aux_sym_5421 x w α)
    fun z => ∑ y, aux_sym_294 (∀ j, y (j, .inl (.inl true)) = α j) * (aux_sym_9593 κ (Sum.elim (Sum.elim c z) y) * aux_sym_7730
        y)
def Core (m : J → aux_sym_7954 x → F) (α : aux_sym_2821 x → J × auxDef_6292 (x + 1) → F) (z : auxDef_861 J AuxStruct224 x w → F) : aux_sym_7418 :=
  ∑ σ : J × AuxStruct242 x w → F, (∑ θ : J → aux_sym_5734 x × Fin w → F, aux_sym_294 (∀ j, θ j = θ (aux_sym_8561 c j)) *
    AuxNs3026 A c (fun j k => z (.inl (j, .inr k))) (fun j q => z (.inr (q.1, j, q.2))) (fun j =>
            Sum.elim (m j) (θ j))
      fun j q => σ (j, q)) *
    ∏ κ, ∑ Y, aux_sym_294 (∀ j, Y (j, .inl (.inl true)) = α κ j) * (aux_sym_79 aux_sym_9593 c m (fun j q => σ (j, q)) κ Y *
        aux_sym_7730 Y)

lemma aux_lem_19836 {Λ : Type} (sd : Λ → Bool) (r : Bool × aux_sym_5109 x w → Λ) : AuxNs200 sd (x * w) fun z => aux_sym_7938 fun q
    => z (r q) := by
  refine ((AuxNs200.aux_decl_100 fun k : aux_sym_5109 x w => AuxNs200.aux_decl_669 (sd := sd) (r (false, k)) (r (true, k))).mono
      ?_).congr
    fun z => ?_
  · calc _ ≤ ∑ _k : aux_sym_5109 x w, (1 : ℝ) := sum_le_sum fun k _ => by split_ifs <;> norm_num
      _ = x * w := by simp
  · simp only [aux_sym_7938, prod_eq_lem_128]

def aux_sym_244 (h : Bool) : auxDef_861 J AuxStruct224 x w ⊕ J × AuxStruct242 x w → Bool :=
  Sum.elim (Sum.elim (fun _ => false) fun q => q.1 == h) fun q => decide (c q.1 (.inl false) = 1)
      && q.2.1 == h
def aux_sym_182 (h : Bool) (m : aux_sym_7954 x → F) (w : ℕ) : ℝ :=
  x * w - (∑ c : Fin (x + 2), if m (.inr (h, c)) = 1 then (c.1 * w : ℝ) else 0) / 2 + w
def auxDef_5917 (m : J → aux_sym_7954 x → F) (z : auxDef_861 J AuxStruct224 x w ⊕ J × AuxStruct242 x w → F) (j : J) (θ : aux_sym_5734 x × Fin w → F) : aux_sym_7418
    :=
  aux_decl_26 A (c j) (Sum.elim (m j) θ) (fun q => z (.inr (j, q))) (fun k => z (.inl (.inl (j, .inr k))))
    fun q => z (.inl (.inr (q.1, j, q.2)))

variable {A aux_sym_9593 c} {π : J → J} {m : J → aux_sym_7954 x → F}
lemma sum_lem_225 (h : Bool) {j : J} (a : c j (.inl true) ≠ 1) (z : m j = 0) :
    AuxNs200 (aux_sym_244 c h) (aux_sym_182 h (m j) w) fun y => ∑ θ, auxDef_5917 A c m y j θ := by
  refine (((AuxNs200.aux_decl_100 fun q : AuxStruct242 x w => AuxNs200.aux_decl_367 (sd := aux_sym_244 c h) (T := fun y => aux_sym_294 (y (.inr (j,
      q)) = 0))
      (aux_sym_244 c h (.inr (j, q))) fun y y' hy => by rw [hy _ rfl]).mul
    (aux_lem_19836 (aux_sym_244 c h) fun q => .inl (.inr (q.1, j, q.2)))).mono ?_).congr fun y => ?_
  · simp [aux_sym_182, z]
  · rw [Fintype.sum_eq_single 0]
    · simp [auxDef_5917, aux_decl_26, a, z, prod_eq_lem_128, funext_iff]
    · intro θ n
      simp only [auxDef_5917, aux_decl_26, if_neg a, z]
      rw [aux_sym_7818 fun p => n (funext fun k => by simpa using congrFun p.1 (.inr k)), zero_mul]

lemma aux_lem_9183 (h0 : AuxNs5469 A) (h2 : sumProdDef_12 A) (h : Bool) {j j' : J} (k : c j (.inl true) = 1 ∧ c j
    (.inl false) = 1 ∧
    c j' (.inl true) = 1 ∧ c j' (.inl false) ≠ 1) (e : m j = m j') :
    AuxNs200 (aux_sym_244 c h) (aux_sym_182 h (m j) w + aux_sym_182 h (m j') w) fun y => ∑ θ, auxDef_5917 A c m y j θ * auxDef_5917 A
            c m y j' θ := by
  obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236⟩ := k
  refine (((h2 h (fun r => m j (.inl r)) fun κ => m j (.inr κ)).aux_sym_9758 (h_step_1143 := aux_sym_244 c h)
    (Sum.elim (fun q => q.2.elim (fun l => .inl (.inl (cond q.1 j' j, .inr l)))
      fun s => .inr (cond q.1 j' j, s)) fun q => .inl (.inr (q.1, j, q.2))) ?_).mul
    (aux_lem_19836 (aux_sym_244 c h) fun q => .inl (.inr (q.1, j', q.2)))).mono ?_ |>.congr fun y => ?_
  · rintro (⟨_ | _, _ | _⟩ | _) <;> simp [aux_sym_244, aux_sym_5555, aux_sym_9236]
  · rw [← e]; simp only [aux_sym_182]; linarith
  · simp only [auxDef_5917, aux_decl_26, if_pos aux_sym_5336, if_pos aux_sym_5555, if_pos aux_sym_3657, if_neg aux_sym_9236, ← e, sum_mul,
      Fintype.prod_bool]
    refine sum_congr rfl fun θ _ => ?_
    rw [h0 _ _ (fun q => y (.inl (.inr (q.1, j', q.2)))) fun q => y (.inl (.inr (q.1, j, q.2))),
      ← mul_assoc, mul_comm (A false _)]
    congr 3 <;> funext p <;> rcases p with ((_ | _) | _) | ((_ | _) | _) <;> rfl

lemma sum_eq_lem_544 (h3 : sumDef_43 aux_sym_9593 γ) (h : Bool) (κ : aux_sym_2821 x) (v : aux_sym_1152 fun j k => aux_sym_3549 c (fun j => m j (.inr
    κ)) (j, k))
    (α : J × auxDef_6292 (x + 1) → F) : AuxNs200 (aux_sym_244 c h)
      (if κ.1 = h then wt (fun j => m j (.inr κ)) * (κ.2.1 * w / 2 + 2 * w) + γ + aux_sym_5421 x w α else 0)
      fun y => ∑ Y, aux_sym_294 (∀ j, Y (j, .inl (.inl true)) = α j) * (aux_sym_79 aux_sym_9593 c m (fun j q => y (.inr (j,
          q))) κ Y * aux_sym_7730 Y) := by
  by_cases hκ : κ.1 = h
  · rw [if_pos hκ]
    exact (h3 κ.2 (aux_sym_3549 c fun j => m j (.inr κ)) v α).aux_sym_9758 (h_step_1143 := aux_sym_244 c h)
      (fun p => .inr (p.1, (κ.1, ⟨κ.2, p.2⟩))) fun p => by simp [aux_sym_244, aux_sym_3549, hκ]
  · rw [if_neg hκ]
    exact AuxNs200.aux_decl_367 false fun y y' hy => by
      simp only [aux_sym_79, fun p : J × aux_sym_5109 κ.2 w => hy (.inr (p.1, κ.1, ⟨κ.2, p.2⟩)) (by simp [aux_sym_244, hκ])]

lemma card_sum_le_lem_53 (h : Bool) (z : ∀ j, wt (fun κ => m j (.inr (h, κ))) ≤ 1) :
    ∑ j, aux_sym_182 h (m j) w + ∑ κ : Fin (x + 2), (wt (fun j => m j (.inr (h, κ))) : ℝ) * (κ.1 * w / 2
        + 2 * w) ≤
      card J * (x * w) + 3 * card J * w := by
  have h1 : (∑ κ : Fin (x + 2), wt (fun j => m j (.inr (h, κ))) : ℝ) ≤ card J := by
    exact_mod_cast (sum_eq_lem_896 fun j κ => m j (.inr (h, κ))).symm.trans_le
      ((sum_le_sum fun j _ => z j).trans (by simp))
  have h2 : ∑ κ : Fin (x + 2), (wt (fun j => m j (.inr (h, κ))) : ℝ) * (κ.1 * w / 2 + 2 * w) =
      (∑ j, ∑ c : Fin (x + 2), if m j (.inr (h, c)) = 1 then (c.1 * w : ℝ) else 0) / 2 +
        2 * w * ∑ κ : Fin (x + 2), (wt (fun j => m j (.inr (h, κ))) : ℝ) := by
    rw [sum_comm]
    simp only [sum_eq_lem_243, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, sum_mul, mul_sum,
      sum_div, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split_ifs <;> ring
  simp only [aux_sym_182, sum_add_distrib, sum_sub_distrib, ← sum_div, sum_const, card_univ, nsmul_eq_mul]
  rw [h2]
  nlinarith [(Nat.cast_nonneg w : (0 : ℝ) ≤ w)]

lemma card_sum_lem_11 (h0 : AuxNs5469 A) (h2 : sumProdDef_12 A) (h3 : sumDef_43 aux_sym_9593 γ) (v : aux_sym_1152 c) (z : ∀ j, auxDef_4127 (c j (.inl
    true)) (m j))
    (e : ∀ j, m j = m (aux_sym_8561 c j)) (α : aux_sym_2821 x → J × auxDef_6292 (x + 1) → F) (h : Bool) :
    AuxNs200 (Sum.elim (fun _ => false) fun q : Bool × J × aux_sym_5109 x w => q.1 == h)
      (card J * (x * w) + 3 * card J * w + (x + 2) * γ + ∑ κ, aux_sym_5421 x w (α (h, κ))) (Core A aux_sym_9593 c m
          α) := by
  have aux_sym_6589 := aux_lem_11034 c v
  have hP : ∀ j : {j // aux_sym_96 c j}, AuxNs200 (aux_sym_244 c h)
      (aux_sym_182 h (m j) w + if aux_sym_8561 c j.1 = j.1 then 0 else aux_sym_182 h (m (aux_sym_8561 c j)) w)
      fun y => ∑ θ, auxDef_5917 A c m y j θ * if aux_sym_8561 c j.1 = j.1 then 1 else auxDef_5917 A c m y (aux_sym_8561 c j) θ
          :=
    fun j => if n : aux_sym_8561 c j.1 = j.1 then by
      simpa only [if_pos n, mul_one, add_zero] using sum_lem_225 h (aux_ne_lem_105 aux_sym_6589 n) ((z j).1 (aux_ne_lem_105
          aux_sym_6589 n))
    else by simpa only [if_neg n] using aux_lem_9183 h0 h2 h (aux_ne_lem_133 aux_sym_6589 n j.2) (e j)
  have ha := card_sum_le_lem_53 (m := m) (w := w) h fun j => (z j).2.1 h
  refine (AuxNs200.aux_sym_39 (sd := Sum.elim (fun _ => false) fun q : Bool × J × aux_sym_5109 x w => q.1 == h)
    (fun q : J × AuxStruct242 x w => decide (c q.1 (.inl false) = 1) && q.2.1 == h) (((AuxNs200.aux_decl_100 hP).mul
      (AuxNs200.aux_decl_100 fun κ => sum_eq_lem_544 h3 h κ ((aux_iff_lem_977 (L := Unit) (b := fun j => m j (.inr κ)) aux_sym_6589 fun j =>
        ⟨fun a => by rw [(z j).1 a]; rfl, congrFun (e j) (.inr κ)⟩).1) (α κ))).mono ?_)).congr
    fun y => sum_congr rfl fun σ _ =>
      congrArg₂ (· * ·) (aux_sym_111 (aux_iff_lem_1931 aux_sym_6589) fun j => auxDef_5917 A c m (Sum.elim y σ) j) rfl
  rw [← sum_pair (aux_iff_lem_1931 aux_sym_6589) fun j => aux_sym_182 h (m j) w]
  cases h <;> simp [Fintype.sum_prod_type, sum_add_distrib] at ha ⊢ <;> linarith
end
end aux_sym_4249.AuxNs385.AuxNs5553
