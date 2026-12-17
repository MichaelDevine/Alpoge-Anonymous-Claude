import Proofs.Computability.LogComputable
import Proofs.General.AuxLemmas1175

namespace aux_sym_5167.aux_sym_10678.AuxNs6786
open aux_sym_4157 aux_sym_5167.E.AuxNs6786 aux_sym_5167.E.AuxNs306 aux_sym_5167.V.aux_sym_280

theorem aux_le_lem_8394 (S N : ℕ) : auxDef_827 S N + 1 ≤ (N + 1) ^ 2 ^ S := by
  induction S generalizing N with
  | zero => simp [auxDef_827]
  | succ S ih =>
    rw [pow_succ' 2, pow_mul]
    exact (ih (aux_sym_3303 N)).trans (Nat.pow_le_pow_left (by rw [aux_sym_3303]; nlinarith) _)

theorem aux_le_lem_10205 (G c n : ℕ) : aux_decl_717 G c n ≤ 2 * c * (G + 2) ^ n := by
  induction n with
  | zero => simp only [aux_decl_717, pow_zero]; omega
  | succ n ih =>
    rw [aux_decl_717, pow_succ]
    nlinarith [Nat.mul_le_mul_left (G + 1) ih, Nat.le_mul_of_pos_right (2 * c) (show 0 < (G + 2) ^ n by positivity)]

theorem aux_eq_lem_9632 (h y : ℕ) : aux_sym_8097 (h + 1) y = aux_sym_8097 h (2 ^ y) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [aux_sym_8097, ih, aux_sym_8097]

theorem aux_le_lem_7344 (h y c : ℕ) : aux_sym_8097 h (y + c) ≤ aux_sym_8097 (h + c) y := by
  induction c generalizing h with
  | zero => exact le_rfl
  | succ c ih =>
    rw [← add_assoc, ← add_assoc, add_right_comm h]
    exact ((aux_lem_28060 h Nat.lt_two_pow_self).trans (aux_eq_lem_9632 h _).ge).trans (ih _)

def AuxNs290 {α : Type} (s : α → ℕ) (j c : ℕ) (f : α → ℕ) : Prop :=
  ∀ h y x, 20 ≤ y → AuxNs1162 h y 0 (s x) → AuxNs1162 (h + j) y c (f x)

namespace AuxNs290
variable {α : Type} {s f g : α → ℕ} {j j' c c' J C : ℕ}

theorem mono (h : AuxNs290 s j c f) (hj : j ≤ j') (hc : c ≤ c') : AuxNs290 s j' c' f := fun k y x hy hx => by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction i with
  | zero => exact (h k y x hy hx).mono hc
  | succ i ih => exact (ih (Nat.le_add_right _ _)).up
theorem aux_sym_224 (h : AuxNs290 s j c f) (hg : ∀ x, g x ≤ f x) : AuxNs290 s j c g := fun k y x hy hx =>
  (h k y x hy hx).aux_sym_224 (hg x)
theorem self : AuxNs290 s 0 0 s := fun _ _ _ _ hx => hx
theorem const (n : ℕ) : AuxNs290 s 0 n fun _ => n := fun _ _ _ _ _ =>
  aux_lem_13695 ((Nat.le_add_left _ _).trans Nat.lt_two_pow_self.le)
theorem add (hf : AuxNs290 s j c f) (hg : AuxNs290 s j' c' g) : AuxNs290 s (max j j') (max c c' + 2) fun x => f x + g x :=
  fun k y x hy hx => (hf.mono (le_max_left _ _) le_rfl k y x hy hx).add (hg.mono (le_max_right _ _) le_rfl k y x hy hx)
theorem mul (hf : AuxNs290 s j c f) (hg : AuxNs290 s j' c' g) : AuxNs290 s (max j j') (max c c' + 2) fun x => f x * g x :=
  fun k y x hy hx => (hf.mono (le_max_left _ _) le_rfl k y x hy hx).mul (hg.mono (le_max_right _ _) le_rfl k y x hy hx)
theorem aux_lem_225 {e : ℕ} (hf : AuxNs290 s j c f) : AuxNs290 s j (c + e) fun x => f x ^ e :=
  fun k y x hy hx => (hf k y x hy hx).pow e
theorem pow (hf : AuxNs290 s j c f) (hg : AuxNs290 s j' c' g) :
    AuxNs290 s (max (j - 1) j' + 1) (max c c' + 2) fun x => f x ^ g x := fun k y x hy hx =>
  AuxNs1162.aux_lem_612 (hf.mono (j' := max (j - 1) j' + 1) (by omega) le_rfl k y x hy hx)
    (hg.mono (le_max_right _ _) le_rfl k y x hy hx)
theorem aux_decl_18 (hf : AuxNs290 s j c f) : AuxNs290 s (j + 1) (c + 2) fun x => (f x).factorial :=
  ((hf.pow hf).aux_sym_224 fun _ => Nat.factorial_le_pow _).mono (by omega) (by omega)
theorem aux_sym_60 (hf : AuxNs290 s j c f) : AuxNs290 s j c fun x => f x - g x := hf.aux_sym_224 fun _ => Nat.sub_le _ _
theorem comp {β : Type} {t F : β → ℕ} {u : α → β} (hF : AuxNs290 t J C F) (hu : AuxNs290 s j c fun x => t (u x)) :
    AuxNs290 s (j + J) (c + C) fun x => F (u x) := fun k y x hy hx => by
  rw [← add_assoc]
  exact (hF _ _ _ (le_add_right hy) (hu k y x hy hx).aux_sym_4025).aux_lem_17334
theorem aux_sym_39 {F : ℕ → ℕ} (hF : AuxNs290 (fun b => b) j c F) :
    AuxNs290 (fun b => b) j (max 3 c + 2) fun b => ∑ i ∈ Finset.range (b + 1), F i := fun k y b hy hb => by
  refine ((((self (s := fun b => b)).add (const 1)).mono j.zero_le le_rfl k y b hy hb).mul
    (b := 2 ^ 2 ^ aux_sym_8097 (k + j) (y + c)) le_rfl).aux_sym_224 ?_
  exact (Finset.sum_le_card_nsmul _ _ _ fun i hi =>
    hF k y i hy (hb.aux_sym_224 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))).trans (by rw [Finset.card_range, smul_eq_mul])
theorem aux_sym_2842 (hf : AuxNs290 s j c f) (hc : c ≤ 10 ^ 6) : AuxNs290 s (j + 1) 0 f := fun k y x hy hx => by
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le hy
  have : 20 + z + c ≤ 2 ^ (20 + z) := by
    have : z < 2 ^ z := Nat.lt_two_pow_self
    rw [pow_add]
    omega
  exact (hf k _ x hy hx).trans ((aux_lem_28060 (k + j + 2) this).trans (aux_eq_lem_9632 (k + j + 2) _).ge)
theorem aux_sym_387 {F : ℕ → ℕ} (hF : AuxNs290 (fun b => b) J C F) (hf : AuxNs290 s j c f) :
    AuxNs290 s (j + J) (c + C) fun x => F (f x) := hF.comp hf
theorem aux_decl_95 (hf : AuxNs290 s j c f) : AuxNs290 s (j - 1) c fun x => Nat.log 2 (f x) := fun k y x hy hx =>
  (Nat.log_mono_right (hf.mono (j' := j - 1 + 1) (by omega) le_rfl k y x hy hx)).trans_eq (Nat.log_pow one_lt_two _)
theorem elim (hf : AuxNs290 s j c f) (hg : AuxNs290 s j' c' g) :
    AuxNs290 s (max j' (j + 2)) (max c c' + 10) fun x => auxDef_827 (f x) (g x) :=
  (((hg.add (const 1)).pow ((const 2).pow hf)).aux_sym_224 fun _ => (Nat.le_succ _).trans (aux_le_lem_8394 _ _)).mono (by omega) (by omega)
theorem aux_sym_196 {u : α → ℕ} (hf : AuxNs290 s j c f) (hg : AuxNs290 s j' c' g) (hu : AuxNs290 s J C u) :
    AuxNs290 s (max (max j j') (J + 1)) (max (max c c') C + 10) fun x => aux_decl_717 (f x) (g x) (u x) :=
  ((((const 2).mul hg).mul ((hf.add (const 2)).pow hu)).aux_sym_224 fun _ => aux_le_lem_10205 _ _ _).mono (by omega) (by omega)
end AuxNs290

section
open AuxNs6472 AuxNs6472.IntermediateFieldMvpolyNs3 AuxNs239

theorem aux_lem_15851 : AuxNs290 (fun b => b) 0 60 auxDef_3428 ∧ AuxNs290 (fun b => b) 0 60 AuxNs3106.auxDef_3957 ∧
    AuxNs290 (fun b => b) 0 60 AuxNs279.auxDef_12750 ∧ AuxNs290 (fun b => b) 0 60 auxDef_9888 ∧
    AuxNs290 (fun b => b) 1 60 IntermediateFieldMvpolyNs51.auxDef_1975 ∧ AuxNs290 (fun b => b) 1 60 AuxNs2154.auxDef_3344 ∧
    AuxNs290 (fun b => b) 0 60 IntermediateFieldMvpolyNs67.auxDef_7805 ∧ AuxNs290 (fun b => b) 1 60 IntermediateFieldDerivationNs35.auxDef_532 ∧
    AuxNs290 (fun b => b) 1 60 auxDef_4738 ∧ AuxNs290 (fun b => b) 1 60 auxDef_5330 ∧ AuxNs290 (fun b => b) 1 60 auxDef_7229 := by
  delta auxDef_3428 AuxNs3106.auxDef_3957 AuxNs279.auxDef_12750 AuxNs279.auxDef_1392 AuxNs279.auxDef_3870
    AuxNs279.auxDef_3549 AuxNs279.auxDef_11136 auxDef_9888 IntermediateFieldMvpolyNs51.auxDef_1975 AuxNs2154.auxDef_3344
    AuxNs2154.auxDef_10155 AuxNs2154.auxDef_562 AuxNs2154.auxDef_8271
    AuxNs2154.auxDef_4348 IntermediateFieldMvpolyNs67.auxDef_7805 IntermediateFieldMvpolyNs67.auxDef_12393
    IntermediateFieldMvpolyNs67.auxDef_13615 IntermediateFieldDerivationNs35.auxDef_532 IntermediateFieldDerivationNs35.auxDef_7262 IntermediateFieldDerivationNs35.auxDef_11547 IntermediateFieldDerivationNs35.auxDef_8585
    IntermediateFieldDerivationNs35.auxDef_8690 auxDef_4738 auxDef_7229 auxDef_5330 auxDef_9015
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply AuxNs290.mono
    case h =>
      repeat' with_reducible first
        | assumption | exact AuxNs290.self | exact AuxNs290.const _ | apply AuxNs290.add | apply AuxNs290.mul
        | apply AuxNs290.aux_lem_225 | apply AuxNs290.pow | apply AuxNs290.aux_decl_18 | apply AuxNs290.aux_sym_60
    all_goals decide

open AuxNs290 in
theorem aux_lem_18344 : AuxNs290 (fun b => b) 20 2000 auxDef_5837 := by
  obtain ⟨-, -, -, hP, hI, hE, hC, hF, hS, hN, -⟩ := aux_lem_15851
  have field : AuxNs290 (fun b => b) 1 200 (IntermediateFieldMvpolyNs51.auxDef_10407 auxDef_9888) :=
    ((hP.aux_sym_39.comp hI).add hI).mono (by decide) (by decide)
  have values : AuxNs290 (fun b => b) 2 130 auxDef_1087 :=
    (hF.comp ((((const 2).mul self).add (const 1)).add hS)).mono (by decide) (by decide)
  have u₁ := (values.add ((const 2).mul self)).add (const 2)
  have aux_sym_2424 := (hF.comp u₁).add u₁
  have family : AuxNs290 (fun b => b) 4 300 (IntermediateFieldMvpolyNs19.auxDef_5779 IntermediateFieldDerivationNs35.auxDef_532 auxDef_1087) :=
    ((hF.comp aux_sym_2424).add aux_sym_2424).mono (by decide) (by decide)
  have v₀ := (const (s := fun b : ℕ => b) 2).mul ((self.mul self).add self)
  have v₁ := (self.add v₀).add (self.mul v₀)
  have v₂ := (hC.comp v₁).add v₁
  have v₃ := (self (s := fun b : ℕ => b)).add (const 1)
  have rep : AuxNs290 (fun b => b) 0 200 (auxDef_6040 IntermediateFieldMvpolyNs67.auxDef_7805) :=
    (v₃.mul (v₃.mul (v₂.add (self.mul (hC.comp v₂))))).mono (by decide) (by decide)
  have parts : AuxNs290 (fun b => b) 4 310 (auxDef_9245 (IntermediateFieldMvpolyNs51.auxDef_10407 auxDef_9888)
      AuxNs2154.auxDef_3344 IntermediateFieldMvpolyNs67.auxDef_7805) :=
    ((((field.add hE).add rep).add values).add family).mono (by decide) (by decide)
  delta auxDef_5837
  generalize auxDef_9245 (IntermediateFieldMvpolyNs51.auxDef_10407 auxDef_9888) AuxNs2154.auxDef_3344
    IntermediateFieldMvpolyNs67.auxDef_7805 = G at parts ⊢
  have step : AuxNs290 (fun b => b) 4 312 (auxDef_8440 G) := self.add parts
  exact ((step.comp ((step.comp (step.comp (step.comp step))).add hN)).add (parts.add self).aux_decl_18).mono
    (by decide) (by decide)

open AuxNs290 in
theorem aux_lem_15675 {G : ℕ → ℕ} {T : ℕ → ℕ → ℕ} (hG : AuxNs290 (fun b => b) 20 3000 G)
    (hT : AuxNs290 (fun p : ℕ × ℕ => p.1 + p.2) 15 3000 fun p => T p.1 p.2) (s : ℕ) :
    AuxNs290 (fun b => b) (96 * s + 21) 0 (auxDef_11820 G T s) := by
  induction s with
  | zero => exact hG.aux_sym_2842 (by norm_num)
  | succ s ih =>
    have r : AuxNs290 (fun b => b) _ _ fun b => auxDef_11820 G T s (G^[4] b) :=
      ih.comp (hG.comp (hG.comp (hG.comp hG)))
    have t := hT.comp (u := fun b => (G b, 2 * auxDef_11820 G T s (G^[4] b))) (hG.add ((const 2).mul r))
    exact (((t.add ((const 4).mul r)).add ((const 2).mul (hG.comp hG))).aux_sym_2842 (by norm_num)).mono (by omega) le_rfl
end

open AuxNs239 Loc Loc.AuxNs6441 Loc.AuxNs302 Loc.PolyMatrixNs33 AuxNs2322 AuxNs2143 AuxNs2143.AuxNs4538 AuxNs5246 AuxNs1796 in
theorem aux_lem_23751 : AuxNs290 (fun b => b) 2 50 (auxDef_6524 auxDef_827) ∧
    (AuxNs290 (fun p : ℕ × ℕ => p.1 + p.2) 3 120 fun p => auxDef_13984 auxDef_827 p.1 p.2) ∧ AuxNs290 (fun b => b) 0 55 auxDef_2424 ∧
    AuxNs290 (fun b => b) 2 255 auxDef_12670 ∧ AuxNs290 (fun b => b) 2 2150 (auxDef_3999 auxDef_8586) := by
  have step : ∀ (j c : ℕ) {F F' : ℕ → ℕ} {P : Prop}, (∀ g, F g = F' g) → AuxNs290 (fun b => b) j c F' →
      (AuxNs290 (fun b => b) j c F → P) → P := fun _ _ _ _ _ e h k => k (h.aux_sym_224 fun g => (e g).le)
  have f : AuxNs290 (fun p : ℕ × ℕ => p.1 + p.2) 0 0 fun p => p.1 := AuxNs290.self.aux_sym_224 fun _ => Nat.le_add_right _ _
  have g : AuxNs290 (fun p : ℕ × ℕ => p.1 + p.2) 0 0 fun p => p.2 := AuxNs290.self.aux_sym_224 fun _ => Nat.le_add_left _ _
  refine step 0 10 (auxDef_8503.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 20 (auxDef_10914.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 40 (auxDef_13983.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 70 (auxDef_13955.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 75 (auxDef_11931.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 70 (auxDef_4423.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 90 (auxDef_4845.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 100 (auxDef_11527.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 135 (auxDef_8945.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 1 160 (auxDef_9285.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 1 30 (auxDef_1519.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 1 50 (auxDef_8157.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 1 60 (auxDef_12701.eq_1 auxDef_8157) ?_ fun _ => ?_
  rotate_left
  refine step 1 65 (auxDef_8702.eq_1 auxDef_8157) ?_ fun _ => ?_
  rotate_left
  refine step 1 50 (auxDef_5276.eq_1 auxDef_2093) ?_ fun _ => ?_
  rotate_left
  refine step 2 225 (auxDef_5753.eq_1 auxDef_2093 auxDef_9285) ?_ fun _ => ?_
  rotate_left
  refine step 2 235 (auxDef_10204.eq_1 auxDef_2093 (auxDef_12701 auxDef_8157) (auxDef_8702 auxDef_8157) auxDef_9285) ?_ fun _ => ?_
  rotate_left
  refine step 2 255 (auxDef_11720.eq_1 auxDef_2093 (auxDef_12701 auxDef_8157) (auxDef_8702 auxDef_8157) auxDef_9285) ?_ fun _ => ?_
  rotate_left
  refine step 0 10 (auxDef_12691.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 25 (auxDef_8042.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 2 50 (auxDef_6524.eq_1 auxDef_827) ?_ fun _ => ?_
  rotate_left
  refine step 0 45 (aux_decl_993.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 40 (aux_sym_8732.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 55 (auxDef_2424.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 15 (auxDef_10994.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 2020 (auxDef_2498.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 20 (auxDef_4138.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 2030 (auxDef_2525.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 0 2050 (auxDef_12641.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 1 2065 (auxDef_1566.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step 2 2100 (auxDef_3932.eq_1 auxDef_8586) ?_ fun _ => ?_
  rotate_left
  refine step 2 2115 (aux_sym_2476.eq_1 auxDef_8586) ?_ fun _ => ?_
  rotate_left
  refine step 2 2115 (auxDef_3643.eq_1 auxDef_8586) ?_ fun _ => ?_
  rotate_left
  refine step 2 2150 (auxDef_3999.eq_1 auxDef_8586) ?_ fun _ => ?_
  rotate_left
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    try delta auxDef_13984 auxDef_6521 auxDef_79 auxDef_884 auxDef_3846 auxDef_26 auxDef_8081 auxDef_11105 auxDef_6629 auxDef_10033 auxDef_7361
    try delta auxDef_12670 auxDef_4200 auxDef_4294 auxDef_13072 aux_sym_5555 auxDef_7235 WittMvpolyNs3.bound logDef_106 auxDef_8890
    apply AuxNs290.mono
    case h =>
      repeat' with_reducible first
        | assumption | exact AuxNs290.self | exact AuxNs290.const _ | apply AuxNs290.add | apply AuxNs290.mul
        | apply AuxNs290.aux_lem_225 | apply AuxNs290.pow | apply AuxNs290.aux_decl_18 | apply AuxNs290.aux_decl_95 | apply AuxNs290.elim
        | apply AuxNs290.aux_sym_196 | (apply AuxNs290.aux_sym_387; assumption) | delta auxDef_8586 auxDef_3184 auxDef_2093
    all_goals decide

open AuxNs290 in
theorem aux_lem_29153 {z : ℕ → ℕ} {T : ℕ → ℕ → ℕ} {j c J C : ℕ} (hz : AuxNs290 (fun b => b) j c z)
    (hT : AuxNs290 (fun p : ℕ × ℕ => p.1 + p.2) J C fun p => T p.1 p.2) :
    AuxNs290 (fun p : ℕ × ℕ => p.1 + p.2) (j + J) (c + C + 6) fun p => AuxNs239.auxDef_7485 z T p.1 p.2 := by
  have f := hz.comp (self.aux_sym_224 fun p : ℕ × ℕ => Nat.le_add_right p.1 p.2)
  have t := hT.comp (u := fun p : ℕ × ℕ => (z p.1, p.2)) (f.add (self.aux_sym_224 fun p => Nat.le_add_left p.2 p.1))
  exact ((t.add (const 1)).mul f).mono (by omega) (by omega)

open AuxNs290 AuxNs239 in
theorem aux_le_lem_9970 (d n : ℕ) : auxDef_3693 d n ≤ aux_sym_8097 (100 * (d + 1)) (d + n) := by
  obtain ⟨aux_sym_5944, hH, hD, -, -, -, -, -, -, -, hF⟩ := aux_lem_15851
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := aux_lem_23751
  have hB : AuxNs290 (fun b => b) 6 130 E.aux_sym_9577 := fun _ _ _ hy hx => aux_lem_15451 hy hx
  have hK : AuxNs290 (fun b => b) 6 2510 (auxDef_10318 auxDef_8586 auxDef_12670) := by
    delta auxDef_10318 Function.comp
    exact h₀.aux_sym_387 (h₂.aux_sym_387 (h₃.aux_sym_387 h₄))
  have hG := (((((hD.add aux_sym_5944).add hH).add aux_lem_18344).add (hK.comp hF)).add
    ((const 100).mul (aux_lem_225 (e := 5) (self.add (const 1))))).aux_sym_39
  have hT := (const 2).mul (aux_lem_29153 hF (aux_lem_29153 h₄ (aux_lem_29153 h₃ (aux_lem_29153 h₂
    (T := fun g m => (E.aux_sym_9577 (auxDef_13984 auxDef_827 g m) + 1) * auxDef_13984 auxDef_827 g m) (((hB.aux_sym_387 h₁).add (const 1)).mul h₁)))))
  have h := aux_lem_15675 (T := fun b m => 2 * auxDef_7485 auxDef_7229 (auxDef_13872 E.aux_sym_9577 auxDef_8586 auxDef_12670) b m)
    (hG.mono (by decide) (by decide)) (hT.mono (by decide) (by decide)) d 0 (d + n + 20) (d + 2 * n + 5) (by omega)
    (aux_lem_13695 (a := d + 2 * n + 5) (by
      have : d + n < 2 ^ (d + n) := Nat.lt_two_pow_self
      rw [add_zero, pow_add]
      omega))
  have e : 100 * (d + 1) = 0 + (96 * d + 21) + 2 + (4 * d + 77) := by ring
  rw [e]
  exact (le_trans h (aux_lem_28060 (0 + (96 * d + 21) + 2) (by omega))).trans (aux_le_lem_7344 _ _ _)

end aux_sym_5167.aux_sym_10678.AuxNs6786

theorem aux_sym_5167.aux_sym_10678.aux_lem_19537 : aux_sym_4157.auxDef_3302 := fun d n F _ _ hF x h0 h1 =>
  (aux_lem_19133 d n F hF x h0 h1).trans (add_le_add le_rfl (Nat.cast_le.2 (AuxNs6786.aux_le_lem_9970 d n)))
