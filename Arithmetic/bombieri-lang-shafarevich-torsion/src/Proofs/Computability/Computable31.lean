module
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly78
public import Proofs.General.AuxLeLemmas21

@[expose] public section

namespace aux_sym_5167.AuxNs2876
open aux_sym_5167.V.aux_sym_7037

def auxDef_4337 : ℕ → ℕ := fun b => (b + 2) ^ (b + 2)

theorem aux_lem_24964 : aux_sym_8606 auxDef_4337 :=
  ⟨fun a b h => (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega)),
    fun _ => le_rfl⟩

theorem computable_lem_645 : Computable auxDef_4337 := by
  have aux_sym_5406 : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have aux_sym_1264 : Primrec fun b : ℕ => b + 2 := Primrec.nat_add.comp Primrec.id (Primrec.const 2)
  exact (aux_sym_5406.comp aux_sym_1264 aux_sym_1264).to_comp

theorem computable_lem_103 (h : computableDef_3) : Computable auxDef_11990 := by
  have hi : ∀ i, Computable (aux_sym_1727^[i] auxDef_4337) := fun i => by
    induction i with
    | zero => exact computable_lem_645
    | succ i ih => rw [Function.iterate_succ_apply']; exact h _ ih
  exact hi 6

theorem aux_eq_lem_12176 : auxDef_11990 = aux_sym_1727 (aux_sym_1727 (aux_sym_1727^[4] auxDef_4337)) := by
  change aux_sym_1727^[4 + 1 + 1] auxDef_4337 = _
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply']

theorem aux_le_lem_1409 (m n b : ℕ) : (ack m)^[n] b ≤ ack (m + 1) (n + b) := by
  induction n with
  | zero => simpa using (lt_ack_right _ _).le
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.add_right_comm, ack_succ_succ]
    exact ack_mono_right m ih

theorem aux_le_lem_7772 {m : ℕ} (hm : 3 ≤ m) (x : ℕ) : 8 * 2 ^ x ≤ ack m x + 3 := by
  have h := ack_mono_left x hm
  have h₀ : 0 < 2 ^ x := Nat.two_pow_pos x
  simp only [ack_three, pow_add] at h
  omega

theorem aux_le_lem_2857 {G : ℕ → ℕ} {m : ℕ} (hm : 4 ≤ m) (hG : ∀ b, G b ≤ (ack m)^[5] b) (b : ℕ) :
    aux_sym_1727 G b ≤ (ack (m + 1))^[5] b := by
  have iter : ∀ n, G^[n] b ≤ ack (m + 1) (5 * n + b) := fun n => by
    refine le_trans (((ack_mono_right m).iterate 5).le_iterate_of_le hG n b) ?_
    rw [← Function.iterate_mul]
    exact aux_le_lem_1409 m _ b
  have mono := ack_mono_right (m + 1)
  have h₁ : b + 6 ≤ ack (m + 1) b := by have := add_add_one_le_ack (m + 1) b; omega
  have h₂ : 5 * 99 + b ≤ ack (m + 1) (ack (m + 1) b) := by
    have h₃ := aux_le_lem_7772 (m := m + 1) (by omega) (b + 6)
    have h₄ : b < 2 ^ b := Nat.lt_two_pow_self
    have h₅ := mono h₁
    rw [pow_add] at h₃
    omega
  have h₆ := (iter 99).trans (mono h₂)
  have h₇ : b ≤ ack (m + 1) (ack (m + 1) (ack (m + 1) b)) :=
    le_trans (by omega) (lt_ack_right (m + 1) (ack (m + 1) (ack (m + 1) b))).le
  refine (iter _).trans (mono ?_)
  change _ ≤ ack (m + 1) (ack (m + 1) (ack (m + 1) (ack (m + 1) b)))
  generalize ack (m + 1) (ack (m + 1) (ack (m + 1) b)) = M at h₆ h₇ ⊢
  have h₈ := aux_le_lem_7772 (m := m + 1) (by omega) M
  have h₉ : M < 2 ^ M := Nat.lt_two_pow_self
  omega

theorem aux_le_lem_872 {G : ℕ → ℕ} (hG : ∀ b, G b ≤ (ack 4)^[5] b) (i b : ℕ) : aux_sym_1727^[i] G b ≤ (ack (4 + i))^[5] b := by
  induction i generalizing b with
  | zero => exact hG b
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact aux_le_lem_2857 (by omega) ih b

theorem aux_eq_lem_10193 (n : ℕ) : ack 3 n + 3 = 2 ^ (n + 3) := by
  have h : 2 ^ 3 ≤ 2 ^ (n + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [ack_three]
  norm_num at h
  omega

theorem aux_le_lem_2620 (b : ℕ) : auxDef_4337 b ≤ (ack 4)^[5] b := by
  have hx : b + 2 < 2 ^ (b + 2) := Nat.lt_two_pow_self
  have h₁ : auxDef_4337 b ≤ 2 ^ 2 ^ (2 * b + 4) :=
    calc (b + 2) ^ (b + 2) ≤ (2 ^ (b + 2)) ^ (b + 2) := Nat.pow_le_pow_left hx.le _
      _ = 2 ^ ((b + 2) * (b + 2)) := by rw [← pow_mul]
      _ ≤ 2 ^ 2 ^ (2 * b + 4) := Nat.pow_le_pow_right (by norm_num) <|
        calc (b + 2) * (b + 2) ≤ 2 ^ (b + 2) * 2 ^ (b + 2) := Nat.mul_le_mul hx.le hx.le
          _ = 2 ^ (2 * b + 4) := by rw [← pow_add]; ring_nf
  have h₂ : 2 ^ 2 ^ (2 * b + 4) = ack 3 (ack 3 (2 * b + 1)) + 3 := by
    rw [aux_eq_lem_10193, aux_eq_lem_10193]
  have h₃ : ack 3 (ack 3 (2 * b + 1)) ≤ ack 4 (2 * b + 3) := by
    have h := aux_le_lem_1409 3 2 (2 * b + 1)
    rw [show 2 + (2 * b + 1) = 2 * b + 3 by ring] at h
    exact h
  have h₄ : ack 4 (2 * b + 3) + 3 ≤ ack 4 (2 * b + 4) := by
    have h : ack 4 (2 * b + 4) = ack 3 (ack 4 (2 * b + 3)) := ack_succ_succ 3 (2 * b + 3)
    have h' := add_add_one_le_ack 3 (ack 4 (2 * b + 3))
    omega
  have h₅ : 2 * b + 4 ≤ ack 4 b := by
    have h := aux_eq_lem_10193 b
    have h' : ack 3 b ≤ ack 4 b := ack_mono_left b (by norm_num)
    have hb : b < 2 ^ b := Nat.lt_two_pow_self
    have e : 2 ^ (b + 3) = 2 ^ b * 8 := by rw [pow_add]; norm_num
    omega
  have h₆ : ack 4 (ack 4 b) ≤ (ack 4)^[5] b :=
    calc ack 4 (ack 4 b) = (ack 4)^[2] b := rfl
      _ ≤ (ack 4)^[2] ((ack 4)^[3] b) :=
        (ack_mono_right 4).iterate 2 (Function.id_le_iterate_of_id_le (fun x => (lt_ack_right 4 x).le) 3 b)
      _ = (ack 4)^[5] b := by rw [← Function.iterate_add_apply]
  have h₇ := ack_mono_right 4 h₅
  omega

theorem aux_le_lem_3725 (g : ℕ) : auxDef_11990 g ≤ ack 11 (g + 5) := by
  rw [Nat.add_comm]
  exact (aux_le_lem_872 aux_le_lem_2620 6 g).trans (aux_le_lem_1409 10 5 g)

theorem aux_lem_27563 (aux_sym_6890 : auxDef_5079) (aux_sym_4355 : AuxNs6186) (aux_sym_5334 : mvpolyMatrixFinsetDef_2)
    (aux_sym_3471 : auxDef_5347) (aux_sym_711 : auxDef_10242) (aux_sym_3698 : auxDef_8477)
    (aux_sym_10655 : auxDef_5267) (aux_sym_9151 : auxDef_14065) (aux_sym_8174 : auxDef_5205)
    (aux_sym_8441 : auxDef_12706) (aux_sym_5022 : auxDef_9364) (aux_sym_9067 : AuxNs3488) (aux_sym_6620 : auxDef_14104)
    (aux_sym_7686 : auxDef_4578) (aux_sym_8439 : auxDef_2611) (aux_sym_11021 : auxDef_11532)
    (aux_sym_2647 : AuxNs691) (aux_sym_5921 : auxDef_5113) (aux_sym_7412 : auxDef_12797)
    (aux_sym_10476 : auxDef_14124) (aux_sym_6702 : AuxNs2456) (aux_sym_3840 : auxDef_441)
    (aux_sym_10161 : auxDef_4908) (aux_sym_1405 : auxDef_11584) (aux_sym_7673 : mvpolyTraceLocalizationDef)
    (aux_sym_10626 : mvpolySubalgebraDef_3) (aux_sym_466 : mvpolySubmoduleLinIndepDef) (aux_sym_2995 : auxDef_1650)
    (aux_sym_1835 : auxDef_6484) (aux_sym_4297 : auxDef_14091) (aux_sym_6515 : auxDef_12454)
    (aux_sym_8239 : auxDef_3215) (size : ∀ G G', AuxNs156 3 G G' → AuxNs32.AuxNs263 G')
    (aux_sym_1864 : AuxNs32.auxDef_12386) (aux_sym_1529 : computableDef_3) : AuxNs210 := by
  have h_step_34604 : mvpolyMatrixCardDef_8 := aux_sym_711 (aux_sym_3471 aux_sym_6890 aux_sym_4355 aux_sym_5334)
  have h₀ : aux_sym_8606 auxDef_4337 := aux_lem_24964
  have key : ∀ S, aux_sym_8606 S → AuxNs5983 S AuxNs6858 → AuxNs5983 S AuxNs291 → AuxNs5983 S sumDef_178 →
      AuxNs5983 (aux_sym_1727 (aux_sym_1727 S)) fun G => AuxNs6858 G ∧ AuxNs403 G ∧ AuxNs934 G := by
    intro S hS sizes degrees h_step_14602
    have step : ∀ {Q : (ℕ → ℕ) → Prop} (i : ℕ), (∀ G', Lift (S^[99 ^ i]) G' → Q G') →
        AuxNs5983 (S^[99 ^ (i + 1)]) Q := fun i h G' hG' => h G' (hS.aux_sym_1034 i hG')
    have aux_sym_2072 : ∀ {A : (ℕ → ℕ) → Prop} {j : ℕ} (i : ℕ), AuxNs5983 (S^[99 ^ j]) A → j ≤ i → A (S^[99 ^ i]) :=
      fun i h hji => h _ fun b => hS.aux_sym_10940 hji b
    have up : ∀ {A : (ℕ → ℕ) → Prop} {j : ℕ} (i : ℕ), AuxNs5983 (S^[99 ^ j]) A → j ≤ i → AuxNs5983 (S^[99 ^ i]) A :=
      fun i h hji G hG => h G fun b => (hS.aux_sym_10940 hji b).trans (hG b)
    have h_step_26012 : AuxNs5983 (S^[99 ^ 0]) AuxNs6858 := fun G hG => sizes G fun b => by simpa using hG b
    have h_step_36528 : AuxNs5983 (S^[99 ^ 0]) AuxNs291 := fun G hG => degrees G fun b => by simpa using hG b
    have h_step_44892 : AuxNs5983 (S^[99 ^ 0]) sumDef_178 := fun G hG =>
      h_step_14602 G fun b => by simpa using hG b
    have h_step_19305 : AuxNs5983 (S^[99 ^ 1]) fun G => mvpolyMatrixDef_15 G fun Λ _ => IsField Λ :=
      step 0 fun G' h => aux_sym_10655 h_step_34604 _ G' h (aux_sym_2072 0 h_step_36528 le_rfl)
    have solve : AuxNs5983 (S^[99 ^ 1]) auxDef_46 :=
      step 0 fun G' h => aux_sym_8441 h_step_34604 _ G' h (aux_sym_2072 0 h_step_36528 le_rfl)
    have saturation : AuxNs5983 (S^[99 ^ 1]) auxDef_95 :=
      step 0 fun G' h => aux_sym_9067 h_step_34604 _ G' h (aux_sym_2072 0 h_step_36528 le_rfl)
    have h_step_15971 : AuxNs5983 (S^[99 ^ 1]) mvpolyIdealCardDef :=
      step 0 fun G' h => aux_sym_8439 h_step_34604 _ G' h (aux_sym_2072 0 h_step_36528 le_rfl)
    have h_step_31665 : AuxNs5983 (S^[99 ^ 1]) intermediateFieldSumDef_2 := step 0 fun G' h =>
      aux_sym_6515 _ G' h (aux_sym_2072 0 h_step_26012 le_rfl).1.2.1 (aux_sym_2072 0 h_step_26012 le_rfl).1.2.2.2.1
    have h_step_28262 : AuxNs5983 (S^[99 ^ 1]) mvpolyCardAevalDef := step 0 fun G' h => aux_sym_8239 _ G' h
    have aux_sym_1987 : AuxNs5983 (S^[99 ^ 2]) auxDef_520 := step 1 fun G' h =>
      aux_sym_2647 _ G' h (aux_sym_2072 1 h_step_26012 (by norm_num)) (aux_sym_2072 1 h_step_44892 (by norm_num))
        (aux_sym_2072 1 h_step_31665 le_rfl) (aux_sym_2072 1 h_step_28262 le_rfl)
    have aux_sym_9165 : AuxNs5983 (S^[99 ^ 1]) AuxNs5668 :=
      step 0 fun G' h => aux_sym_7412 _ G' h (aux_sym_2072 0 h_step_26012 le_rfl)
    have aux_sym_8042 : AuxNs5983 (S^[99 ^ 2]) mvpolyMatrixDef :=
      step 1 fun G' h => aux_sym_9151 _ G' h (aux_sym_2072 1 h_step_19305 le_rfl)
    have aux_sym_8135 : AuxNs5983 (S^[99 ^ 2]) auxDef_4815 := step 1 fun G' h => aux_sym_5022 _ G' h (aux_sym_2072 1 solve le_rfl)
    have syzygies : AuxNs5983 (S^[99 ^ 3]) auxDef_2331 :=
      step 2 fun G' h => aux_sym_8174 _ G' h (aux_sym_2072 2 h_step_19305 (by norm_num)) (aux_sym_2072 2 aux_sym_8042 le_rfl)
    have h_step_44480 : AuxNs5983 (S^[99 ^ 3]) mvpolyPolyComplexDef_35 :=
      step 2 fun G' h => aux_sym_10161 _ G' h (aux_sym_2072 2 aux_sym_8135 le_rfl)
    have h_step_45643 : AuxNs5983 (S^[99 ^ 4]) mvpolyMatrixIdealDef :=
      step 3 fun G' h => aux_sym_6620 _ G' h (aux_sym_2072 3 syzygies le_rfl)
    have regular : AuxNs5983 (S^[99 ^ 5]) AuxNs315 :=
      step 4 fun G' h => aux_sym_7686 _ G' h (aux_sym_2072 4 h_step_45643 le_rfl) (aux_sym_2072 4 solve (by norm_num))
    have aux_sym_10633 : AuxNs5983 (S^[99 ^ 5]) AuxNs6103 := step 4 fun G' h => aux_sym_11021 _ G' h (aux_sym_2072 4 h_step_45643 le_rfl)
    have linear : AuxNs5983 (S^[99 ^ 5]) AuxNs403 := fun G hG =>
      ⟨up 5 syzygies (by norm_num) G hG, up 5 aux_sym_8042 (by norm_num) G hG, up 5 solve (by norm_num) G hG,
        up 5 aux_sym_8135 (by norm_num) G hG, up 5 saturation (by norm_num) G hG, up 5 h_step_45643 (by norm_num) G hG,
        regular G hG, up 5 h_step_15971 (by norm_num) G hG, aux_sym_10633 G hG⟩
    have relations : AuxNs5983 (S^[99 ^ 6]) AuxNs110 :=
      step 5 fun G' h => aux_sym_5921 _ G' h (aux_sym_2072 5 linear le_rfl) (aux_sym_2072 5 aux_sym_1987 (by norm_num))
    have aux_sym_7810 : AuxNs5983 (S^[99 ^ 7]) AuxNs112 := step 6 fun G' h =>
      aux_sym_10476 _ G' h (aux_sym_2072 6 linear (by norm_num)) (aux_sym_2072 6 relations le_rfl) (aux_sym_2072 6 aux_sym_9165 (by norm_num))
    have kernel : AuxNs5983 (S^[99 ^ 7]) auxDef_277 := step 6 fun G' h =>
      aux_sym_6702 _ G' h (aux_sym_2072 6 linear (by norm_num)) (aux_sym_2072 6 relations le_rfl) (aux_sym_2072 6 aux_sym_9165 (by norm_num))
    have h_step_42003 : AuxNs5983 (S^[99 ^ 7]) auxDef_8685 := step 6 fun G' h =>
      aux_sym_3840 _ G' h (aux_sym_2072 6 linear (by norm_num)) (aux_sym_2072 6 relations le_rfl)
    have h_step_40350 : AuxNs5983 (S^[99 ^ 8]) mvpolyPolyIdealDef_8 := step 7 fun G' h =>
      aux_sym_1405 _ G' h (aux_sym_2072 7 h_step_26012 (by norm_num)) (aux_sym_2072 7 linear (by norm_num))
        (aux_sym_2072 7 aux_sym_1987 (by norm_num)) (aux_sym_2072 7 relations (by norm_num)) (aux_sym_2072 7 aux_sym_7810 le_rfl)
        (aux_sym_2072 7 h_step_44480 (by norm_num))
    have h_step_17487 : AuxNs5983 (S^[99 ^ 8]) mvpolySubmoduleSubringDef := step 7 fun G' h =>
      aux_sym_2995 aux_sym_7673 _ G' h (aux_sym_2072 7 h_step_26012 (by norm_num)) (aux_sym_2072 7 kernel le_rfl)
    have below : ∀ {A : (ℕ → ℕ) → Prop} {j : ℕ}, AuxNs5983 (S^[99 ^ j]) A → j ≤ 99 → A (aux_sym_1727 S) :=
      fun h hj => h _ fun b => hS.aux_sym_1554 hj b
    have closure : AuxNs5983 (aux_sym_1727 (aux_sym_1727 S)) AuxNs101 := fun G hG =>
      aux_sym_1835 aux_sym_10626 aux_sym_466 (aux_sym_1727 S) G ⟨hS.aux_sym_1727, hG⟩ (below h_step_26012 (by norm_num))
        (below aux_sym_1987 (by norm_num)) (below h_step_17487 (by norm_num))
    have top : ∀ {A : (ℕ → ℕ) → Prop} {j : ℕ}, AuxNs5983 (S^[99 ^ j]) A → j ≤ 99 → AuxNs5983 (aux_sym_1727 (aux_sym_1727 S)) A :=
      fun h hj G hG => h G fun b => ((hS.aux_sym_1554 hj b).trans (hS.aux_sym_1727.aux_sym_5424 b)).trans (hG b)
    exact fun G hG => ⟨top h_step_26012 (by norm_num) G hG, top linear (by norm_num) G hG,
      ⟨top relations (by norm_num) G hG, top aux_sym_7810 (by norm_num) G hG, top kernel (by norm_num) G hG,
        top h_step_42003 (by norm_num) G hG, top h_step_40350 (by norm_num) G hG, closure G hG⟩⟩
  have h_step_34103 := size auxDef_4337 (aux_sym_1727^[3] auxDef_4337) ⟨h₀, fun _ => le_rfl⟩
  have sizes : AuxNs5983 (aux_sym_1727^[4] auxDef_4337) AuxNs6858 := fun G hG => by
    refine ⟨size auxDef_4337 G ⟨h₀, fun b => (h₀.aux_sym_4452 3 1 b).trans (hG b)⟩,
      aux_sym_1864 (aux_sym_1727^[3] auxDef_4337) G ⟨h₀.aux_sym_9103 3, fun b => ?_⟩ h_step_34103.1 h_step_34103.2.2.2.1⟩
    rw [Function.iterate_one, ← Function.iterate_succ_apply' aux_sym_1727 3 auxDef_4337]
    exact hG b
  have degrees : AuxNs5983 (aux_sym_1727^[4] auxDef_4337) AuxNs291 := fun G hG =>
    aux_sym_3698 (aux_sym_1727^[3] auxDef_4337) G ⟨h₀.aux_sym_9103 3, fun b => by
      rw [Function.iterate_one, ← Function.iterate_succ_apply' aux_sym_1727 3 auxDef_4337]
      exact hG b⟩
  have h_step_14602 : AuxNs5983 (aux_sym_1727^[4] auxDef_4337) sumDef_178 := fun G hG =>
    aux_sym_4297 (aux_sym_1727^[3] auxDef_4337) G ⟨h₀.aux_sym_9103 3, fun b => by
      rw [Function.iterate_one, ← Function.iterate_succ_apply' aux_sym_1727 3 auxDef_4337]
      exact hG b⟩ h_step_34103.1 h_step_34103.2.2.2.1
  refine ⟨h_step_34604, ?_, computable_lem_103 aux_sym_1529, aux_le_lem_3725, ?_⟩ <;> rw [aux_eq_lem_12176]
  · exact (h₀.aux_sym_9103 4).aux_sym_1727.aux_sym_1727
  · exact key _ (h₀.aux_sym_9103 4) sizes degrees h_step_14602

end aux_sym_5167.AuxNs2876
