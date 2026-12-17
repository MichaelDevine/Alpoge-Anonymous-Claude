module

public import Proofs.Finset.FinsetCardOptionLe2

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs5211
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
noncomputable section
attribute [local instance] Val.aux_sym_209

variable {R X aux_sym_8743 V : Type} [Fintype X] [Fintype aux_sym_8743] [Fintype V] {J γ : ℕ}

lemma aux_iff_lem_1188 {S : aux_sym_8743 → Prop} {n : ℕ} (h : aux_decl_458 S ≤ n) (j : aux_sym_8743) :
    S j ↔ ∃ s : Fin n, aux_decl_87 S s = some j := by
  exact ⟨fun hj => ⟨⟨_, (aux_lt_lem_1161 hj).trans_le h⟩, aux_iff_lem_756.2 ⟨hj, rfl⟩⟩, fun ⟨_, e⟩ => (aux_iff_lem_756.1 e).1⟩

lemma aux_eq_lem_4342 {S : aux_sym_8743 → Prop} {i i' : ℕ} {j : aux_sym_8743} (h : aux_decl_87 S i = some j)
    (h' : aux_decl_87 S i' = some j) : i = i' := by
  exact (aux_iff_lem_756.1 h).2.symm.trans (aux_iff_lem_756.1 h').2

def AuxNs2627 (γ : ℕ) (ac : Bool → aux_sym_8743 → Prop) (j : ℕ) : Prop := ∀ b, aux_decl_458 (ac b) ≤ 2 ^ j * cond b 1 γ
def AuxNs2220 (γ : ℕ) (ac : X → Bool → aux_sym_8743 → Prop) (j : ℕ) (v : X) : Prop :=
  AuxNs2627 γ (ac v) j ∧ (j = 0 ∨ ¬ AuxNs2627 γ (ac v) (j - 1))
def aux_sym_2516 (γ : ℕ) (ac : X → Bool → aux_sym_8743 → Prop) (Pl : Fin (J + 1) → Type) [∀ j, Fintype (Pl j)]
    (p : Σ j, Pl j) :
    Option X := aux_decl_87 (AuxNs2220 γ ac p.1) (Fintype.equivFin _ p.2)

lemma AuxNs2627.mono {ac : Bool → aux_sym_8743 → Prop} {i j : ℕ} (H : AuxNs2627 γ ac i) (h : i ≤ j) : AuxNs2627 γ ac j := by
  exact fun b => (H b).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos h))

variable {ac : X → Bool → aux_sym_8743 → Prop} {Pl : Fin (J + 1) → Type} [∀ j, Fintype (Pl j)]

lemma AuxNs2220.aux_lem_392 {i j : ℕ} {v : X} (hi : AuxNs2220 γ ac i v) (hj : AuxNs2220 γ ac j v) : i = j := by
  by_contra aux_sym_8036
  rcases Nat.lt_or_gt_of_ne aux_sym_8036 with l | l
  · exact hj.2.resolve_left (by omega) (hi.1.mono (by omega))
  · exact hi.2.resolve_left (by omega) (hj.1.mono (by omega))

lemma exists_of_card_lem_7 (hγ : 1 ≤ γ) (h1 : card aux_sym_8743 ≤ 2 ^ J) (v : X) : ∃ j : Fin (J + 1), AuxNs2220 γ ac j v := by
  have aux_sym_5952 : AuxNs2627 γ (ac v) J := fun b =>
    (card_le_univ _).trans (h1.trans (Nat.le_mul_of_pos_right _ (by cases b <;> simp; omega)))
  refine ⟨⟨Nat.find ⟨J, aux_sym_5952⟩, Nat.lt_succ_of_le (Nat.find_min' _ aux_sym_5952)⟩, Nat.find_spec ⟨J, aux_sym_5952⟩, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find ⟨J, aux_sym_5952⟩) with h | h
  exacts [.inl h, .inr (Nat.find_min _ (Nat.sub_lt h one_pos))]

lemma AuxNs2220.aux_sym_7415 {j : ℕ} {v : X} (h : AuxNs2220 γ ac j v) :
    2 ^ j * γ ≤ 2 * (γ * (1 + aux_decl_458 (ac v true)) + aux_decl_458 (ac v false)) := by
  obtain ⟨h1, h | h⟩ := h
  · subst h; simp; nlinarith
  cases j with
  | zero => exact absurd h1 h
  | succ k =>
    simp only [AuxNs2627, not_forall, not_le, Nat.add_sub_cancel] at h
    obtain ⟨_ | _, h⟩ := h <;> simp [pow_succ] at h ⊢ <;> nlinarith

lemma sum_le_lem_79 (j : ℕ) :
    aux_decl_458 (AuxNs2220 γ ac j) * (2 ^ j * γ) ≤ 2 * ∑ v, (γ * (1 + aux_decl_458 (ac v true)) + aux_decl_458 (ac v false)) := by
  unfold aux_decl_458
  rw [card_eq_sum_ones, sum_mul, mul_sum]
  simp only [one_mul]
  exact (sum_le_sum fun v aux_sym_6589 => AuxNs2220.aux_sym_7415 (by simpa using aux_sym_6589)).trans
    (sum_le_sum_of_subset (filter_subset _ _))

lemma aux_le_lem_8811 {p : Σ j, Pl j} {v : X} (h : aux_sym_2516 γ ac Pl p = some v) (b : Bool) :
    aux_decl_458 (ac v b) ≤ 2 ^ p.1.1 * cond b 1 γ := by
  exact (aux_iff_lem_756.1 h).1.1 b

lemma eq_of_card_sum_lem (hγ : 1 ≤ γ) (h1 : card aux_sym_8743 ≤ 2 ^ J)
    (h3 : ∀ j, 2 * ∑ v, (γ * (1 + aux_decl_458 (ac v true)) + aux_decl_458 (ac v false)) ≤ card (Pl j) * (2 ^ j.1 * γ))
    (v : X) :
    ∃! p, aux_sym_2516 γ ac Pl p = some v := by
  obtain ⟨j, hj⟩ := exists_of_card_lem_7 (ac := ac) hγ h1 v
  have hc := Nat.le_of_mul_le_mul_right ((sum_le_lem_79 j).trans (h3 j))
    (Nat.mul_pos (Nat.two_pow_pos _) hγ)
  refine ⟨⟨j, (Fintype.equivFin _).symm ⟨_, (aux_lt_lem_1161 hj).trans_le hc⟩⟩, aux_iff_lem_756.2 ⟨hj, by simp⟩, ?_⟩
  rintro ⟨j', x⟩ h
  obtain rfl := Fin.ext (AuxNs2220.aux_lem_392 (aux_iff_lem_756.1 h).1 hj)
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
  exact (Fintype.equivFin _).injective (Fin.ext (by simpa using (aux_iff_lem_756.1 h).2.symm))

set_option maxHeartbeats 2000000 in
lemma of_card_lem_44 {N q σ : ℕ} [Fact (2 ≤ q)] (ac : (R → F) → X → Bool → aux_sym_8743 → Prop)
    (aux_sym_2124 : (R → F) → X → aux_sym_8743 → V → F)
    (ha : ∀ v b j, aux_sym_6047 q fun κ (_ : Unit) => aux_sym_294 (ac κ v b j))
    (aux_sym_6589 : ∀ v j k, aux_sym_6047 q fun κ (_ : Unit) => aux_sym_2124 κ v j k)
    (Pl : Fin (J + 1) → Type) [∀ j, Fintype (Pl j)] (hγ : 1 ≤ γ) (h1 : card aux_sym_8743 ≤ 2 ^ J)
    (h2 : ∀ j, card (Pl j) ≤ N)
    (h4 : card X ≤ N) (h5 : 2 ^ J * γ + 1 ≤ q) (aux_sym_10106 : card V ≤ q) (h7 : σ ≤ q) (h_step_21241 : 10 ^ 5 ≤ q)
    (h_step_256 : 2 * N ≤ 2 ^ σ) (h_step_42554 : 2 * (2 ^ J * γ + 1) ≤ 2 ^ σ) :
    aux_sym_6047 (N * q ^ 100) fun κ (y : (Σ j, Pl j) × Bool × Fin (2 ^ J * γ + 1) × V) =>
      (aux_sym_2516 γ (ac κ) Pl y.1).elim 0 fun v =>
        (aux_decl_87 (ac κ v y.2.1) y.2.2.1).elim 0 (aux_sym_2124 κ v) y.2.2.2 := by
  have h_step_46257 : 100000 ≤ q := by simpa using h_step_21241
  have hn : 2 ^ J ≤ 2 ^ J * γ := Nat.le_mul_of_pos_right _ hγ
  have aux_sym_5952 : J < 2 ^ J := Nat.lt_two_pow_self
  have aux_sym_3024 : ∀ m, m ≤ J → ∀ b,
      (Fin.ofNat (2 ^ J * γ + 1) (2 ^ m * cond b 1 γ) : ℕ) = 2 ^ m * cond b 1 γ := fun m h b =>
    Nat.mod_eq_of_lt (by
      have := Nat.mul_le_mul (aux_decl_287 h) (show cond b 1 γ ≤ γ by cases b <;> simp [hγ]); omega)
  have aux_sym_10825 := aux_sym_6047.aux_decl_424 (s := q) (g := fun κ (t : X × aux_sym_8743 × (Bool ⊕ Option V)) =>
      t.2.2.elim (fun b => aux_sym_294 (ac κ t.1 b t.2.1)) fun (o : Option V) =>
        o.elim 1 (aux_sym_2124 κ t.1 t.2.1)) fun
    | (v, j, .inl b) => ha v b j
    | (_, _, .inr none) => (aux_sym_6047.card_lem_14 (ι := R) (κ := Empty) nofun fun _ => 1).le (by simp; omega)
        fun _ => rfl
    | (v, j, .inr (some k)) => aux_sym_6589 v j k
  have aux_sym_8878 := aux_sym_6047.aux_decl_424 fun t : (X × Fin (J + 1)) ⊕ (X × Bool) × Fin (2 ^ J * γ + 1) × Option V =>
    aux_sym_6047.card_lem_14 (t.elim (fun vj e => ((vj.1, e.1),
      Fin.ofNat (2 ^ J * γ + 1) (2 ^ cond e.2 vj.2.1 (vj.2.1 - 1) * cond e.1 1 γ), none))
      fun p _ => p)
      (t.elim (fun vj y => aux_sym_294 ((∀ b, y (b, true) = 0) ∧ (vj.2.1 = 0 ∨ ¬ ∀ b, y (b, false) = 0)))
        fun _ y => y (true, true))
  have aux_sym_6404 := aux_sym_6047.aux_decl_424 fun y : (Σ j, Pl j) × Bool × Fin (2 ^ J * γ + 1) × V =>
    aux_sym_6047.card_lem_14 (fun _ : Unit => (y.1.1, (Fintype.equivFin _ y.1.2).castLE (h2 _), y.2)) fun z => z ()
  refine ((((aux_sym_10825.comp (aux_sym_6047.aux_decl_151 fun vb : X × Bool => aux_sym_6047.aux_decl_384 (V := Option V) (σ := σ)
    (n := 2 ^ J * γ + 1) (by omega) (fun j => (vb.1, j, .inl vb.2)) fun j o =>
    (vb.1, j, .inr o))).comp
    aux_sym_8878).comp (aux_sym_6047.aux_decl_151 fun j : Fin (J + 1) => aux_sym_6047.aux_decl_384 (V := Bool × Fin (2 ^ J * γ + 1) × V) (σ := σ)
    (n := N) (by omega) (fun v => .inl (v, j)) fun v t => .inr ((v, t.1), t.2.1, some t.2.2))).comp
    aux_sym_6404).le ?_ ?_
  · have h_step_53014 : J + 1 ≤ q := by omega
    have hs : ∑ j, card (Pl j) ≤ N * q ^ 1 :=
      (sum_le_sum fun j _ => h2 j).trans (by simp; nlinarith)
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_sigma, Fintype.card_unit, Nat.reducePow, Nat.reduceMul] at hs ⊢
    generalize ∑ j, card (Pl j) = P at hs ⊢
    have h_step_55217 : card aux_sym_8743 ≤ q := by omega
    generalize 2 ^ J * γ = g at h5 ⊢
    have one : 1 ≤ q ^ 1 := aux_le_lem_6887 (by omega)
    have aux_sym_1492 : 2 ≤ q ^ 1 := aux_le_lem_6887 (by omega)
    have h_step_3515 : g + 1 ≤ q ^ 1 := aux_le_lem_6887 h5
    have aux_sym_7157 : J + 1 ≤ q ^ 1 := aux_le_lem_6887 h_step_53014
    have aux_sym_4065 : 100000 ≤ q ^ 1 := aux_le_lem_6887 h_step_46257
    have h_step_39774 := aux_sym_7340 (aux_le_lem_6887 aux_sym_10106) one
    have aux_sym_6561 := aux_sym_7340 (aux_le_lem_6887 h7) one
    have h_step_25652 := aux_lem_1546 aux_sym_1492 (aux_lem_1546 h_step_3515 (aux_le_lem_6887 aux_sym_10106))
    have h_step_24124 := aux_lem_1546 (aux_le_lem_6887 h_step_55217) (aux_sym_7340 aux_sym_1492 h_step_39774)
    have nN : N ≤ N * q ^ 0 := aux_sym_6918 le_rfl
    have aux_sym_10766 : card X ≤ N * q ^ 0 := aux_sym_6918 h4
    have h_step_20326 := aux_sym_4977 aux_sym_10766 aux_sym_1492
    have aux_sym_10729 := aux_sym_4977 aux_sym_10766 aux_sym_7157
    have aux_sym_7296 := aux_sym_4977 h_step_20326 (aux_lem_1546 h_step_3515 h_step_39774)
    exact aux_le_lem_186 (aux_le_lem_2300 (aux_sym_8017 (aux_sym_4977 nN h_step_25652) aux_sym_7157) (aux_le_lem_2300 (aux_le_lem_2300 (aux_le_lem_2300 aux_sym_10729 aux_sym_7296) (aux_le_lem_2300 (aux_le_lem_2300 aux_sym_7296 (aux_le_lem_2300 (aux_le_lem_2300 (aux_sym_4977 aux_sym_10766 h_step_24124)
      (aux_le_lem_2300 (aux_sym_4977 (aux_sym_4977 aux_sym_10766 h_step_24124) (aux_le_lem_6887 le_rfl)) (aux_sym_4977 h_step_20326 (aux_lem_1546 (aux_lem_1546 (aux_lem_1546 aux_sym_4065 (aux_sym_7340 (aux_le_lem_6887 h_step_55217) h_step_3515))
      (aux_sym_7340 (aux_sym_7340 h_step_39774 (aux_le_lem_6887 h7)) one)) (aux_le_lem_9658 2 aux_sym_6561))))) (aux_sym_4977 (aux_le_lem_2300 aux_sym_10729 aux_sym_7296) (aux_le_lem_6887 (by omega)))))
      (aux_sym_8017 (aux_sym_4977 (aux_sym_4977 (aux_sym_8017 (aux_le_lem_2300 aux_sym_10766 nN) aux_sym_4065) (aux_sym_7340 (aux_sym_7340 h_step_25652 (aux_le_lem_6887 h7)) one)) (aux_le_lem_9658 2 aux_sym_6561)) aux_sym_7157)))
      (aux_sym_4977 (aux_sym_4977 hs h_step_25652) (aux_le_lem_6887 (by omega))))) (by omega)
  intro κ; funext y; obtain ⟨⟨j, x⟩, b, i, k⟩ := y
  have e1 : ∀ {α β : Type} (o : Option α) (f : α → β → F) (w : β),
      (o.elim 0 f) w = o.elim 0 (f · w) := fun o _ _ => by cases o <;> rfl
  have e2 : ∀ {α : Type} (o : Option α), (o.elim 0 fun _ => (1 : F)) = 0 ↔ o = none := fun o => by
    cases o <;> simp
  have hj : j.1 ≤ J ∧ j.1 - 1 ≤ J := by omega
  simp only [aux_sym_2516, aux_eq_lem_4085, aux_eq_lem_2435, Sum.elim_inl, Sum.elim_inr, Fin.coe_castLE, e1,
    Option.elim_none, Option.elim_some, e2, aux_iff_lem_1169, aux_sym_3024 _ hj.1, aux_sym_3024 _ hj.2,
    cond_true, cond_false]
  rfl
end
end aux_sym_4249.AuxNs385.AuxNs5211
