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

lemma aux_iff_lem_1188 {S : aux_sym_8743 → Prop} {n : ℕ} (h : aux_decl_458 S ≤ n) (j : aux_sym_8743) : S j ↔ ∃ s : Fin n, aux_decl_87 S s = some j :=
  ⟨fun a => ⟨⟨_, (aux_lt_lem_1161 a).trans_le h⟩, aux_iff_lem_756.2 ⟨a, rfl⟩⟩, fun ⟨_, a⟩ => (aux_iff_lem_756.1 a).1⟩

lemma aux_eq_lem_4342 {S : aux_sym_8743 → Prop} {i i' : ℕ} {j : aux_sym_8743} (h : aux_decl_87 S i = some j) (h' : aux_decl_87 S i' = some j) : i = i' :=
  (aux_iff_lem_756.1 h).2.symm.trans (aux_iff_lem_756.1 h').2

def AuxNs2627 (γ : ℕ) (ac : Bool → aux_sym_8743 → Prop) (j : ℕ) : Prop := ∀ b, aux_decl_458 (ac b) ≤ 2 ^ j * cond b 1 γ
def AuxNs2220 (γ : ℕ) (ac : X → Bool → aux_sym_8743 → Prop) (j : ℕ) (v : X) : Prop :=
  AuxNs2627 γ (ac v) j ∧ (j = 0 ∨ ¬ AuxNs2627 γ (ac v) (j - 1))
def aux_sym_2516 (γ : ℕ) (ac : X → Bool → aux_sym_8743 → Prop) (Pl : Fin (J + 1) → Type) [∀ j, Fintype (Pl j)] (p : Σ j, Pl j) :
    Option X := aux_decl_87 (AuxNs2220 γ ac p.1) (Fintype.equivFin _ p.2)

lemma AuxNs2627.mono {ac : Bool → aux_sym_8743 → Prop} {i j : ℕ} (H : AuxNs2627 γ ac i) (h : i ≤ j) : AuxNs2627 γ ac j := fun b =>
  (H b).trans (Nat.mul_le_mul_right _ (aux_decl_287 h))

variable {ac : X → Bool → aux_sym_8743 → Prop} {Pl : Fin (J + 1) → Type} [∀ j, Fintype (Pl j)]

lemma AuxNs2220.aux_lem_392 {i j : ℕ} {v : X} (hi : AuxNs2220 γ ac i v) (hj : AuxNs2220 γ ac j v) : i = j := by
  have k : ∀ i j, AuxNs2220 γ ac i v → AuxNs2220 γ ac j v → j ≤ i := fun i j a b => not_lt.1 fun l =>
    b.2.resolve_left (by omega) (a.1.mono (by omega))
  exact (k _ _ hj hi).antisymm (k _ _ hi hj)

lemma exists_of_card_lem_7 (hγ : 1 ≤ γ) (h1 : card aux_sym_8743 ≤ 2 ^ J) (v : X) : ∃ j : Fin (J + 1), AuxNs2220 γ ac j v := by
  have e : AuxNs2627 γ (ac v) J := fun b => ((card_le_univ _).trans h1).trans
    (Nat.le_mul_of_pos_right _ (by cases b <;> simp; omega))
  exact ⟨⟨Nat.find ⟨J, e⟩, Nat.lt_succ_of_le (Nat.find_min' _ e)⟩, Nat.find_spec ⟨J, e⟩,
    (Nat.eq_zero_or_pos _).imp id fun h => Nat.find_min ⟨J, e⟩ (Nat.sub_lt h one_pos)⟩

lemma AuxNs2220.aux_sym_7415 {j : ℕ} {v : X} (h : AuxNs2220 γ ac j v) :
    2 ^ j * γ ≤ 2 * (γ * (1 + aux_decl_458 (ac v true)) + aux_decl_458 (ac v false)) := by
  rcases j with _ | j
  · rw [mul_add γ]; omega
  obtain ⟨b, hb⟩ := not_forall.1 (h.2.resolve_left (by omega))
  cases b <;> simp [pow_succ] at hb ⊢ <;> nlinarith [Nat.zero_le (γ * aux_decl_458 (ac v true))]

lemma sum_le_lem_79 (j : ℕ) :
    aux_decl_458 (AuxNs2220 γ ac j) * (2 ^ j * γ) ≤ 2 * ∑ v, (γ * (1 + aux_decl_458 (ac v true)) + aux_decl_458 (ac v false)) := by
  rw [aux_decl_458, card_filter, sum_mul, mul_sum]
  refine sum_le_sum fun u _ => ?_
  split_ifs with hu
  · simpa using hu.aux_sym_7415
  · simp

lemma aux_le_lem_8811 {p : Σ j, Pl j} {v : X} (h : aux_sym_2516 γ ac Pl p = some v) (b : Bool) :
    aux_decl_458 (ac v b) ≤ 2 ^ p.1.1 * cond b 1 γ := (aux_iff_lem_756.1 h).1.1 b

lemma eq_of_card_sum_lem (hγ : 1 ≤ γ) (h1 : card aux_sym_8743 ≤ 2 ^ J)
    (h3 : ∀ j, 2 * ∑ v, (γ * (1 + aux_decl_458 (ac v true)) + aux_decl_458 (ac v false)) ≤ card (Pl j) * (2 ^ j.1 * γ)) (v : X) :
    ∃! p, aux_sym_2516 γ ac Pl p = some v := by
  obtain ⟨j, hj⟩ := exists_of_card_lem_7 (ac := ac) hγ h1 v
  have hcap : aux_decl_458 (AuxNs2220 γ ac j) ≤ card (Pl j) :=
    Nat.le_of_mul_le_mul_right ((sum_le_lem_79 j).trans (h3 j)) (by positivity)
  refine ⟨⟨j, (Fintype.equivFin _).symm ⟨_, (aux_lt_lem_1161 hj).trans_le hcap⟩⟩, aux_iff_lem_756.2 ⟨hj, by simp⟩, ?_⟩
  rintro ⟨i, p⟩ h
  obtain ⟨hi, hp⟩ := aux_iff_lem_756.1 h
  obtain rfl : i = j := Fin.ext (hi.aux_lem_392 hj)
  exact congrArg _ ((Equiv.eq_symm_apply _).2 (Fin.ext hp.symm))

lemma of_card_lem_44 {N q σ : ℕ} [Fact (2 ≤ q)] (ac : (R → F) → X → Bool → aux_sym_8743 → Prop) (aux_sym_2124 : (R → F) → X → aux_sym_8743 → V → F)
    (ha : ∀ v b j, aux_sym_6047 q fun κ (_ : Unit) => aux_sym_294 (ac κ v b j)) (aux_sym_6589 : ∀ v j k, aux_sym_6047 q fun κ (_ : Unit) => aux_sym_2124 κ v j k)
    (Pl : Fin (J + 1) → Type) [∀ j, Fintype (Pl j)] (hγ : 1 ≤ γ) (h1 : card aux_sym_8743 ≤ 2 ^ J) (h2 : ∀ j, card (Pl j) ≤ N)
    (h4 : card X ≤ N) (h5 : 2 ^ J * γ + 1 ≤ q) (aux_sym_10106 : card V ≤ q) (h7 : σ ≤ q) (h_step_21241 : 10 ^ 5 ≤ q)
    (h_step_256 : 2 * N ≤ 2 ^ σ) (h_step_42554 : 2 * (2 ^ J * γ + 1) ≤ 2 ^ σ) :
    aux_sym_6047 (N * q ^ 100) fun κ (y : (Σ j, Pl j) × Bool × Fin (2 ^ J * γ + 1) × V) =>
      (aux_sym_2516 γ (ac κ) Pl y.1).elim 0 fun v => (aux_decl_87 (ac κ v y.2.1) y.2.2.1).elim 0 (aux_sym_2124 κ v) y.2.2.2 := by
  have hc : ∀ j ≤ J, ∀ b, 2 ^ j * cond b 1 γ < 2 ^ J * γ + 1 := fun j hj b =>
    Nat.lt_succ_of_le (Nat.mul_le_mul (aux_decl_287 hj) (by cases b <;> simp [hγ]))
  have aux_sym_5952 := Nat.le_mul_of_pos_right (2 ^ J) hγ
  have g1 := aux_sym_6047.aux_decl_424 (s := q) (g := fun κ (y : X × aux_sym_8743 × (Bool ⊕ Option V)) => y.2.2.elim
    (fun b => aux_sym_294 (ac κ y.1 b y.2.1)) fun o => o.elim 1 (aux_sym_2124 κ y.1 y.2.1)) (by
      rintro ⟨v, j, b | _ | k⟩
      exacts [ha .., (aux_sym_6047.card_lem_14 Empty.elim fun _ => 1).le (by simp; omega) fun _ => rfl, aux_sym_6589 ..])
  have g2 := g1.comp (aux_sym_6047.aux_decl_151 fun y : X × Bool => aux_sym_6047.aux_decl_384 (σ := σ) (n := 2 ^ J * γ + 1) (by omega)
    (fun j => (y.1, j, .inl y.2)) fun j k => (y.1, j, .inr k))
  have aux_sym_8244 := g2.comp (aux_sym_6047.aux_decl_424 (s := 256) (g := fun x (y : X × (Fin (J + 1) ⊕ Bool × Fin (2 ^ J * γ + 1) × V)) =>
    y.2.elim (fun j : Fin (J + 1) => aux_sym_294 ((∀ b, x ((y.1, b), (Fin.mk _ (hc j (by omega) b)), none) = 0) ∧
      (j.1 = 0 ∨ ¬ ∀ b, x ((y.1, b), (Fin.mk _ (hc (j - 1) (by omega) b)), none) = 0)))
      fun z => x ((y.1, z.1), z.2.1, some z.2.2)) (by
    rintro ⟨v, j | z⟩
    · exact aux_sym_6047.card_lem_14 (fun z : Bool × Bool => ((v, z.2), cond z.1 (Fin.mk _ (hc j (by omega) z.2))
        (Fin.mk _ (hc (j - 1) (by omega) z.2)), none)) fun x => aux_sym_294 ((∀ b, x (true, b) = 0) ∧
        (j.1 = 0 ∨ ¬ ∀ b, x (false, b) = 0))
    · exact (aux_sym_6047.card_lem_14 (fun _ : Unit => _) fun x => x ()).le (by simp) fun _ => rfl))
  have aux_sym_10718 := aux_sym_8244.comp (aux_sym_6047.aux_decl_151 fun j : Fin (J + 1) => aux_sym_6047.aux_decl_384 (σ := σ) (n := N) (by omega)
    (fun v => (v, .inl j)) fun v k => (v, .inr k))
  have aux_sym_1654 := aux_sym_10718.comp (aux_sym_6047.aux_decl_424 fun y : (Σ j, Pl j) × Bool × Fin (2 ^ J * γ + 1) × V => aux_sym_6047.card_lem_14
    (fun _ : Unit => (y.1.1, (Fintype.equivFin _ y.1.2).castLE (h2 _), y.2)) fun x => x ())
  refine aux_sym_1654.le ?_ fun κ => funext fun y => ?_
  · have a1 : J + 1 ≤ q := by have := Nat.lt_two_pow_self (n := J); omega
    have a2 : card (Σ j, Pl j) ≤ N * q ^ 1 := by
      rw [Fintype.card_sigma]
      exact (sum_le_card_nsmul _ _ _ fun j _ => h2 j).trans (by simp; rw [mul_comm]; gcongr)
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_unit]
    have a3 : card aux_sym_8743 ≤ q := by omega
    clear g1 g2 aux_sym_8244 aux_sym_10718 aux_sym_1654
    generalize 2 ^ J * γ + 1 = K, card (Σ j, Pl j) = P at *
    nb
  have e : ∀ v b i, ((aux_decl_87 (ac κ v b) i).elim (0 : Option V → F) (fun j o => o.elim 1 (aux_sym_2124 κ v j)) none = 0) =
      (aux_decl_458 (ac κ v b) ≤ i) := fun v b i => by rw [← aux_iff_lem_1169]; cases aux_decl_87 (ac κ v b) i <;> simp
  simp only [aux_eq_lem_4085, Sum.elim_inl, Sum.elim_inr, aux_eq_lem_2435, e, Fin.val_castLE]
  change (aux_decl_87 (AuxNs2220 γ (ac κ) _) _).elim _ _ = Option.elim (β := _ → F) (aux_decl_87 (AuxNs2220 γ (ac κ) _) _) _ _ _
  cases aux_decl_87 (AuxNs2220 γ (ac κ) _) _
  · rfl
  · simp only [Option.elim_some]; cases aux_decl_87 (ac κ _ _) _ <;> rfl

end
end aux_sym_4249.AuxNs385.AuxNs5211
