import Proofs.NumberField.NumberFieldMvpolyFinrank102
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly110
import Proofs.NumberField.NumberFieldMvpolyFinrank100
import Proofs.General.AuxLemmas1079
import Proofs.General.AuxLemmas921
import Proofs.General.AuxLemmas883
import Proofs.General.AuxLemmas962
import Proofs.IntermediateField.IntermediateFieldMvpolyFinsetNeZero2
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix49

namespace aux_sym_5167.AuxNs3108

open V.aux_sym_7037 aux_sym_7962 aux_sym_7962.AuxNs2938

structure AuxStruct41 (G : ℕ → ℕ) : Prop where
  good : aux_sym_8606 G
  aux_sym_8186 : AuxNs32.AuxNs263 G
  aux_sym_7831 : AuxNs228.AuxNs279 G (aux_sym_1727 G)
  aux_sym_4057 : AuxNs5983 G numberFieldMvpolyFinrankDef_23

theorem aux_lem_15373 {G₀ G K : ℕ → ℕ} (h₀ : aux_sym_8606 G) (hK : aux_sym_8606 K) (le : ∀ b, aux_sym_1727^[9] G b ≤ K b) (h_step_44909 : ∀ b, G₀ b ≤ K b)
    (v : aux_sym_6159.auxDef_5776 G₀) : AuxStruct41 (aux_sym_1727 K) := by
  have t := aux_lem_27563 (h₀.aux_sym_9103 3) fun _ h => aux_lem_22941 _ _ ⟨h₀, h⟩
  have nine : ∀ f : (ℕ → ℕ) → ℕ → ℕ, f^[9] G = f (f (f (f (f (f (f^[3] G)))))) := fun _ => rfl
  rw [nine] at le
  generalize aux_sym_1727 (aux_sym_1727^[3] G) = H at t le
  have h₄ := t.good
  have h₈ := h₄.aux_sym_1727.aux_sym_1727.aux_sym_1727.aux_sym_1727
  have down : ∀ {A P}, (∀ b, A b ≤ K b) → AuxNs5983 A^[99 ^ 0] P → AuxNs5983 K^[99 ^ 0] P :=
    fun l h _ h' => h _ fun b => (l b).trans (h' b)
  have small := down le ((Cone.aux_lem_1679 t AuxNs2938.aux_sym_7389 Cone.aux_sym_7389).next h₈)
  have aux_sym_8186 := down le (((((t.aux_sym_8186.next h₄).next h₄.aux_sym_1727).next h₄.aux_sym_1727.aux_sym_1727).next h₄.aux_sym_1727.aux_sym_1727.aux_sym_1727).next h₈)
  have aux_sym_2891 := hK.aux_lem_28837 0 fun _ h => aux_lem_29946 h_step_44909 h (aux_sym_8186.at hK 0) v
  have aux_sym_10448 := hK.aux_lem_28837 0 fun _ h => AuxNs228.aux_lem_9039 _ _ h (aux_sym_8186.at hK 0) (small.at hK 0)
  have aux_sym_6602 := (hK.aux_lem_28837 1 fun _ h => aux_lem_32193 h (aux_sym_2891.at hK 1) (aux_sym_10448.at hK 1)).next hK
  have h₉ := hK.aux_sym_1727
  have h_step_49079 := (aux_sym_8186.next hK).at h₉ 0
  exact ⟨h₉, h_step_49079, AuxNs228.AuxNs2582 _ _ (AuxNs3905 t.lift t.etale t.dual t.ext _ h₉ h_step_49079), aux_sym_6602⟩

theorem aux_lem_8866 {f : ℕ → ℕ} (hf : Monotone f) (h : ∀ x, 2 ^ (x + 2) ≤ f x) : aux_sym_8606 f^[5] := by
  refine ⟨hf.iterate 5, fun b => ?_⟩
  have up : ∀ {x y}, x ≤ y → 2 ^ x ≤ f y := fun l => (Nat.pow_le_pow_right two_pos (by omega)).trans (h _)
  have lt : b + 2 ≤ 2 ^ (b + 2) := Nat.lt_two_pow_self.le
  have h₂ : (b + 2) * (b + 2) ≤ f (f b) := by
    refine le_trans ?_ (up ((Nat.mul_le_pow (by norm_num) (b + 2)).trans (h b)))
    rw [two_mul, pow_add 2 (b + 2)]
    exact Nat.mul_le_mul lt lt
  have h₃ : (b + 2) ^ (b + 2) ≤ f (f (f b)) := by
    refine le_trans ?_ (up h₂)
    rw [pow_mul]
    exact Nat.pow_le_pow_left lt _
  exact h₃.trans ((Nat.lt_two_pow_self.le.trans (up le_rfl)).trans (Nat.lt_two_pow_self.le.trans (up le_rfl)))

theorem aux_lem_22480 {m : ℕ} (hm : 3 ≤ m) : aux_sym_8606 (ack m)^[5] := aux_lem_8866 (ack_mono_right m) fun x => by
  have := aux_le_lem_7772 hm x
  have := Nat.two_pow_pos x
  rw [pow_add]
  omega

theorem aux_le_lem_10117 (b : ℕ) : aux_sym_6159.auxDef_13708 b ≤ (ack 16)^[5] b := by
  have aux_sym_9019 : ∀ f : ℕ → ℕ, Monotone f → (∀ x, x + 5 ≤ f x) → ∀ b, f (b + 5) ≤ f^[5] b := fun f hf hs b => by
    have h₁ := hs b
    have h₂ := hs (f b)
    have h₃ := hs (f (f b))
    have h₄ := hs (f (f (f b)))
    exact hf (show b + 5 ≤ f (f (f (f b))) by omega)
  have three : ∀ (f : (ℕ → ℕ) → ℕ → ℕ) G, f^[3] G = f (f (f G)) := fun _ _ => rfl
  rw [aux_sym_6159.auxDef_13708, three]
  refine aux_le_lem_2857 (m := 15) (by norm_num) (aux_le_lem_2857 (m := 14) (by norm_num) (aux_le_lem_2857 (m := 13) (by norm_num)
    (aux_sym_9019 _ (ack_mono_right 13) fun x => ?_))) b
  have := add_add_one_le_ack 13 x
  omega

theorem aux_le_lem_3696 : ∃ G, AuxStruct41 G ∧ (∀ b, G b ≤ ack 18 (b + 5)) ∧ ∀ b, aux_sym_1727 (aux_sym_1727 G) b ≤ ack 20 (b + 5) := by
  have row : ∀ k b, (ack k)^[5] b ≤ ack (k + 1) (b + 5) := fun k b => Nat.add_comm 5 b ▸ aux_le_lem_1409 k 5 b
  have key : ∀ m, 13 ≤ m → (∀ b, aux_sym_6159.auxDef_13708 b ≤ (ack m)^[5] b) → ∃ G, AuxStruct41 G ∧
      (∀ b, G b ≤ ack (m + 2) (b + 5)) ∧ ∀ b, aux_sym_1727 (aux_sym_1727 G) b ≤ ack (m + 4) (b + 5) := fun m hm h_step_44909 => by
    have le : ∀ b, aux_sym_1727^[9] (ack 4)^[5] b ≤ (ack m)^[5] b := fun b => (aux_le_lem_872 (fun _ => le_rfl) 9 b).trans
      ((ack_mono_right _).iterate_le_of_le (fun x => ack_mono_left x hm) 5 b)
    have h := aux_lem_15373 (aux_lem_22480 (by norm_num)) (aux_lem_22480 (m := m) (by omega)) le h_step_44909 aux_sym_1540.1.2.1
    have j₁ := aux_le_lem_2857 (m := m) (by omega) fun _ => le_rfl
    generalize aux_sym_1727 (ack m)^[5] = K at h j₁
    exact ⟨K, h, fun b => (j₁ b).trans (row _ b),
      fun b => (aux_le_lem_2857 (by omega) (aux_le_lem_2857 (by omega) j₁) b).trans (row _ b)⟩
  exact key 16 (by norm_num) aux_le_lem_10117

theorem AuxStruct41.aux_lem_4617 {G : ℕ → ℕ} (k : AuxStruct41 G) : AuxNs5983 (aux_sym_1727 G)^[99 ^ 1] numberFieldMvpolyFinrankDef_109 :=
  k.good.aux_sym_1727.aux_lem_28837 0 fun _ h => aux_lem_31107 aux_lem_21626 k.good h k.aux_sym_8186 k.aux_sym_7831 (k.aux_sym_4057 _ fun _ => le_rfl)

theorem aux_decl_435 : AuxNs3439 :=
  have ⟨_, k, a, b⟩ := aux_le_lem_3696
  ⟨k.aux_sym_4057 _ a, k.aux_lem_4617.next k.good.aux_sym_1727 (by norm_num) _ b⟩

theorem aux_lem_477 : ∃ G, Lift G (fun g => ack 20 (g + 5)) ∧ numberFieldMvpolyFinrankDef_109 G :=
  have ⟨_, k, _, b⟩ := aux_le_lem_3696
  ⟨_, k.good.aux_sym_1727.aux_sym_1034 1 fun g => (k.good.aux_sym_1727.aux_sym_1554 (by norm_num) g).trans (b g),
    k.aux_lem_4617 _ fun _ => le_rfl⟩

end aux_sym_5167.AuxNs3108
