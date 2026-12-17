import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq48
import Proofs.General.AuxDefs47
import Proofs.General.AuxLemmas1038
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation33
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly111
import Proofs.NumberField.NumberFieldMvpolyFinrank105
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation35
import Proofs.NumberField.NumberFieldMvpolyLinIndep

namespace aux_sym_5167.AuxNs4873

open V.aux_sym_7037 AuxNs228 aux_sym_7962 AuxNs3700 AuxNs3108

theorem aux_lem_29422 {G : ℕ → ℕ} (h : aux_sym_8606 G) : AuxNs5983 (aux_sym_1727^[5] G) mvpolyAevalDef_43 := by
  have t := AuxNs2938.aux_lem_27563 (h.aux_sym_9103 3) fun _ h' => aux_lem_22941 _ _ ⟨h, h'⟩
  have aux_sym_9019 : ∀ f : (ℕ → ℕ) → ℕ → ℕ, f^[5] G = f (f (f^[3] G)) := fun _ => rfl
  rw [aux_sym_9019]
  generalize aux_sym_1727 (aux_sym_1727^[3] G) = H at t
  have h₀ := t.good
  have e := AuxNs2938.aux_sym_7389
  have p := Cone.aux_sym_7389
  have aux_sym_9439 := p.divisors p.present (e.fld_1548 t.fld_847 t.fld_657 t.fld_2448)
    (e.fld_1853 t.fld_657 t.dual t.ext)
  have ul := h₀.aux_lem_28837 0 fun _ h => e.fld_675 t.conductor _ _ h (t.aux_sym_8186.at h₀ 0) (t.generator.at h₀ 0)
  have aux_sym_6886 := h₀.aux_lem_28837 0 fun _ h => e.aux_sym_1962 t.pole _ _ h (t.aux_sym_8186.at h₀ 0) (t.generator.at h₀ 0)
  have aux_sym_1945 := h₀.aux_lem_28837 0 fun _ h => e.cut _ _ h (t.aux_sym_8186.at h₀ 0)
  have cl := h₀.aux_lem_28837 0 fun _ h => p.clear _ _ h
  have aux_sym_5987 := h₀.aux_lem_28837 1 fun _ h => p.aux_sym_5639 p.present _ _ h (ul.at h₀ 1) (aux_sym_6886.at h₀ 1)
    (e.fld_714 t.pole _ (t.aux_sym_5419.at h₀ 1)) (aux_sym_1945.at h₀ 1)
  have ce := h₀.aux_lem_28837 2 fun _ h => AuxNs4704 t.pole aux_sym_9439 _ _ h (t.aux_sym_8186.at h₀ 2) (aux_sym_5987.at h₀ 2) (cl.at h₀ 2)
  exact (h₀.aux_lem_28837 3 fun _ h => AuxNs2257 (AuxNs6732 t.pole) AuxNs6165 _ _ h (ce.at h₀ 3)).next h₀

theorem aux_le_lem_4582 {m k : ℕ} (h : m ≤ k) (b : ℕ) : (ack m)^[5] b ≤ (ack k)^[5] b :=
  (ack_mono_right _).iterate_le_of_le (fun x => ack_mono_left x h) 5 b

theorem aux_le_lem_4464 (k b : ℕ) : (ack k)^[5] b ≤ ack (k + 1) (b + 5) := Nat.add_comm 5 b ▸ aux_le_lem_1409 k 5 b

theorem aux_lem_25289 {m : ℕ} (hm : 16 ≤ m) : AuxStruct41 (aux_sym_1727 (ack m)^[5]) :=
  aux_lem_15373 (aux_lem_22480 (m := 4) (by norm_num)) (aux_lem_22480 (by omega))
    (fun b => (aux_le_lem_872 (fun _ => le_rfl) 9 b).trans (aux_le_lem_4582 (by omega) b))
    (fun b => (aux_le_lem_10117 b).trans (aux_le_lem_4582 hm b)) aux_sym_1540.1.2.1

theorem aux_lem_14281 (mono : mvpolyDef_181) {m : ℕ} (hm : 16 ≤ m) : AuxNs5983 (aux_sym_1727 (ack m)^[5])^[99 ^ 1] LevelWithInternal :=
  have k := aux_lem_25289 hm
  have hK : aux_sym_8606 (ack m)^[5] := aux_lem_22480 (by omega)
  k.good.aux_lem_28837 0 fun _ h => aux_lem_2771 mono AuxNs614 aux_lem_252 ⟨hK, hK.aux_sym_1554 (i := 1) (by norm_num)⟩
    (aux_lem_29422 (aux_lem_22480 (m := 4) (by norm_num)) _ fun b =>
      (aux_le_lem_872 (fun _ => le_rfl) 5 b).trans (aux_le_lem_4582 (by omega) b)) h (k.aux_sym_4057 _ fun _ => le_rfl)

theorem aux_le_lem_5110 {m : ℕ} (hm : 4 ≤ m) (b : ℕ) : aux_sym_1727 (aux_sym_1727 (ack m)^[5]) b ≤ ack (m + 3) (b + 5) :=
  (aux_le_lem_2857 (by omega) (aux_le_lem_2857 hm fun _ => le_rfl) b).trans (aux_le_lem_4464 _ b)

theorem aux_lem_22466 (mono : mvpolyDef_181) {m : ℕ} (hm : 16 ≤ m) : LevelWithInternal fun g => ack (m + 3) (g + 5) :=
  (aux_lem_14281 mono hm).next (aux_lem_25289 hm).good (by norm_num) _ (aux_le_lem_5110 (by omega))

theorem aux_lem_12265 (mono : mvpolyDef_181) {j m : ℕ} (hj : j ≤ m) (hm : 16 ≤ m) (levels : AuxNs896 fun n => n * ack j (n + 1)) :
    (numberFieldFinrankLogDef_111 fun g => ack (m + 3) (g + 5)) ∧ (aevalDef_24 fun g => ack (m + 5) (g + 5)) ∧
      (AuxNs5782.auxDef_13547 → auxDef_12534 → numberFieldFinrankRingHomDef_4 fun g => ack (m + 5) (g + 5)) := by
  have k := aux_lem_25289 hm
  have k' := aux_lem_25289 (hm.trans m.le_succ)
  have hK : aux_sym_8606 (ack m)^[5] := aux_lem_22480 (by omega)
  have hK' : aux_sym_8606 (ack (m + 1))^[5] := aux_lem_22480 (by omega)
  have up : ∀ b, aux_sym_1727 (ack m)^[5] b ≤ (ack (m + 1))^[5] b := aux_le_lem_2857 (by omega) fun _ => le_rfl
  have small : ∀ b, ack j b ≤ aux_sym_1727 (ack m)^[5] b := fun b => ((ack_mono_left b hj).trans
    (Function.id_le_iterate_of_id_le (fun x => (lt_ack_right m x).le) 4 _)).trans (hK.aux_sym_5424 b)
  have top : ∀ b, aux_sym_1727 (aux_sym_1727 (aux_sym_1727 (ack (m + 1))^[5])) b ≤ ack (m + 5) (b + 5) := fun b =>
    (aux_le_lem_2857 (by omega) (aux_le_lem_2857 (by omega) (aux_le_lem_2857 (m := m + 1) (by omega) fun _ => le_rfl)) b).trans
      (aux_le_lem_4464 _ b)
  have two := aux_le_lem_5110 (m := m) (by omega)
  have le := aux_lem_14281 mono hm
  have mid := hK'.aux_sym_1554 (i := 2) (by norm_num)
  generalize aux_sym_1727 (ack m)^[5] = G at *
  generalize (ack (m + 1))^[5] = K at *
  have hG := k.good
  have aux_sym_4494 := hG.aux_lem_28837 1 fun _ h => aux_lem_20194 levels (fun n hn => Nat.mul_pos hn (ack_pos _ _))
    (fun n => hG.up (hG.aux_sym_351 (hG.aux_sym_582 2 n) ((small _).trans (hG.aux_le_lem_6 (i := 1)
      ((Nat.le_succ _).trans (hG.aux_le_lem_2123 n))))) (by norm_num)) h (le.at hG 1)
  have lift : Lift (aux_sym_1727 (aux_sym_1727 K)) fun g => ack (m + 5) (g + 5) :=
    ⟨k'.good.aux_sym_1727, fun b => (k'.good.aux_sym_1727.aux_sym_1554 (i := 1) (by norm_num) b).trans (top b)⟩
  have field := aux_sym_4494 _ fun b => (hG.1.iterate_le_of_le up _ b).trans (mid b)
  exact ⟨aux_sym_4494.next hG (by norm_num) _ two, aux_lem_10872 k'.good k'.good.aux_sym_5424 lift k'.aux_sym_8186 k'.aux_sym_7831 field,
    fun dual all => aux_lem_27405 dual all k'.good k'.good.aux_sym_5424 lift k'.aux_sym_8186 k'.aux_sym_7831 field⟩

end aux_sym_5167.AuxNs4873
