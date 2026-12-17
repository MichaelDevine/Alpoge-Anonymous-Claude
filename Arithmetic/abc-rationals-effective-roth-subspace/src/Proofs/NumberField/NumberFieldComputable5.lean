import Mathlib.Computability.Partrec
import Proofs.NumberField.NumberFieldFinrankPrime3
import Proofs.NumberField.NumberFieldFinsetIUnion3
import Mathlib.Order.CompletePartialOrder

section

namespace aux_sym_4781.aux_sym_2335.AuxNs239
open AuxNs5023 _root_.NumberField Module

theorem computable_lem_48 : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem computable_lem_265 {C : ℕ → ℕ} (h : Computable C) : Computable (auxDef_4400 C) :=
  h.comp (computable_lem_48.comp Primrec.succ (Primrec.const 3)).to_comp

theorem computable_lem_856 {C : ℕ → ℕ} (h : Computable C) : Computable (auxDef_661 C) :=
  Primrec.nat_mul.to_comp.comp
    (computable_lem_48.comp Primrec.succ (Primrec.nat_add.comp Primrec.id (Primrec.const 3))).to_comp
    (h.comp (computable_lem_48.comp Primrec.id (Primrec.const 2)).to_comp)

theorem aux_lem_14694 (d l : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ g : ℕ, d ≤ g ∧ l ≤ g ∧
    (1 / (g + 1) : ℝ) ≤ ε := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨d + l + n, by omega, by omega,
      le_trans (one_div_le_one_div_of_le (by positivity) ?_) hn.le⟩
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) l]

theorem aux_le_lem_8133 (C : ℕ) {x s t : ℝ} (hx : 1 ≤ x) (h : s ≤ t) : C * x ^ s ≤ C * x ^ t :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx h) (Nat.cast_nonneg C)

theorem aux_lem_32587 {C : ℕ → ℕ} (h : finrankPrimeDef_4 C) : finrankPrimeDef_2 :=
  fun d _ hε => by
  obtain ⟨g, hd, -, hg⟩ := aux_lem_14694 d 0 hε
  exact ⟨C g, fun m hm => aux_sym_2335.AuxNs239.aux_lem_14835 (h g d hd m hm) subset_rfl
      (aux_le_lem_8133 _ (by exact_mod_cast hm) hg)⟩

theorem aux_lem_12974 {C : ℕ → ℕ} (h : finrankDef_57 C) :
    finrankDef_65 := fun d _ hε => by
  obtain ⟨g, hd, -, hg⟩ := aux_lem_14694 d 0 hε
  exact ⟨C g, fun D hD => aux_sym_2335.AuxNs239.aux_lem_14835 (h g d hd D hD) subset_rfl
      (aux_le_lem_8133 _ (by exact_mod_cast hD) hg)⟩

theorem aux_lem_19775 {C : ℕ → ℕ} (h : finrankDef_14 C) : AuxNs3583 := fun d _ hε => by
  obtain ⟨g, hd, -, hg⟩ := aux_lem_14694 d 0 hε
  exact ⟨C g,
      fun X hX => aux_sym_2335.AuxNs239.aux_lem_14835 (h g d hd X hX) subset_rfl
          (aux_le_lem_8133 _ hX (by linarith))⟩

theorem aux_lem_22408 {C : ℕ → ℕ} (h : finrankDef_74 C) : finrankDef_37 := fun d a ha _ hε => by
  obtain ⟨g, hd, -, hg⟩ := aux_lem_14694 d 0 hε
  exact ⟨C g, fun X hX => aux_sym_2335.AuxNs239.aux_lem_14835 (h g d a hd ha X hX) subset_rfl
      (aux_le_lem_8133 _ hX (by linarith))⟩

theorem aux_lem_11711 {C : ℕ → ℕ} (h : numberFieldFinrankCardDef C) : numberFieldFinrankCardDef_5 :=
  fun d l hl _ hε => by
  obtain ⟨g, hd, hlg, hg⟩ := aux_lem_14694 d l hε
  refine ⟨C g, fun K _ _ hK => (h g l hl hlg K (hK.le.trans hd)).trans (aux_le_lem_8133 _ ?_ hg)⟩
  exact_mod_cast Int.one_le_abs (discr_ne_zero K)

end aux_sym_4781.aux_sym_2335.AuxNs239
