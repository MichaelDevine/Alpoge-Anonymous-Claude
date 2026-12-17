module
public import Proofs.Measure.MeasurableMeasureZmod55

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace aux_sym_9833.AuxNs5438
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069

theorem aux_le_lem_3836 {A B : aux_sym_1797 → Prop} (h : ∀ ω, A ω → B ω) : aux_sym_297 A ≤ aux_sym_297 B :=
  measureReal_mono fun ω hω => h ω hω

theorem aux_le_lem_7950 (A B : aux_sym_1797 → Prop) : aux_sym_297 (fun ω => A ω ∨ B ω) ≤ aux_sym_297 A + aux_sym_297 B :=
  measureReal_union_le {ω | A ω} {ω | B ω}

theorem aux_eq_lem_14195 {A B : aux_sym_1797 → Prop} (hB : Loc B) (h : ∀ ω, A ω → ¬ B ω) :
    aux_sym_297 (fun ω => A ω ∨ B ω) = aux_sym_297 A + aux_sym_297 B :=
  measureReal_union (Set.disjoint_left.2 fun ω ha hb => h ω ha hb) (measurable_lem_141 hB)

theorem zmod_finset_eq_lem_3 {r : ℕ} [NeZero r] (P : ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun x : ZMod r => P x.val).card = ((Finset.range r).filter P).card := by
  refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp [Finset.mem_filter, ZMod.val_lt, hx]
  · intro x _ y _ h
    exact ZMod.val_injective r h
  · intro v aux_sym_6589
    simp only [Finset.mem_filter, Finset.mem_range] at aux_sym_6589
    exact ⟨(v : ZMod r), by simp [ZMod.val_cast_of_lt aux_sym_6589.1, aux_sym_6589.2], ZMod.val_cast_of_lt aux_sym_6589.1⟩

theorem finset_of_zmod_lem_9 {r : ℕ} [NeZero r] {X : aux_sym_1797 → ZMod r} (hX : AuxNs2909 X) (P : ℕ → Prop) [DecidablePred P] :
    aux_sym_297 (fun ω => P (X ω).val) = ((Finset.range r).filter P).card / r := by
  rw [aux_eq_lem_2616 hX (fun x => P x.val), aux_sym_10343.aux_sym_297, ZMod.card]
  congr 2
  convert zmod_finset_eq_lem_3 (r := r) P using 2
  ext x
  simp

theorem lt_of_zmod_lem_4 {r t : ℕ} [NeZero r] {X : aux_sym_1797 → ZMod r} (hX : AuxNs2909 X) (ht : t ≤ r) :
    aux_sym_297 (fun ω => (X ω).val < t) = t / r := by
  rw [finset_of_zmod_lem_9 hX (· < t)]
  congr 2
  rw [show (Finset.range r).filter (· < t) = Finset.range t by ext v; simp; omega, Finset.card_range]

theorem le_of_zmod_lem_48 {r t : ℕ} [NeZero r] {X : aux_sym_1797 → ZMod r} (hX : AuxNs2909 X) (ht : t ≤ r) :
    aux_sym_297 (fun ω => t ≤ (X ω).val) = (r - t : ℕ) / r := by
  rw [finset_of_zmod_lem_9 hX (t ≤ ·)]
  congr 2
  rw [show (Finset.range r).filter (t ≤ ·) = Finset.Ico t r by ext v; simp; omega, Nat.card_Ico]

theorem finset_card_eq_lem_43 {s u v₀ : ℕ} (hv₀ : v₀ < s) :
    ((Finset.range (s * u)).filter fun v => v % s = v₀).card = u := by
  have key : (Finset.range u).card = ((Finset.range (s * u)).filter fun v => v % s = v₀).card := by
    refine Finset.card_bij (fun i _ => v₀ + s * i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_range] at hi
      have h2 : s * (i + 1) ≤ s * u := Nat.mul_le_mul_left s hi
      simp only [Finset.mem_filter, Finset.mem_range, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv₀, and_true]
      linarith [Nat.mul_succ s i]
    · intro i _ j _ h
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < s) (Nat.add_left_cancel h)
    · intro v aux_sym_6589
      simp only [Finset.mem_filter, Finset.mem_range] at aux_sym_6589
      refine ⟨v / s, Finset.mem_range.2 (Nat.div_lt_of_lt_mul aux_sym_6589.1), ?_⟩
      rw [← aux_sym_6589.2]
      exact Nat.mod_add_div v s
  rw [← key, Finset.card_range]

theorem aux_le_lem_7050 {x y m b : ℕ} (hy : 0 < y) (hb : 0 < b) (h : x * b ≤ m * y) :
    (x : ℝ) / y ≤ m / b := by
  rw [div_le_div_iff₀ (by exact_mod_cast hy) (by exact_mod_cast hb)]
  exact_mod_cast h

end aux_sym_9833.AuxNs5438
