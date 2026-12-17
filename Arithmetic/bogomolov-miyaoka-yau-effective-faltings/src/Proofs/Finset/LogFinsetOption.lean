module

public import Proofs.Matrix.MatrixLogFinset4

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs1256
variable {ρ κ Ω Ω' : Type} {E : Finset ℝ}

def aux_sym_1207 (E : Finset ℝ) : Finset (finsetDef_450 E) := {.inl false, .inl true}

def aux_sym_363 (E : Finset ℝ) : Finset (finsetDef_450 E) := univ.erase (.inl true)

theorem aux_mem_lem_2683 : .inl false ∈ aux_sym_1207 E := mem_insert_self ..

theorem aux_mem_lem_1098 : .inl false ∈ aux_sym_363 E := by simp [aux_sym_363]

theorem iff_of_option_lem_12 {q : Option (κ × E)} : optionDef_139 q ∈ aux_sym_1207 E ↔ q = none := by cases q <;> simp [optionDef_139, aux_sym_1207]

theorem iff_of_option_lem_4 {q : Option (κ × E)} : optionDef_139 q ∈ aux_sym_363 E ↔ q ≠ none := by cases q <;> simp [optionDef_139, aux_sym_363]

private theorem aux_lem_12971 (Y : Setoid Ω) {a b : Ω} (h : a = b) : Y a b := h ▸ Y.refl' a

namespace aux_sym_190
variable (C : aux_sym_190 ρ κ E) [Fintype ρ] [Fintype κ] [Fintype Ω] [Fintype Ω'] [Nonempty Ω] [Nonempty Ω']
  {R : finsetOptionDef κ E Ω} {R' : finsetOptionDef κ E Ω'} {m : ℕ} (τ : Fin m → Ω → Ω')
  (hτ : ∀ c q a b, R' q (τ c a) (τ c b) ↔ R q a b) (ht : ∀ a b, R none a b → a = b)
  (ht' : ∀ a b, R' none a b → a = b)

include hτ ht' in
open Classical in
theorem log_le_lem_869 {lo : ℕ} (h0 : 0 < lo) (hlo : ∀ x, lo ≤ #{c | ∃ ω, τ c ω = x}) (β : κ → ℝ) :
    (C.auxDef_140 R' fun i => β i + C.φ.g (aux_sym_1207 E) * Real.log lo) ≤ C.auxDef_140 R fun i => β i + C.φ.g univ * Real.log m := by
  have hnum (x : Ω') : Nonempty (Fin lo ↪ {c // ∃ ω, τ c ω = x}) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, Fintype.card_subtype]; exact hlo x)
  let num (x : Ω') := (hnum x).some
  choose pre hpre using fun x h => (num x h).2
  have : Nonempty (Fin lo) := ⟨⟨0, h0⟩⟩
  have : Nonempty (Fin m) := ⟨num (Classical.arbitrary _) ⟨0, h0⟩⟩
  have key (q : Option (κ × E)) (a b : Ω' × Fin lo) (hc : (num a.1 a.2).1 = (num b.1 b.2).1)
      (h : R q (pre a.1 a.2) (pre b.1 b.2)) : finsetDef_288 R' (aux_sym_1207 E) (Fin lo) q a b := by
    have h1 : R' q a.1 b.1 := by
      rw [← hpre a.1 a.2, ← hpre b.1 b.2, ← hc]
      exact (hτ ..).2 h
    refine ⟨h1, fun hq => ?_⟩
    obtain rfl := iff_of_option_lem_12.1 hq
    obtain ⟨x, h⟩ := a
    obtain ⟨x', h'⟩ := b
    obtain rfl : x = x' := ht' _ _ h1
    exact (num x).injective (Subtype.ext hc)
  have h := C.aux_le_lem_3503 (R' := finsetDef_288 R' (aux_sym_1207 E) (Fin lo)) (R := finsetDef_288 R univ (Fin m))
    (fun a => (pre a.1 a.2, (num a.1 a.2).1)) (fun a b hab => ?_) (fun q a b h => key q a b (h.2 (mem_univ _)) h.1) β
  · simpa only [C.log_card_eq_of_finset_lem_4 _ aux_mem_lem_2683, C.log_card_eq_of_finset_lem_4 _ (mem_univ _), Fintype.card_fin] using h
  · have h := key none a b (Prod.ext_iff.1 hab).2 (aux_lem_12971 _ (Prod.ext_iff.1 hab).1)
    exact Prod.ext (ht' _ _ h.1) (h.2 (iff_of_option_lem_12.2 rfl))

include hτ ht ht' in
open Classical in
theorem log_le_lem_126 [Nonempty (Fin m)] {hi : ℕ} (hhi : ∀ x, #{c | ∃ ω, τ c ω = x} ≤ hi) (β : κ → ℝ) :
    (C.auxDef_140 R fun i => β i + C.φ.g (aux_sym_1207 E) * Real.log m) ≤
      C.auxDef_140 R' fun i => β i + C.φ.g (aux_sym_363 E) * Real.log m + C.φ.g (aux_sym_1207 E) * Real.log hi := by
  have hnum (x : Ω') : Nonempty ({c // ∃ ω, τ c ω = x} ↪ Fin hi) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, Fintype.card_subtype]; exact hhi x)
  let num (x : Ω') := (hnum x).some
  have hinj {x x' : Ω'} (h : x = x') {c c'} (hc : num x c = num x' c') : c.1 = c'.1 := by
    subst h
    exact congrArg Subtype.val ((num x).injective hc)
  have : Nonempty (Fin hi) := ⟨num _ ⟨Classical.arbitrary _, Classical.arbitrary _, rfl⟩⟩
  have h := C.aux_le_lem_3503 (R' := finsetDef_288 R (aux_sym_1207 E) (Fin m)) (R := finsetDef_288 (finsetDef_288 R' (aux_sym_1207 E) (Fin hi)) (aux_sym_363 E) (Fin m))
    (fun a => ((τ a.2 a.1, num _ ⟨a.2, a.1, rfl⟩), a.2)) (fun a b hab => ?_) (fun q a b h => ?_) β
  · simpa only [C.log_card_eq_of_finset_lem_4 _ aux_mem_lem_2683, C.log_card_eq_of_finset_lem_4 _ aux_mem_lem_1098, Fintype.card_fin] using h
  · have hc : a.2 = b.2 := (Prod.ext_iff.1 hab).2
    have hx : τ a.2 a.1 = τ a.2 b.1 := (congrArg (fun p => p.1.1) hab).trans (by rw [hc])
    exact Prod.ext (ht _ _ ((hτ ..).1 (aux_lem_12971 _ hx))) hc
  · obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hc : a.2 = b.2 := by
      by_cases hq : q = none
      · subst hq
        exact hinj (ht' _ _ h1) (h2 (iff_of_option_lem_12.2 rfl))
      · exact h3 (iff_of_option_lem_4.2 hq)
    exact ⟨(hτ a.2 ..).1 (by simpa only [← hc] using h1), fun _ => hc⟩

end aux_sym_190
end aux_sym_4249.AuxNs65.AuxNs1256
