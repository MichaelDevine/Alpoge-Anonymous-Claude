module

public import Proofs.Matrix.MatrixLogFinset9

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs1256
variable {ρ κ Ω Ω' : Type} {E : Finset ℝ}

def aux_sym_1207 (E : Finset ℝ) : Finset (finsetDef_450 E) := {.inl false, .inl true}

def aux_sym_363 (E : Finset ℝ) : Finset (finsetDef_450 E) := univ.erase (.inl true)

theorem aux_mem_lem_2683 : .inl false ∈ aux_sym_1207 E := by simp [aux_sym_1207]

theorem aux_mem_lem_1098 : .inl false ∈ aux_sym_363 E := by simp [aux_sym_363]

theorem iff_of_option_lem_12 {q : Option (κ × E)} : optionDef_139 q ∈ aux_sym_1207 E ↔ q = none := by
  cases q <;> simp [aux_sym_1207, optionDef_139]

theorem iff_of_option_lem_4 {q : Option (κ × E)} : optionDef_139 q ∈ aux_sym_363 E ↔ q ≠ none := by
  cases q <;> simp [aux_sym_363, optionDef_139]

namespace aux_sym_190
variable (C : aux_sym_190 ρ κ E) [Fintype ρ] [Fintype κ] [Fintype Ω] [Fintype Ω'] [Nonempty Ω] [Nonempty Ω']
  {R : finsetOptionDef κ E Ω} {R' : finsetOptionDef κ E Ω'} {m : ℕ} (τ : Fin m → Ω → Ω')
  (hτ : ∀ c q a b, R' q (τ c a) (τ c b) ↔ R q a b) (ht : ∀ a b, R none a b → a = b)
  (ht' : ∀ a b, R' none a b → a = b)

include hτ ht' in
open Classical in
theorem log_le_lem_869 {lo : ℕ} (h0 : 0 < lo) (hlo : ∀ x, lo ≤ #{c | ∃ ω, τ c ω = x}) (β : κ → ℝ) :
    (C.auxDef_140 R' fun i => β i + C.φ.g (aux_sym_1207 E) * Real.log lo) ≤
      C.auxDef_140 R fun i => β i + C.φ.g univ * Real.log m := by
  obtain ⟨c₀, -⟩ := card_pos.1 (h0.trans_le (hlo (Classical.arbitrary Ω')))
  have : Nonempty (Fin m) := ⟨c₀⟩
  have : Nonempty (Fin lo) := ⟨⟨0, h0⟩⟩
  have num x : Fin lo ↪ {c // ∃ ω, τ c ω = x} :=
    (Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_subtype] using hlo x)).some
  choose f hf using fun x k => (num x k).2
  let e (a : Ω' × Fin lo) : Ω × Fin m := (f a.1 a.2, num a.1 a.2)
  have key q a b (h : finsetDef_288 R univ (Fin m) q (e a) (e b)) : finsetDef_288 R' (aux_sym_1207 E) (Fin lo) q a b := by
    obtain ⟨x, k⟩ := a
    obtain ⟨y, l⟩ := b
    obtain ⟨hR, hc'⟩ := iff_of_finset_lem_20.1 h
    have hc : ((num x k : _) : Fin m) = num y l := hc' (mem_univ _)
    have h1 := (hτ (num x k) q (f x k) (f y l)).2 hR
    rw [hf, hc, hf] at h1
    refine ⟨h1, fun hq => ?_⟩
    obtain rfl := iff_of_option_lem_12.1 hq
    obtain rfl := ht' _ _ h1
    exact (num x).injective (Subtype.ext hc)
  have inj : Function.Injective e := fun a b h => by
    obtain ⟨h1, h2⟩ := key none a b (by rw [h])
    exact Prod.ext (ht' _ _ h1) (h2 (iff_of_option_lem_12.2 rfl))
  have h := C.aux_le_lem_3503 e inj key β
  rwa [C.log_card_eq_of_finset_lem_4 _ aux_mem_lem_2683, C.log_card_eq_of_finset_lem_4 _ (mem_univ _), Fintype.card_fin, Fintype.card_fin] at h

include hτ ht ht' in
open Classical in
theorem log_le_lem_126 [Nonempty (Fin m)] {hi : ℕ} (hhi : ∀ x, #{c | ∃ ω, τ c ω = x} ≤ hi) (β : κ → ℝ) :
    (C.auxDef_140 R fun i => β i + C.φ.g (aux_sym_1207 E) * Real.log m) ≤
      C.auxDef_140 R' fun i => β i + C.φ.g (aux_sym_363 E) * Real.log m + C.φ.g (aux_sym_1207 E) * Real.log hi := by
  obtain ⟨c₀⟩ := ‹Nonempty (Fin m)›
  obtain ⟨h_step_36316⟩ := ‹Nonempty Ω›
  have : Nonempty (Fin hi) :=
    ⟨⟨0, (card_pos.2 ⟨c₀, mem_filter.2 ⟨mem_univ _, h_step_36316, rfl⟩⟩).trans_le (hhi _)⟩⟩
  have num x : {c // ∃ ω, τ c ω = x} ↪ Fin hi :=
    (Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_subtype] using hhi x)).some
  have hnum x y (s : {c // ∃ ω, τ c ω = x}) (t : {c // ∃ ω, τ c ω = y}) (hxy : x = y)
      (h : num x s = num y t) : s.1 = t.1 := by
    subst hxy
    rw [(num x).injective h]
  let e (a : Ω × Fin m) : (Ω' × Fin hi) × Fin m := ((τ a.2 a.1, num _ ⟨a.2, a.1, rfl⟩), a.2)
  have key q a b (h : finsetDef_288 (finsetDef_288 R' (aux_sym_1207 E) (Fin hi)) (aux_sym_363 E) (Fin m) q (e a) (e b)) :
      finsetDef_288 R (aux_sym_1207 E) (Fin m) q a b := by
    obtain ⟨ω, c⟩ := a
    obtain ⟨ω', c'⟩ := b
    obtain ⟨h12, h3⟩ := iff_of_finset_lem_20.1 h
    obtain ⟨h1, h2⟩ := iff_of_finset_lem_20.1 h12
    obtain rfl : c = c' := by
      by_cases hq : q = none
      · subst hq
        exact hnum _ _ ⟨c, ω, rfl⟩ ⟨c', ω', rfl⟩ (ht' _ _ h1) (h2 (iff_of_option_lem_12.2 rfl))
      · exact h3 (iff_of_option_lem_4.2 hq)
    exact ⟨(hτ c q ω ω').1 h1, fun _ => rfl⟩
  have inj : Function.Injective e := fun a b h => by
    obtain ⟨h1, h2⟩ := key none a b (by rw [h])
    exact Prod.ext (ht _ _ h1) (h2 (iff_of_option_lem_12.2 rfl))
  have h := C.aux_le_lem_3503 e inj key β
  rwa [C.log_card_eq_of_finset_lem_4 _ aux_mem_lem_2683, C.log_card_eq_of_finset_lem_4 _ aux_mem_lem_1098, C.log_card_eq_of_finset_lem_4 _ aux_mem_lem_2683, Fintype.card_fin,
    Fintype.card_fin] at h

end aux_sym_190
end aux_sym_4249.AuxNs65.AuxNs1256
