module

public import Proofs.CoreArithmetic.CoreArithmeticNs662AbsStruct4

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs662
variable {ρ κ Ω Ω' : Type} {E : Finset ℝ}

def coreArithmeticDef_324 (E : Finset ℝ) : Finset (CombinatoricsGraphStruct42 E) := {.inl false, .inl true}

def ArtinGaloisStruct12 (E : Finset ℝ) : Finset (CombinatoricsGraphStruct42 E) := univ.erase (.inl true)

theorem core_arithmetic_mem_lem_1268 : .inl false ∈ coreArithmeticDef_324 E := mem_insert_self ..

theorem core_arithmetic_iff_lem_454 : .inl false ∈ ArtinGaloisStruct12 E := by simp [ArtinGaloisStruct12]

theorem core_arithmetic_iff_lem_820 {q : Option (κ × E)} : absDef_532 q ∈ coreArithmeticDef_324 E ↔ q = none := by cases q <;> simp [absDef_532, coreArithmeticDef_324]

theorem core_arithmetic_iff_lem_352 {q : Option (κ × E)} : absDef_532 q ∈ ArtinGaloisStruct12 E ↔ q ≠ none := by cases q <;> simp [absDef_532, ArtinGaloisStruct12]

private theorem abs_iff_lem_90 (Y : Setoid Ω) {a b : Ω} (h : a = b) : Y a b := h ▸ Y.refl' a

namespace CoreArithmeticNs104
variable (C : CoreArithmeticNs104 ρ κ E) [Fintype ρ] [Fintype κ] [Fintype Ω] [Fintype Ω'] [Nonempty Ω] [Nonempty Ω']
  {R : AbsStruct4 κ E Ω} {R' : AbsStruct4 κ E Ω'} {m : ℕ} (τ : Fin m → Ω → Ω')
  (hτ : ∀ c q a b, R' q (τ c a) (τ c b) ↔ R q a b) (ht : ∀ a b, R none a b → a = b)
  (ht' : ∀ a b, R' none a b → a = b)

include hτ ht' in
open Classical in
theorem log_le_of_abs_lem_26 {lo : ℕ} (h0 : 0 < lo) (hlo : ∀ x, lo ≤ #{c | ∃ ω, τ c ω = x}) (β : κ → ℝ) :
    (C.coreArithmeticDef_44 R' fun i => β i + C.φ.g (coreArithmeticDef_324 E) * Real.log lo) ≤ C.coreArithmeticDef_44 R fun i => β i + C.φ.g univ * Real.log m := by
  have hnum (x : Ω') : Nonempty (Fin lo ↪ {c // ∃ ω, τ c ω = x}) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, Fintype.card_subtype]; exact hlo x)
  let num (x : Ω') := (hnum x).some
  choose pre hpre using fun x h => (num x h).2
  have : Nonempty (Fin lo) := ⟨⟨0, h0⟩⟩
  have : Nonempty (Fin m) := ⟨num (Classical.arbitrary _) ⟨0, h0⟩⟩
  have key (q : Option (κ × E)) (a b : Ω' × Fin lo) (hc : (num a.1 a.2).1 = (num b.1 b.2).1)
      (h : R q (pre a.1 a.2) (pre b.1 b.2)) : IsCoreArithmeticIffPred70 R' (coreArithmeticDef_324 E) (Fin lo) q a b := by
    have h1 : R' q a.1 b.1 := by
      rw [← hpre a.1 a.2, ← hpre b.1 b.2, ← hc]
      exact (hτ ..).2 h
    refine ⟨h1, fun hq => ?_⟩
    obtain rfl := core_arithmetic_iff_lem_820.1 hq
    obtain ⟨x, h⟩ := a
    obtain ⟨x', h'⟩ := b
    obtain rfl : x = x' := ht' _ _ h1
    exact (num x).injective (Subtype.ext hc)
  have h := C.core_arithmetic_le_of_inj_lem_4 (R' := IsCoreArithmeticIffPred70 R' (coreArithmeticDef_324 E) (Fin lo)) (R := IsCoreArithmeticIffPred70 R univ (Fin m))
    (fun a => (pre a.1 a.2, (num a.1 a.2).1)) (fun a b hab => ?_) (fun q a b h => key q a b (h.2 (mem_univ _)) h.1) β
  · simpa only [C.log_card_eq_lem_32 _ core_arithmetic_mem_lem_1268, C.log_card_eq_lem_32 _ (mem_univ _), Fintype.card_fin] using h
  · have h := key none a b (Prod.ext_iff.1 hab).2 (abs_iff_lem_90 _ (Prod.ext_iff.1 hab).1)
    exact Prod.ext (ht' _ _ h.1) (h.2 (core_arithmetic_iff_lem_820.2 rfl))

include hτ ht ht' in
open Classical in
theorem log_le_of_abs_lem_4 [Nonempty (Fin m)] {hi : ℕ} (hhi : ∀ x, #{c | ∃ ω, τ c ω = x} ≤ hi) (β : κ → ℝ) :
    (C.coreArithmeticDef_44 R fun i => β i + C.φ.g (coreArithmeticDef_324 E) * Real.log m) ≤
      C.coreArithmeticDef_44 R' fun i => β i + C.φ.g (ArtinGaloisStruct12 E) * Real.log m + C.φ.g (coreArithmeticDef_324 E) * Real.log hi := by
  have hnum (x : Ω') : Nonempty ({c // ∃ ω, τ c ω = x} ↪ Fin hi) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, Fintype.card_subtype]; exact hhi x)
  let num (x : Ω') := (hnum x).some
  have hinj {x x' : Ω'} (h : x = x') {c c'} (hc : num x c = num x' c') : c.1 = c'.1 := by
    subst h
    exact congrArg Subtype.val ((num x).injective hc)
  have : Nonempty (Fin hi) := ⟨num _ ⟨Classical.arbitrary _, Classical.arbitrary _, rfl⟩⟩
  have h := C.core_arithmetic_le_of_inj_lem_4 (R' := IsCoreArithmeticIffPred70 R (coreArithmeticDef_324 E) (Fin m)) (R := IsCoreArithmeticIffPred70 (IsCoreArithmeticIffPred70 R' (coreArithmeticDef_324 E) (Fin hi)) (ArtinGaloisStruct12 E) (Fin m))
    (fun a => ((τ a.2 a.1, num _ ⟨a.2, a.1, rfl⟩), a.2)) (fun a b hab => ?_) (fun q a b h => ?_) β
  · simpa only [C.log_card_eq_lem_32 _ core_arithmetic_mem_lem_1268, C.log_card_eq_lem_32 _ core_arithmetic_iff_lem_454, Fintype.card_fin] using h
  · have hc : a.2 = b.2 := (Prod.ext_iff.1 hab).2
    have hx : τ a.2 a.1 = τ a.2 b.1 := (congrArg (fun p => p.1.1) hab).trans (by rw [hc])
    exact Prod.ext (ht _ _ ((hτ ..).1 (abs_iff_lem_90 _ hx))) hc
  · obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hc : a.2 = b.2 := by
      by_cases hq : q = none
      · subst hq
        exact hinj (ht' _ _ h1) (h2 (core_arithmetic_iff_lem_820.2 rfl))
      · exact h3 (core_arithmetic_iff_lem_352.2 hq)
    exact ⟨(hτ a.2 ..).1 (by simpa only [← hc] using h1), fun _ => hc⟩

end CoreArithmeticNs104
end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs662
