module

public import Proofs.CoreArithmetic.CoreArithmeticNs662AbsStruct4Part2

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs662
variable {ρ κ Ω Ω' : Type} {E : Finset ℝ}

def coreArithmeticDef_324 (E : Finset ℝ) : Finset (CombinatoricsGraphStruct42 E) := {.inl false, .inl true}

def ArtinGaloisStruct12 (E : Finset ℝ) : Finset (CombinatoricsGraphStruct42 E) := univ.erase (.inl true)

theorem core_arithmetic_mem_lem_1268 : .inl false ∈ coreArithmeticDef_324 E := by simp [coreArithmeticDef_324]

theorem core_arithmetic_iff_lem_454 : .inl false ∈ ArtinGaloisStruct12 E := by simp [ArtinGaloisStruct12]

theorem core_arithmetic_iff_lem_820 {q : Option (κ × E)} : absDef_532 q ∈ coreArithmeticDef_324 E ↔ q = none := by
  cases q <;> simp [coreArithmeticDef_324, absDef_532]

theorem core_arithmetic_iff_lem_352 {q : Option (κ × E)} : absDef_532 q ∈ ArtinGaloisStruct12 E ↔ q ≠ none := by
  cases q <;> simp [ArtinGaloisStruct12, absDef_532]

namespace CoreArithmeticNs104
variable (C : CoreArithmeticNs104 ρ κ E) [Fintype ρ] [Fintype κ] [Fintype Ω] [Fintype Ω'] [Nonempty Ω] [Nonempty Ω']
  {R : AbsStruct4 κ E Ω} {R' : AbsStruct4 κ E Ω'} {m : ℕ} (τ : Fin m → Ω → Ω')
  (hτ : ∀ c q a b, R' q (τ c a) (τ c b) ↔ R q a b) (ht : ∀ a b, R none a b → a = b)
  (ht' : ∀ a b, R' none a b → a = b)

include hτ ht' in
open Classical in
theorem log_le_of_abs_lem_26 {lo : ℕ} (h0 : 0 < lo) (hlo : ∀ x, lo ≤ #{c | ∃ ω, τ c ω = x}) (β : κ → ℝ) :
    (C.coreArithmeticDef_44 R' fun i => β i + C.φ.g (coreArithmeticDef_324 E) * Real.log lo) ≤
      C.coreArithmeticDef_44 R fun i => β i + C.φ.g univ * Real.log m := by
  obtain ⟨c₀, -⟩ := card_pos.1 (h0.trans_le (hlo (Classical.arbitrary Ω')))
  have : Nonempty (Fin m) := ⟨c₀⟩
  have : Nonempty (Fin lo) := ⟨⟨0, h0⟩⟩
  have num x : Fin lo ↪ {c // ∃ ω, τ c ω = x} :=
    (Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_subtype] using hlo x)).some
  choose f hf using fun x k => (num x k).2
  let e (a : Ω' × Fin lo) : Ω × Fin m := (f a.1 a.2, num a.1 a.2)
  have key q a b (h : IsCoreArithmeticIffPred70 R univ (Fin m) q (e a) (e b)) : IsCoreArithmeticIffPred70 R' (coreArithmeticDef_324 E) (Fin lo) q a b := by
    obtain ⟨x, k⟩ := a
    obtain ⟨y, l⟩ := b
    obtain ⟨hR, hc'⟩ := core_arithmetic_iff_lem_336.1 h
    have hc : ((num x k : _) : Fin m) = num y l := hc' (mem_univ _)
    have h1 := (hτ (num x k) q (f x k) (f y l)).2 hR
    rw [hf, hc, hf] at h1
    refine ⟨h1, fun hq => ?_⟩
    obtain rfl := core_arithmetic_iff_lem_820.1 hq
    obtain rfl := ht' _ _ h1
    exact (num x).injective (Subtype.ext hc)
  have inj : Function.Injective e := fun a b h => by
    obtain ⟨h1, h2⟩ := key none a b (by rw [h])
    exact Prod.ext (ht' _ _ h1) (h2 (core_arithmetic_iff_lem_820.2 rfl))
  have h := C.core_arithmetic_le_of_inj_lem_4 e inj key β
  rwa [C.log_card_eq_lem_32 _ core_arithmetic_mem_lem_1268, C.log_card_eq_lem_32 _ (mem_univ _), Fintype.card_fin, Fintype.card_fin] at h

include hτ ht ht' in
open Classical in
theorem log_le_of_abs_lem_4 [Nonempty (Fin m)] {hi : ℕ} (hhi : ∀ x, #{c | ∃ ω, τ c ω = x} ≤ hi) (β : κ → ℝ) :
    (C.coreArithmeticDef_44 R fun i => β i + C.φ.g (coreArithmeticDef_324 E) * Real.log m) ≤
      C.coreArithmeticDef_44 R' fun i => β i + C.φ.g (ArtinGaloisStruct12 E) * Real.log m + C.φ.g (coreArithmeticDef_324 E) * Real.log hi := by
  obtain ⟨c₀⟩ := ‹Nonempty (Fin m)›
  obtain ⟨h_step_hyp_41136⟩ := ‹Nonempty Ω›
  have : Nonempty (Fin hi) :=
    ⟨⟨0, (card_pos.2 ⟨c₀, mem_filter.2 ⟨mem_univ _, h_step_hyp_41136, rfl⟩⟩).trans_le (hhi _)⟩⟩
  have num x : {c // ∃ ω, τ c ω = x} ↪ Fin hi :=
    (Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_subtype] using hhi x)).some
  have hnum x y (s : {c // ∃ ω, τ c ω = x}) (t : {c // ∃ ω, τ c ω = y}) (hxy : x = y)
      (h : num x s = num y t) : s.1 = t.1 := by
    subst hxy
    rw [(num x).injective h]
  let e (a : Ω × Fin m) : (Ω' × Fin hi) × Fin m := ((τ a.2 a.1, num _ ⟨a.2, a.1, rfl⟩), a.2)
  have key q a b (h : IsCoreArithmeticIffPred70 (IsCoreArithmeticIffPred70 R' (coreArithmeticDef_324 E) (Fin hi)) (ArtinGaloisStruct12 E) (Fin m) q (e a) (e b)) :
      IsCoreArithmeticIffPred70 R (coreArithmeticDef_324 E) (Fin m) q a b := by
    obtain ⟨ω, c⟩ := a
    obtain ⟨ω', c'⟩ := b
    obtain ⟨h12, h3⟩ := core_arithmetic_iff_lem_336.1 h
    obtain ⟨h1, h2⟩ := core_arithmetic_iff_lem_336.1 h12
    obtain rfl : c = c' := by
      by_cases hq : q = none
      · subst hq
        exact hnum _ _ ⟨c, ω, rfl⟩ ⟨c', ω', rfl⟩ (ht' _ _ h1) (h2 (core_arithmetic_iff_lem_820.2 rfl))
      · exact h3 (core_arithmetic_iff_lem_352.2 hq)
    exact ⟨(hτ c q ω ω').1 h1, fun _ => rfl⟩
  have inj : Function.Injective e := fun a b h => by
    obtain ⟨h1, h2⟩ := key none a b (by rw [h])
    exact Prod.ext (ht _ _ h1) (h2 (core_arithmetic_iff_lem_820.2 rfl))
  have h := C.core_arithmetic_le_of_inj_lem_4 e inj key β
  rwa [C.log_card_eq_lem_32 _ core_arithmetic_mem_lem_1268, C.log_card_eq_lem_32 _ core_arithmetic_iff_lem_454, C.log_card_eq_lem_32 _ core_arithmetic_mem_lem_1268, Fintype.card_fin,
    Fintype.card_fin] at h

end CoreArithmeticNs104
end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs662
