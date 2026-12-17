module
public import Proofs.Measure.MeasureGaloisNumberField347
public import Proofs.Measure.MeasureGaloisNumberFieldLe405
public import Proofs.ZMod.ZmodPrimeNnrealEq15
public import Proofs.Measure.MeasureZmodNnreal36
public import Proofs.Measure.MeasureZmodPrimeLe78

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace aux_sym_9833.Field.AuxNs305.AuxNs2826
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def aux_sym_3825 {σ₀ σ₁ : Type} [DecidableEq σ₀] [DecidableEq σ₁] {m : ℕ} (j : σ₁) (c : (L ≃ₐ[ℚ] L) → ZMod m)
    (aux_sym_2767 : List (L ≃ₐ[ℚ] L)) (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod m) :
    Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod m :=
  aux_sym_2767.foldr (fun t F => zmodDef_11 F (none, t) (some (.inr j), t) (c t)) E

omit [IsGalois ℚ L] in
open Classical in
theorem eq_of_alg_hom_zmod_lem {σ₀ σ₁ : Type} [DecidableEq σ₀] [DecidableEq σ₁] {m : ℕ} (j : σ₁)
    (c : (L ≃ₐ[ℚ] L) → ZMod m) (aux_sym_2767 : List (L ≃ₐ[ℚ] L)) (hls : aux_sym_2767.Nodup)
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod m) (α : Option (σ₀ ⊕ σ₁)) (t : L ≃ₐ[ℚ] L) (o : aux_sym_1797) :
    aux_sym_3825 j c aux_sym_2767 E (α, t) o =
      if α = none ∧ t ∈ aux_sym_2767 then E (none, t) o + c t * E (some (.inr j), t) o else E (α, t) o := by
  induction aux_sym_2767 generalizing α t with
  | nil => simp [aux_sym_3825]
  | cons s aux_sym_2767 ih =>
    rw [List.nodup_cons] at hls
    obtain ⟨hs, hls⟩ := hls
    show zmodDef_11 (aux_sym_3825 j c aux_sym_2767 E) (none, s) (some (.inr j), s) (c s) (α, t) o = _
    simp only [zmodDef_11]
    by_cases hx : (α, t) = (none, s)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
      rw [hx, Function.update_self, ih hls, ih hls]
      simp [hs]
    · rw [Function.update_of_ne hx, ih hls]
      by_cases hα : α = none
      · subst hα
        have aux_sym_1270 : t ≠ s := fun h => hx (by rw [h])
        simp [aux_sym_1270]
      · simp [hα]

open Classical in
theorem alg_hom_zmod_exists_of_nnreal_lem_2 (w : AuxNs1686 L) (P : Nat.Primes) (hP : P ∈ w.aux_sym_5458) (h7 : 7 ≤ (P : ℕ)) {n : ℕ}
    {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (aux_sym_5829 : L ≃ₐ[ℚ] L)
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (hb : ∀ i, AuxNs5949 n (b i))
    (heq : ∀ τ', τ' ≠ aux_sym_5829 → b (none, τ') = b (some (.inr j), τ'))
    (V : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → 𝓞 L) {τ τ₀ τ' : ℝ}
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) (hE : w.algHomZmodDef_5 P n τ E V)
    (u : 𝓞 L) {V₀ : aux_sym_1797 → 𝓞 L} (h_step_2013 : aux_sym_297 (fun o => V₀ o ≠ V none o + u * V (some (.inr j)) o) ≤ τ₀)
    (hτ' : 2 * τ + τ₀ ≤ τ') (hτ : 0 ≤ τ) :
    ∃ E' : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n),
      w.algHomZmodDef_5 P n τ' E' (fun α => Option.elim α V₀ fun γ => V (some γ)) ∧
      w.aux_sym_345.aux_decl_413 P n b E' =
        w.aux_sym_345.aux_decl_413 P n b (zmodDef_11 E (none, aux_sym_5829) (some (.inr j), aux_sym_5829) (w.aux_sym_3555 P n (aux_sym_5829 • u))) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨hU, hpr⟩ := hE
  have h_step_13602 : 0 ≤ τ₀ := le_trans (aux_sym_1069.aux_sym_9130 _) h_step_2013
  let c : (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n) := fun t => w.aux_sym_3555 P n (t • u)
  let aux_sym_5108 : List (L ≃ₐ[ℚ] L) := (Finset.univ.filter (· ≠ aux_sym_5829)).toList
  have h_step_12352 : aux_sym_5108.Nodup := Finset.nodup_toList _
  have hmem : ∀ t, t ∈ aux_sym_5108 ↔ t ≠ aux_sym_5829 := by intro t; simp [aux_sym_5108]
  let E₁ := zmodDef_11 E (none, aux_sym_5829) (some (.inr j), aux_sym_5829) (c aux_sym_5829)
  have hsplit : aux_sym_3825 j c (aux_sym_5108 ++ [aux_sym_5829]) E = aux_sym_3825 j c aux_sym_5108 E₁ := by
    simp only [aux_sym_3825, List.foldr_append]
    rfl
  have aux_sym_3246 : (aux_sym_5108 ++ [aux_sym_5829]).Nodup := by
    rw [List.nodup_append]
    refine ⟨h_step_12352, List.nodup_singleton _, ?_⟩
    intro x hx y hy
    rw [List.mem_singleton] at hy
    subst hy
    exact (hmem x).1 hx
  have h_step_42058 : ∀ α t o, aux_sym_3825 j c aux_sym_5108 E₁ (α, t) o =
      if α = none then E (none, t) o + w.aux_sym_3555 P n (t • u) * E (some (.inr j), t) o else E (α, t) o := by
    intro α t o
    rw [← hsplit, eq_of_alg_hom_zmod_lem j c _ aux_sym_3246]
    by_cases hα : α = none
    · have ht : t ∈ aux_sym_5108 ++ [aux_sym_5829] := by
        by_cases h : t = aux_sym_5829
        · simp [h]
        · exact List.mem_append_left _ ((hmem t).2 h)
      simp [hα, ht, c]
    · simp [hα]
  let qs : List ((Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) × (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ×
      ZMod ((P : ℕ) ^ n)) := aux_sym_5108.map fun t => ((none, t), (some (.inr j), t), c t)
  have hq : qs.foldr (fun q F => zmodDef_11 F q.1 q.2.1 q.2.2) E₁ = aux_sym_3825 j c aux_sym_5108 E₁ := by
    simp only [qs, List.foldr_map]
    rfl
  have hoff : ∀ q ∈ qs, q.1 ≠ (none, aux_sym_5829) ∧ q.1 ≠ (some (.inr j), aux_sym_5829) ∧ q.2.1 ≠ (none, aux_sym_5829) ∧
      q.2.1 ≠ (some (.inr j), aux_sym_5829) := by
    intro q hq
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hq
    have h := (hmem t).1 ht
    simp [h]
  have h_step_51704 : ∀ q ∈ qs, b q.1 = b q.2.1 := by
    intro q hq
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hq
    exact heq t ((hmem t).1 ht)
  have hdisj : (qs.flatMap fun q => [q.1, q.2.1]).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun q hq => ?_, ?_⟩
    · obtain ⟨t, -, rfl⟩ := List.mem_map.1 hq
      simp
    · rw [List.pairwise_map]
      refine h_step_12352.imp fun {t t'} htt' => ?_
      simp only [Function.onFun]
      rw [List.disjoint_left]
      intro x hx hx'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hx'
      rcases hx with rfl | rfl <;> rcases hx' with h | h <;> simp_all
  have hU' : AuxNs2909 fun o (i : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) => E i o := by convert hU
  have hU₁ : AuxNs2909 fun o i => E₁ i o := aux_sym_9833.of_zmod_lem_68 (by simp) hU' (c aux_sym_5829)
  have hR := of_zmod_list_lem_2 (w.aux_sym_345.sys P h7) b hb (i := (none, aux_sym_5829)) (j := (some (.inr j), aux_sym_5829)) (by simp) qs
    hoff h_step_51704 hdisj E₁ hU₁
  dsimp only at hR
  rw [hq] at hR
  obtain ⟨h_step_47397, h_step_51115, -⟩ := hR
  refine ⟨aux_sym_3825 j c aux_sym_5108 E₁, ⟨?_, fun α t => ?_⟩, ?_⟩
  · convert h_step_47397
  · cases α with
    | none =>
      have hsub : {o | aux_sym_3825 j c aux_sym_5108 E₁ (none, t) o ≠ w.aux_sym_3555 P n (t • V₀ o)} ⊆
          ({o | E (none, t) o ≠ w.aux_sym_3555 P n (t • V none o)} ∪
            {o | E (some (.inr j), t) o ≠ w.aux_sym_3555 P n (t • V (some (.inr j)) o)}) ∪
            {o | V₀ o ≠ V none o + u * V (some (.inr j)) o} := by
        intro o ho
        simp only [Set.mem_ofPred_eq, Set.mem_union] at ho ⊢
        by_contra hc
        push Not at hc
        obtain ⟨⟨h1, h2⟩, h3⟩ := hc
        apply ho
        rw [h_step_42058 none t o, if_pos rfl, h1, h2, h3, smul_add, smul_mul', map_add, w.aux_eq_lem_5339 hP]
      calc aux_sym_297 (fun o => aux_sym_3825 j c aux_sym_5108 E₁ (none, t) o ≠ w.aux_sym_3555 P n (t • (Option.elim none V₀ fun γ => V (some γ)) o))
          = aux_sym_297 (fun o => aux_sym_3825 j c aux_sym_5108 E₁ (none, t) o ≠ w.aux_sym_3555 P n (t • V₀ o)) := rfl
        _ ≤ aux_sym_7730.real (({o | E (none, t) o ≠ w.aux_sym_3555 P n (t • V none o)} ∪
            {o | E (some (.inr j), t) o ≠ w.aux_sym_3555 P n (t • V (some (.inr j)) o)}) ∪
            {o | V₀ o ≠ V none o + u * V (some (.inr j)) o}) := MeasureTheory.measureReal_mono hsub
        _ ≤ aux_sym_7730.real ({o | E (none, t) o ≠ w.aux_sym_3555 P n (t • V none o)} ∪
            {o | E (some (.inr j), t) o ≠ w.aux_sym_3555 P n (t • V (some (.inr j)) o)}) +
            aux_sym_7730.real {o | V₀ o ≠ V none o + u * V (some (.inr j)) o} := MeasureTheory.measureReal_union_le _ _
        _ ≤ (aux_sym_7730.real {o | E (none, t) o ≠ w.aux_sym_3555 P n (t • V none o)} +
            aux_sym_7730.real {o | E (some (.inr j), t) o ≠ w.aux_sym_3555 P n (t • V (some (.inr j)) o)}) +
            aux_sym_7730.real {o | V₀ o ≠ V none o + u * V (some (.inr j)) o} := by
          gcongr; exact MeasureTheory.measureReal_union_le _ _
        _ ≤ (τ + τ) + τ₀ := by
          gcongr
          · exact hpr none t
          · exact hpr (some (.inr j)) t
          · exact h_step_2013
        _ ≤ τ' := by linarith
    | some γ =>
      have h1 : aux_sym_3825 j c aux_sym_5108 E₁ (some γ, t) = E (some γ, t) := by
        funext o
        rw [h_step_42058 (some γ) t o]
        simp
      show aux_sym_297 (fun o => aux_sym_3825 j c aux_sym_5108 E₁ (some γ, t) o ≠ w.aux_sym_3555 P n (t • V (some γ) o)) ≤ τ'
      rw [h1]
      exact (hpr (some γ) t).trans (by linarith)
  · rw [aux_sym_9833.AuxNs1686.eq_of_zmod_nnreal_lem_18 w.aux_sym_345 P h7 n b, aux_sym_9833.AuxNs1686.eq_of_zmod_nnreal_lem_18 w.aux_sym_345 P h7 n b, h_step_51115]

end aux_sym_9833.Field.AuxNs305.AuxNs2826
