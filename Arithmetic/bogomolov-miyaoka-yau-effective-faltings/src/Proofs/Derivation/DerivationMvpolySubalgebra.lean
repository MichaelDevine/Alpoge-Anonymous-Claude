module
public import Proofs.MvPolynomial.MvpolyDetDerivLe

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs5494
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs890.aux_sym_7242

namespace AuxNs5369

private theorem aux_sym_10023 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {b : ℕ}
    {P : MvPolynomial σ ℤ} (h : aux_sym_388 b P) : aux_sym_388 b (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using h.2

private theorem aux_lem_9444 {κ ι K : Type} [CommRing K] {g : ℕ} {y : ι → K} {φ : κ → ι}
    (hφ : Function.Injective φ) {x : K} (h : aux_sym_9536 g (y ∘ φ) x) : aux_sym_9536 g y x := by
  obtain ⟨H, h_step_8519, h_step_53716, hH⟩ := h
  have heq : (fun o : Option ι => o.elim x y) ∘ Option.map φ = fun o => o.elim x (y ∘ φ) := by
    funext o
    cases o <;> rfl
  refine ⟨rename (Option.map φ) H, fun h0 => h_step_8519 (rename_injective _ (Option.map_injective hφ) ?_),
    aux_sym_10023 (Option.map_injective hφ) h_step_53716, ?_⟩
  · rw [h0, map_zero]
  · rw [aeval_rename, heq]
    exact hH

private theorem of_subalgebra_lem_44 {M ι κ : Type} [Field M] [CharZero M] {O : ValuationSubring M} {S S' : Set M}
    {ξ : ι → M} {aux_sym_444 : κ → M} {R : Subalgebra ℚ M} (h : AuxNs6188 O S ξ R) (hS : S' ⊆ S)
    (hξ : ∀ j, ∃ l, ξ j = aux_sym_444 l) : AuxNs6188 O S' aux_sym_444 R := by
  obtain ⟨hfg, hO, hmem, hD⟩ := h
  refine ⟨hfg, hO, fun s hs => hmem s (hS hs), fun D h_step_14463 => ?_⟩
  obtain ⟨h₁, h₂⟩ := hD D fun j => by
    obtain ⟨l, hl⟩ := hξ j
    rw [hl]
    exact h_step_14463 l
  exact ⟨h₁, fun s hs => h₂ s (hS hs)⟩

private theorem aux_sym_334 {M σ : Type} [Field M] [CharZero M] [IsEmpty σ] {g : ℕ} {w : σ → M} {x : M}
    (h : AuxNs6360 g w x) : x ∈ (⊥ : Subalgebra ℚ M) := by
  obtain ⟨A, B, -, -, hB, hAB⟩ := h
  rw [eq_C_of_isEmpty A, eq_C_of_isEmpty B, aeval_C, aeval_C] at *
  simp only [algebraMap_int_eq, eq_intCast] at hB hAB
  have hx : x = ((A.coeff 0 / B.coeff 0 : ℚ) : M) := by
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
    exact eq_div_of_mul_eq hB (by rw [mul_comm]; exact hAB)
  rw [hx]
  exact Algebra.mem_bot.2 ⟨_, eq_ratCast _ _⟩

private theorem aux_lem_9373 {M σ ι : Type} [Field M] [CharZero M] [IsEmpty σ] (O : ValuationSubring M)
    (hq : ∀ q : ℚ, (q : M) ∈ O) (g : ℕ) (w : σ → M) (ξ : ι → M) :
    AuxNs6188 O {x | AuxNs6360 g w x} ξ ⊥ := by
  have hD : ∀ (D : Derivation ℚ M M) (r : M), r ∈ (⊥ : Subalgebra ℚ M) → D r = 0 := by
    intro D r hr
    obtain ⟨q, rfl⟩ := Algebra.mem_bot.1 hr
    exact D.map_algebraMap q
  refine ⟨Subalgebra.fg_bot, fun r hr => ?_, fun s hs _ => aux_sym_334 hs, fun D _ => ⟨fun r hr => ?_, fun s hs => ?_⟩⟩
  · obtain ⟨q, rfl⟩ := Algebra.mem_bot.1 hr
    simpa using hq q
  · rw [hD D r hr]
    exact isIntegral_zero
  · rw [hD D s (aux_sym_334 hs), zero_div]
    exact isIntegral_zero

end AuxNs5369

open AuxNs5369 in
theorem aux_lem_21918 : AuxNs5494.AuxNs5369 := by
  intro a G G' hG hG' hAlg h_step_49297 M _ _ _ O n g t hq ht hn
  classical
  have aux_sym_10209 : ∀ k ≤ n, ∀ h, ∃ (α : Fin n → M) (R : Subalgebra ℚ M),
      (∀ j : Fin n, (j : ℕ) < k →
        aux_sym_9536 (G^[2 * k] h) (fun l : {l : Fin n // (l : ℕ) < j} => t l) (α j)) ∧
      AuxNs6188 O {x | aux_sym_9536 h (fun l : {l : Fin n // (l : ℕ) < k} => t l) x}
        (fun l : {l : Fin n // (l : ℕ) < k} => t l - α l) R := by
    intro k
    induction k with
    | zero =>
      intro _ h
      have : IsEmpty {l : Fin n // (l : ℕ) < 0} := ⟨fun l => Nat.not_lt_zero _ l.2⟩
      obtain ⟨R, hR⟩ := hAlg M {l : Fin n // (l : ℕ) < 0} {l : Fin n // (l : ℕ) < 0} O n h t Subtype.val
        (fun l => t l - (0 : Fin n → M) l) ⊥ hq ht hn Subtype.val_injective (aux_lem_9373 O hq _ _ _)
      exact ⟨0, R, fun j hj => absurd hj (Nat.not_lt_zero _), hR⟩
    | succ k ih =>
      intro hk h
      obtain ⟨α, R, h_step_35581, hR⟩ := ih (by omega) (G (G h))
      let aux_sym_2730 : Fin n := ⟨k, by omega⟩
      let e : Option {l : Fin n // (l : ℕ) < k} → Fin n := fun o => o.elim aux_sym_2730 Subtype.val
      have he : Function.Injective e := by
        rintro (_ | a) (_ | b) hab
        · rfl
        · have : k = (b : Fin n) := congrArg Fin.val hab
          exact absurd b.2 (by omega)
        · have : ((a : Fin n) : ℕ) = k := congrArg Fin.val hab
          exact absurd a.2 (by omega)
        · exact congrArg some (Subtype.ext hab)
      obtain ⟨β, R₁, hβ, hR₁⟩ := h_step_49297 M {l : Fin n // (l : ℕ) < k} {l : Fin n // (l : ℕ) < k} O (G h) (t ∘ e)
        (fun l => t l - α l) R (ht.1.comp e he) hR
      obtain ⟨R₂, hR₂⟩ := hAlg M _ _ O n h t e _ R₁ hq ht hn he hR₁
      refine ⟨Function.update α aux_sym_2730 β, R₂, fun j hj => ?_, of_subalgebra_lem_44 hR₂ ?_ ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
        · rw [Function.update_of_ne (fun h' => by rw [h'] at hj; exact lt_irrefl _ hj)]
          have hsize : G^[2 * (k + 1)] h = G^[2 * k] (G (G h)) := by
            rw [show 2 * (k + 1) = 2 * k + 2 by ring, Function.iterate_add_apply]
            rfl
          rw [hsize]
          exact h_step_35581 j hj
        · have hj' : j = aux_sym_2730 := Fin.ext hj
          subst hj'
          rw [Function.update_self]
          exact aux_sym_10705 (hG.aux_le_lem_5421 (i := 2) (by omega) le_rfl) hβ
      · intro x hx
        let φ : {l : Fin n // (l : ℕ) < k + 1} → Option {l : Fin n // (l : ℕ) < k} :=
          fun l => if hl : (l : ℕ) < k then some ⟨l, hl⟩ else none
        have h_step_3547 : ∀ l, e (φ l) = l := by
          intro l
          simp only [φ]
          split_ifs with hl
          · rfl
          · show aux_sym_2730 = (l : Fin n)
            exact Fin.ext (show k = ((l : Fin n) : ℕ) by have := l.2; omega)
        have hφ : Function.Injective φ := fun l m hlm => Subtype.ext (by rw [← h_step_3547 l, ← h_step_3547 m, hlm])
        have hcomp : (t ∘ e) ∘ φ = fun l : {l : Fin n // (l : ℕ) < k + 1} => t l := by
          funext l
          simp only [Function.comp_apply, h_step_3547]
        exact aux_lem_9444 hφ (hcomp ▸ hx)
      · rintro (_ | m)
        · refine ⟨⟨aux_sym_2730, Nat.lt_succ_self k⟩, ?_⟩
          show (t ∘ e) none - β = t aux_sym_2730 - Function.update α aux_sym_2730 β aux_sym_2730
          rw [Function.update_self]
          rfl
        · refine ⟨⟨m, Nat.lt_succ_of_lt m.2⟩, ?_⟩
          have hm : (m : Fin n) ≠ aux_sym_2730 := fun h' =>
            absurd (congrArg Fin.val h') (show ((m : Fin n) : ℕ) ≠ k from m.2.ne)
          show t m - α m = t m - Function.update α aux_sym_2730 β m
          rw [Function.update_of_ne hm]
  obtain ⟨α, R, h_step_35581, hR⟩ := aux_sym_10209 n le_rfl g
  refine ⟨α, R, fun j => ?_, of_subalgebra_lem_44 hR (fun x hx => ?_) fun l => ⟨l, rfl⟩⟩
  · have hsize : G^[2 * n] g ≤ G' g :=
      (hG.aux_le_lem_5421 (by omega) le_rfl).trans (hG' g)
    refine aux_lem_9444 (φ := fun l : Set.Iio j => (⟨l, Set.mem_Iio.1 l.2⟩ : {l : Fin n // (l : ℕ) < j}))
      (fun l m hlm => Subtype.ext (congrArg Subtype.val hlm)) ?_
    exact aux_sym_10705 hsize (h_step_35581 j j.isLt)
  · exact aux_lem_9444 (φ := fun j : Fin n => (⟨j, j.isLt⟩ : {l : Fin n // (l : ℕ) < n}))
      (fun l m hlm => congrArg Subtype.val hlm) hx

end aux_sym_5167.AuxNs5494
