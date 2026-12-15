module
public import Proofs.PolynomialRings.PolynomialRingsNs1842LogLe14

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs1842
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs390

namespace PolynomialRingsNs1800

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1020 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {b : ℕ}
    {P : MvPolynomial σ ℤ} (h : Bounded2 b P) : Bounded2 b (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using h.2

private theorem polynomial_rings_prop_of_inj_lem_18 {κ ι K : Type} [CommRing K] {g : ℕ} {y : ι → K} {φ : κ → ι}
    (hφ : Function.Injective φ) {x : K} (h : AlgOfSize g (y ∘ φ) x) : AlgOfSize g y x := by
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, hH⟩ := h
  have heq : (fun o : Option ι => o.elim x y) ∘ Option.map φ = fun o => o.elim x (y ∘ φ) := by
    funext o
    cases o <;> rfl
  refine ⟨rename (Option.map φ) H, fun h0 => h_ne_zero_hyp_280 (rename_injective _ (Option.map_injective hφ) ?_),
    polynomial_rings_prop_of_mvpoly_poly_lem_1020 (Option.map_injective hφ) h_step_hyp_60686, ?_⟩
  · rw [h0, map_zero]
  · rw [aeval_rename, heq]
    exact hH

private theorem polynomial_rings_prop_lem_1596 {M ι κ : Type} [Field M] [CharZero M] {O : ValuationSubring M} {S S' : Set M}
    {ξ : ι → M} {val_fld_48 : κ → M} {R : Subalgebra ℚ M} (h : IsModel O S ξ R) (hS : S' ⊆ S)
    (hξ : ∀ j, ∃ l, ξ j = val_fld_48 l) : IsModel O S' val_fld_48 R := by
  obtain ⟨hfg, hO, hmem, hD⟩ := h
  refine ⟨hfg, hO, fun s hs => hmem s (hS hs), fun D h_ne_zero_hyp_490 => ?_⟩
  obtain ⟨h₁, h₂⟩ := hD D fun j => by
    obtain ⟨l, hl⟩ := hξ j
    rw [hl]
    exact h_ne_zero_hyp_490 l
  exact ⟨h₁, fun s hs => h₂ s (hS hs)⟩

private theorem submodule_iff_lem_2 {M σ : Type} [Field M] [CharZero M] [IsEmpty σ] {g : ℕ} {w : σ → M} {x : M}
    (h : QuotOfSize g w x) : x ∈ (⊥ : Subalgebra ℚ M) := by
  obtain ⟨A, B, -, -, hB, hAB⟩ := h
  rw [eq_C_of_isEmpty A, eq_C_of_isEmpty B, aeval_C, aeval_C] at *
  simp only [algebraMap_int_eq, eq_intCast] at hB hAB
  have hx : x = ((A.coeff 0 / B.coeff 0 : ℚ) : M) := by
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
    exact eq_div_of_mul_eq hB (by rw [mul_comm]; exact hAB)
  rw [hx]
  exact Algebra.mem_bot.2 ⟨_, eq_ratCast _ _⟩

private theorem abs_prop_lem_28 {M σ ι : Type} [Field M] [CharZero M] [IsEmpty σ] (O : ValuationSubring M)
    (hq : ∀ q : ℚ, (q : M) ∈ O) (g : ℕ) (w : σ → M) (ξ : ι → M) :
    IsModel O {x | QuotOfSize g w x} ξ ⊥ := by
  have hD : ∀ (D : Derivation ℚ M M) (r : M), r ∈ (⊥ : Subalgebra ℚ M) → D r = 0 := by
    intro D r hr
    obtain ⟨q, rfl⟩ := Algebra.mem_bot.1 hr
    exact D.map_algebraMap q
  refine ⟨Subalgebra.fg_bot, fun r hr => ?_, fun s hs _ => submodule_iff_lem_2 hs, fun D _ => ⟨fun r hr => ?_, fun s hs => ?_⟩⟩
  · obtain ⟨q, rfl⟩ := Algebra.mem_bot.1 hr
    simpa using hq q
  · rw [hD D r hr]
    exact isIntegral_zero
  · rw [hD D s (submodule_iff_lem_2 hs), zero_div]
    exact isIntegral_zero

end PolynomialRingsNs1800

open PolynomialRingsNs1800 in
theorem abs_exists_lem_368 : PolynomialRingsNs1842.PolynomialRingsNs1800 := by
  intro a G G' hG hG' hAlg h_step_hyp_55670 M _ _ _ O n g t hq ht hn
  classical
  have card_le_lem_1152 : ∀ k ≤ n, ∀ h, ∃ (α : Fin n → M) (R : Subalgebra ℚ M),
      (∀ j : Fin n, (j : ℕ) < k →
        AlgOfSize (G^[2 * k] h) (fun l : {l : Fin n // (l : ℕ) < j} => t l) (α j)) ∧
      IsModel O {x | AlgOfSize h (fun l : {l : Fin n // (l : ℕ) < k} => t l) x}
        (fun l : {l : Fin n // (l : ℕ) < k} => t l - α l) R := by
    intro k
    induction k with
    | zero =>
      intro _ h
      have : IsEmpty {l : Fin n // (l : ℕ) < 0} := ⟨fun l => Nat.not_lt_zero _ l.2⟩
      obtain ⟨R, hR⟩ := hAlg M {l : Fin n // (l : ℕ) < 0} {l : Fin n // (l : ℕ) < 0} O n h t Subtype.val
        (fun l => t l - (0 : Fin n → M) l) ⊥ hq ht hn Subtype.val_injective (abs_prop_lem_28 O hq _ _ _)
      exact ⟨0, R, fun j hj => absurd hj (Nat.not_lt_zero _), hR⟩
    | succ k ih =>
      intro hk h
      obtain ⟨α, R, h_eq_hyp_6180, hR⟩ := ih (by omega) (G (G h))
      let IsCoreArithmeticLePred110 : Fin n := ⟨k, by omega⟩
      let e : Option {l : Fin n // (l : ℕ) < k} → Fin n := fun o => o.elim IsCoreArithmeticLePred110 Subtype.val
      have he : Function.Injective e := by
        rintro (_ | a) (_ | b) hab
        · rfl
        · have : k = (b : Fin n) := congrArg Fin.val hab
          exact absurd b.2 (by omega)
        · have : ((a : Fin n) : ℕ) = k := congrArg Fin.val hab
          exact absurd a.2 (by omega)
        · exact congrArg some (Subtype.ext hab)
      obtain ⟨β, R₁, hβ, hR₁⟩ := h_step_hyp_55670 M {l : Fin n // (l : ℕ) < k} {l : Fin n // (l : ℕ) < k} O (G h) (t ∘ e)
        (fun l => t l - α l) R (ht.1.comp e he) hR
      obtain ⟨R₂, hR₂⟩ := hAlg M _ _ O n h t e _ R₁ hq ht hn he hR₁
      refine ⟨Function.update α IsCoreArithmeticLePred110 β, R₂, fun j hj => ?_, polynomial_rings_prop_lem_1596 hR₂ ?_ ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
        · rw [Function.update_of_ne (fun h' => by rw [h'] at hj; exact lt_irrefl _ hj)]
          have hsize : G^[2 * (k + 1)] h = G^[2 * k] (G (G h)) := by
            rw [show 2 * (k + 1) = 2 * k + 2 by ring, Function.iterate_add_apply]
            rfl
          rw [hsize]
          exact h_eq_hyp_6180 j hj
        · have hj' : j = IsCoreArithmeticLePred110 := Fin.ext hj
          subst hj'
          rw [Function.update_self]
          exact artin_galois_prop_lem_3028 (hG.combinatorics_graph_le_lem_1586 (i := 2) (by omega) le_rfl) hβ
      · intro x hx
        let φ : {l : Fin n // (l : ℕ) < k + 1} → Option {l : Fin n // (l : ℕ) < k} :=
          fun l => if hl : (l : ℕ) < k then some ⟨l, hl⟩ else none
        have h_step_hyp_4032 : ∀ l, e (φ l) = l := by
          intro l
          simp only [φ]
          split_ifs with hl
          · rfl
          · show IsCoreArithmeticLePred110 = (l : Fin n)
            exact Fin.ext (show k = ((l : Fin n) : ℕ) by have := l.2; omega)
        have hφ : Function.Injective φ := fun l m hlm => Subtype.ext (by rw [← h_step_hyp_4032 l, ← h_step_hyp_4032 m, hlm])
        have hcomp : (t ∘ e) ∘ φ = fun l : {l : Fin n // (l : ℕ) < k + 1} => t l := by
          funext l
          simp only [Function.comp_apply, h_step_hyp_4032]
        exact polynomial_rings_prop_of_inj_lem_18 hφ (hcomp ▸ hx)
      · rintro (_ | m)
        · refine ⟨⟨IsCoreArithmeticLePred110, Nat.lt_succ_self k⟩, ?_⟩
          show (t ∘ e) none - β = t IsCoreArithmeticLePred110 - Function.update α IsCoreArithmeticLePred110 β IsCoreArithmeticLePred110
          rw [Function.update_self]
          rfl
        · refine ⟨⟨m, Nat.lt_succ_of_lt m.2⟩, ?_⟩
          have hm : (m : Fin n) ≠ IsCoreArithmeticLePred110 := fun h' =>
            absurd (congrArg Fin.val h') (show ((m : Fin n) : ℕ) ≠ k from m.2.ne)
          show t m - α m = t m - Function.update α IsCoreArithmeticLePred110 β m
          rw [Function.update_of_ne hm]
  obtain ⟨α, R, h_eq_hyp_6180, hR⟩ := card_le_lem_1152 n le_rfl g
  refine ⟨α, R, fun j => ?_, polynomial_rings_prop_lem_1596 hR (fun x hx => ?_) fun l => ⟨l, rfl⟩⟩
  · have hsize : G^[2 * n] g ≤ G' g :=
      (hG.combinatorics_graph_le_lem_1586 (by omega) le_rfl).trans (hG' g)
    refine polynomial_rings_prop_of_inj_lem_18 (φ := fun l : Set.Iio j => (⟨l, Set.mem_Iio.1 l.2⟩ : {l : Fin n // (l : ℕ) < j}))
      (fun l m hlm => Subtype.ext (congrArg Subtype.val hlm)) ?_
    exact artin_galois_prop_lem_3028 hsize (h_eq_hyp_6180 j j.isLt)
  · exact polynomial_rings_prop_of_inj_lem_18 (φ := fun j : Fin n => (⟨j, j.isLt⟩ : {l : Fin n // (l : ℕ) < n}))
      (fun l m hlm => congrArg Subtype.val hlm) hx

end Arithmetic2.PolynomialRingsNs1842
