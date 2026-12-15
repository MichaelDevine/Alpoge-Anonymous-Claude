module
public import Proofs.PolynomialRings.PolynomialRingsNs284PolynomialRings1166

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs284
open MvPolynomial
variable {S : Type} [Fintype S] [DecidableEq S] {r : ℕ} {k : Type} [Field k] {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem polynomial_rings_prop_lem_1454 {Λ : Fin (r + 1) → Finset (Fin (r + 1))} {j : Fin (dim S r + 1)}
    (h : mvpolyPolyDef_1274 (S := S) Λ j = ∅) : ((abelianHeightsDef_4 S r).symm j).2 = none ∧ Λ ((abelianHeightsDef_4 S r).symm j).1 = ∅ := by
  constructor
  · by_contra coeff_ne_zero_of_val_lem
    have : j ∈ mvpolyPolyDef_1274 (S := S) Λ j := by simp [mvpolyPolyDef_1274, coeff_ne_zero_of_val_lem]
    simp [h] at this
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro l hl
    have : abelianHeightsDef_4 S r (l, ((abelianHeightsDef_4 S r).symm j).2) ∈ mvpolyPolyDef_1274 (S := S) Λ j := by simp [mvpolyPolyDef_1274, hl]
    simp [h] at this

variable {L : Type} [Field L] [Algebra k L]

theorem polynomial_rings_eq_lem_5034 (ω : PolynomialRingsNs1216 ρ) (a : Fin ω.g) (o : Fin (r + 1)) {x : Fin (dim S r + 1) → L}
    (hx : x (abelianHeightsDef_4 S r (o, none)) = 1) (D : L → L) :
    (polynomialRingsDef_1166 S ω).value_2 (cardDef_118 S ω.g (.inl a)) (abelianHeightsDef_4 S r (o, none)) x D =
      ω.value_2 a o (fun l => x (abelianHeightsDef_4 S r (l, none))) D := by
  simp only [PolynomialRingsNs1216.value_2, polynomialRingsDef_1166, coeff, Equiv.symm_apply_apply]
  rw [← Equiv.sum_comp (abelianHeightsDef_4 S r)]
  simp only [Equiv.symm_apply_apply, mvpolyPolyMvpolyDef_312, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_eq_single none]
  · simp [Y, hx, aeval_rename, Function.comp_def]
  · intro κ _ hκ
    simp [hκ]
  · simp

theorem polynomial_rings_eq_lem_6684 (ω : PolynomialRingsNs1216 ρ) (s : S) (j : Fin 2) (o : Fin (r + 1)) {x : Fin (dim S r + 1) → L}
    (hx : x (abelianHeightsDef_4 S r (o, none)) = 1) (D : Derivation k L L) :
    (polynomialRingsDef_1166 S ω).value_2 (cardDef_118 S ω.g (.inr (s, j))) (abelianHeightsDef_4 S r (o, none)) x D =
      x (abelianHeightsDef_4 S r (o, den s j)) * D (x (abelianHeightsDef_4 S r (o, abelian_heights_le_lem_14 s j))) := by
  simp only [PolynomialRingsNs1216.value_2, polynomialRingsDef_1166, coeff, Equiv.symm_apply_apply]
  rw [← Equiv.sum_comp (abelianHeightsDef_4 S r)]
  simp only [Equiv.symm_apply_apply]
  have coeff_ne_zero_of_val_lem : ((o, none) : Fin (r + 1) × CoreArithmeticNs1836 S) ≠ (o, abelian_heights_le_lem_14 s j) := by simp [abelian_heights_le_lem_14]
  rw [Fintype.sum_eq_add (o, none) (o, abelian_heights_le_lem_14 s j) coeff_ne_zero_of_val_lem]
  · have h1 : (abelian_heights_le_lem_14 s j : CoreArithmeticNs1836 S) ≠ none := by simp [abelian_heights_le_lem_14]
    simp [mvpolyPolyDef_174, Y, hx, h1]
  · rintro p ⟨h1, h2⟩
    simp [mvpolyPolyDef_174, h1, h2]

variable {x : Fin (dim S r + 1) → L} (hx : ∀ i, aeval x (eqns (S := S) ρ i) = 0)
include hx

theorem polynomial_rings_eq_lem_1242 {o : Fin (r + 1)} (ho : x (abelianHeightsDef_4 S r (o, none)) = 1) (l : Fin (r + 1)) (κ : CoreArithmeticNs1836 S) :
    x (abelianHeightsDef_4 S r (l, κ)) = x (abelianHeightsDef_4 S r (l, none)) * x (abelianHeightsDef_4 S r (o, κ)) := by
  have h := hx (.inl ((l, κ), (o, none)))
  simp only [eqns, Y, map_sub, map_mul, aeval_X, ho] at h
  linear_combination h

theorem polynomial_rings_eq_lem_442 (l : Fin (r + 1)) (s : S) :
    x (abelianHeightsDef_4 S r (l, some (s, 0))) * x (abelianHeightsDef_4 S r (l, some (s, 1))) = x (abelianHeightsDef_4 S r (l, none)) ^ 2 ∧
    x (abelianHeightsDef_4 S r (l, some (s, 2))) + x (abelianHeightsDef_4 S r (l, some (s, 0))) = x (abelianHeightsDef_4 S r (l, none)) ∧
    x (abelianHeightsDef_4 S r (l, some (s, 2))) * x (abelianHeightsDef_4 S r (l, some (s, 3))) = x (abelianHeightsDef_4 S r (l, none)) ^ 2 := by
  have h0 := hx (.inr (.inr (l, s, 0)))
  have h1 := hx (.inr (.inr (l, s, 1)))
  have h2 := hx (.inr (.inr (l, s, 2)))
  simp [eqns, mvpolyPolyAbsDef_2, Y] at h0 h1 h2
  exact ⟨by linear_combination h0, by linear_combination h1, by linear_combination h2⟩

end Corollaries.LogCotangent.PolynomialRingsNs284
