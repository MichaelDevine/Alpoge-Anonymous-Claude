module

public import Proofs.ArtinGalois.ArtinGaloisNs200ZmodPrimeZmod
public import Proofs.ArtinGalois.QuantitativeArtinGalois706
public import Proofs.ArtinGalois.QuantitativeLogSumLePart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs982
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs200

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L)

theorem card_zmod_prop_of_prime_lem {P : Nat.Primes} (hP : P ∈ w.IsMultiplicativeSpectrumPoint) (n : ℕ) {q q' : ℕ} [NeZero q] [NeZero q'] (Q : ℕ)
    (hPQ : (P : ℕ) ^ n ≤ Q) (hQ : Q ≤ q) (hQ' : Q ≤ q') {X : towerBound → convexMeasureDef_696 w.D q} {Y : towerBound → convexMeasureDef_696 w.D q'}
    (hXY : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y)) :
    ∃ E : Fin 2 × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n),
      w.IsPrimeZmodPropPred2 P n ((Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / Q) E ![w.artinGaloisDef_1058 1 X, w.artinGaloisDef_1058 1 Y] := by
  classical
  let matrixMatrixDef_250 : Fin 2 → ℕ := ![q, q']
  haveI : ∀ α, NeZero (matrixMatrixDef_250 α) := fun α => by
    obtain rfl | rfl : α = 0 ∨ α = 1 := by fin_cases α <;> simp
    · exact ‹NeZero q›
    · exact ‹NeZero q'›
  let e := (piFinTwoEquiv fun α => convexMeasureDef_696 w.D (matrixMatrixDef_250 α)).symm
  let absDef_552 : ∀ α, towerBound → convexMeasureDef_696 w.D (matrixMatrixDef_250 α) := fun α o => e (X o, Y o) α
  have h_fin_place_prod_eq_hyp_2 : MatrixLinearNs1134 fun o α => absDef_552 α o := PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hXY e
  have hQf : ∀ α, Q ≤ matrixMatrixDef_250 α := fun α => by
    obtain rfl | rfl : α = 0 ∨ α = 1 := by fin_cases α <;> simp
    · exact hQ
    · exact hQ'
  obtain ⟨E, hE⟩ := w.card_zmod_eq_of_prime_lem_6 hP n (ν := Fin 2) (q := matrixMatrixDef_250) Q hPQ hQf absDef_552 h_fin_place_prod_eq_hyp_2
  refine ⟨E, ?_⟩
  have hV : (fun α => w.artinGaloisDef_1058 1 (absDef_552 α)) = ![w.artinGaloisDef_1058 1 X, w.artinGaloisDef_1058 1 Y] := by
    funext α
    obtain rfl | rfl : α = 0 ∨ α = 1 := by fin_cases α <;> simp
    · rfl
    · rfl
  rw [← hV]
  exact hE

theorem artin_galois_prop_of_prime_zmod_lem_14 {P : Nat.Primes} (hP : P ∈ w.IsMultiplicativeSpectrumPoint) {n : ℕ} {ε δ : ℝ}
    {E : Fin 2 × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n)} {V W V' : towerBound → 𝓞 L}
    (hE : w.IsPrimeZmodPropPred2 P n ε E ![V, W]) (s : 𝓞 L) (hs : s = 1 ∨ s = -1)
    (h : card_abs_prod_le_lem (fun o => V' o ≠ V o + s * W o) ≤ δ) :
    w.IsPrimeZmodPropPred2 P n (δ + 2 * ε) (zmodPrimeZmodDef (w.matrix_linear_exists_lem_470 P n s) E) ![V', W] := by
  classical
  unfold AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.IsPrimeZmodPropPred2 at hE ⊢
  obtain ⟨hU, hpr⟩ := hE
  have hε : 0 ≤ ε := le_trans measureReal_nonneg (hpr 0 1)
  have hδ : 0 ≤ δ := le_trans measureReal_nonneg h
  refine ⟨?_, fun α τ' => ?_⟩
  · let F : ZMod ((P : ℕ) ^ n) → (Fin 2 × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) →
        (Fin 2 × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
      fun σ e i => if i.1 = 0 then e i + σ * e (1, i.2) else e i
    have hF : ∀ σ e, F (-σ) (F σ e) = e := by
      intro σ e
      funext i
      by_cases hi : i.1 = 0
      · simp only [F, hi, if_true, if_neg (one_ne_zero : (1 : Fin 2) ≠ 0)]
        ring
      · simp only [F, hi, if_false]
    let eqv : (Fin 2 × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) ≃ (Fin 2 × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
      { toFun := F (w.matrix_linear_exists_lem_470 P n s)
        invFun := F (-w.matrix_linear_exists_lem_470 P n s)
        left_inv := hF _
        right_inv := fun e => by simpa using hF (-w.matrix_linear_exists_lem_470 P n s) e }
    have hU' : MatrixLinearNs1134 (fun o i => E i o) := by convert hU
    convert PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hU' eqv
    rfl
  · have h_mem_hyp_4058 : τ' • s = s := by
      rcases hs with rfl | rfl
      · exact smul_one τ'
      · rw [smul_neg, smul_one]
    obtain rfl | rfl : α = 0 ∨ α = 1 := by fin_cases α <;> simp
    · have h0 := hpr 0 τ'
      have h1 := hpr 1 τ'
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h0 h1 ⊢
      have hsub : {o | zmodPrimeZmodDef (w.matrix_linear_exists_lem_470 P n s) E (0, τ') o ≠ w.matrix_linear_exists_lem_470 P n (τ' • V' o)} ⊆
          ({o | E (0, τ') o ≠ w.matrix_linear_exists_lem_470 P n (τ' • V o)} ∪ {o | E (1, τ') o ≠ w.matrix_linear_exists_lem_470 P n (τ' • W o)}) ∪
            {o | V' o ≠ V o + s * W o} := by
        intro o ho
        by_contra hn
        simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hn
        apply ho
        obtain ⟨⟨e0, e1⟩, coreArithmeticDef_2818⟩ := hn
        simp only [zmodPrimeZmodDef, if_true]
        rw [e0, e1, coreArithmeticDef_2818, smul_add, smul_mul', h_mem_hyp_4058, map_add, w.matrix_eq_lem_990 hP]
      calc card_abs_prod_le_lem (fun o => zmodPrimeZmodDef (w.matrix_linear_exists_lem_470 P n s) E (0, τ') o ≠ w.matrix_linear_exists_lem_470 P n (τ' • V' o))
          ≤ CoreArithmeticInjNs2.real (({o | E (0, τ') o ≠ w.matrix_linear_exists_lem_470 P n (τ' • V o)} ∪
              {o | E (1, τ') o ≠ w.matrix_linear_exists_lem_470 P n (τ' • W o)}) ∪ {o | V' o ≠ V o + s * W o}) :=
            measureReal_mono hsub
        _ ≤ (ε + ε) + δ := by
            refine (measureReal_union_le _ _).trans (add_le_add ?_ h)
            exact (measureReal_union_le _ _).trans (add_le_add h0 h1)
        _ = δ + 2 * ε := by ring
    · have h1 := hpr 1 τ'
      simp only [Matrix.cons_val_one, Matrix.head_cons] at h1 ⊢
      have h_coeff_eq_hyp_48 : ∀ o, zmodPrimeZmodDef (w.matrix_linear_exists_lem_470 P n s) E (1, τ') o = E (1, τ') o := fun o => by
        simp only [zmodPrimeZmodDef, if_neg (one_ne_zero : (1 : Fin 2) ≠ 0)]
      simp only [h_coeff_eq_hyp_48]
      linarith

end ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs982
