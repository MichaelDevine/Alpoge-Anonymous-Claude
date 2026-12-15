module
public import Proofs.PolynomialRings.PolynomialRingsNs464WittSubspace270

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs464
open AbcStatement NumberField MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs1664

variable {P : Pair} {m k t N : ℕ} {u : Fin t → P.K} {f : Fin N → P.K}

private theorem artin_galois_mem_of_mvpoly_poly_lem_90 {L : Type} [Field L] {σ : Type} (O : ValuationSubring L) (y : σ → L)
    (hy : ∀ i, y i ∈ O) (p : MvPolynomial σ ℤ) : aeval y p ∈ O := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hy i)

private theorem polynomial_rings_ne_zero_of_val_lem_4 {L : Type} [Field L] (O : ValuationSubring L) {c : L}
    (h : O.valuation c = 1) : c ≠ 0 ∧ c ∈ O ∧ c⁻¹ ∈ O := by
  refine ⟨?_, (O.valuation_le_one_iff c).1 h.le, (O.valuation_le_one_iff _).1 ?_⟩
  · rintro rfl
    rw [map_zero] at h
    exact zero_ne_one h
  · rw [map_inv₀, h, inv_one]

private theorem polynomial_rings_eq_lem_1776 {L : Type} [Field L] (a x J J' : L) (hx : x ≠ 0) (matrix_eq_zero_lem_168 : J ≠ 0)
    (hJ' : J' ≠ 0) :
    a / (x ^ k * J ^ m) = a / (x ^ k * J' ^ m) * (J' / J) ^ m := by
  rw [div_pow]
  field_simp

theorem val_le_lem_160 {L : Type} [Field L] (O : ValuationSubring L) {c : L}
    (hc : c ≠ 0) (h : c⁻¹ ∈ O) : 1 ≤ O.valuation c := by
  have h1 := (O.valuation_le_one_iff _).2 h
  have h2 : O.valuation c * O.valuation c⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  calc 1 = O.valuation c * O.valuation c⁻¹ := h2.symm
    _ ≤ O.valuation c * 1 := by gcongr
    _ = O.valuation c := mul_one _

theorem val_eq_lem_458 {L : Type} [Field L] (O : ValuationSubring L) {c : L}
    (hc : c ≠ 0) (h : c ∈ O) (h' : c⁻¹ ∈ O) : O.valuation c = 1 :=
  le_antisymm ((O.valuation_le_one_iff c).2 h) (val_le_lem_160 O hc h')

theorem polynomial_rings_ne_zero_lem_266 (hF : IsMatrixLinearEqPred736 P m k u f) :
    ∃ I : Fin P.n → Fin t, P.matrixDetDef_90 (u ∘ I) ≠ 0 := by
  obtain ⟨I, hI, -⟩ :=
    hF ⊤ 0 (fun _ => ValuationSubring.mem_top _) (fun _ => ValuationSubring.mem_top _)
  exact ⟨I, hI⟩

theorem polynomial_rings_mem_lem_426 (hF : IsMatrixLinearEqPred736 P m k u f) (O : ValuationSubring P.K)
    (hQ : ∀ q : ℚ, (q : P.K) ∈ O) (b : Fin (P.M + 1)) (hb : ∀ i, P.x i / P.x b ∈ O)
    (I : Fin P.n → Fin t) (hI0 : P.matrixDetDef_90 (u ∘ I) ≠ 0)
    (hI : ∀ I' : Fin P.n → Fin t, P.matrixDetDef_90 (u ∘ I') ≠ 0 →
      P.matrixDetDef_90 (u ∘ I') / P.matrixDetDef_90 (u ∘ I) ∈ O) (i : Fin N) :
    f i / (P.x b ^ k * P.matrixDetDef_90 (u ∘ I) ^ m) ∈ O := by
  obtain ⟨I', hI', hf, -⟩ := hF O b hQ hb
  rw [polynomial_rings_eq_lem_1776 _ _ _ _ (P.x_ne b) hI0 hI']
  exact mul_mem (hf i) (pow_mem (hI I' hI') m)

theorem polynomial_rings_prop_lem_144 (hF : IsMatrixLinearEqPred736 P m k u f) (O : ValuationSubring P.K)
    (hQ : ∀ q : ℚ, (q : P.K) ∈ O) (b : Fin (P.M + 1)) (hb : ∀ i, P.x i / P.x b ∈ O) (j : Fin P.r)
    (hj0 : aeval (fun i => P.x i / P.x b) (P.g j) ≠ 0)
    (hj : (aeval (fun i => P.x i / P.x b) (P.g j))⁻¹ ∈ O)
    (U : Set (Fin t)) (I : Fin P.n → Fin t) (hI0 : P.matrixDetDef_90 (u ∘ I) ≠ 0)
    (hI : ∀ I' : Fin P.n → Fin t, (∀ l, I' l ∈ U) → P.matrixDetDef_90 (u ∘ I') ≠ 0 →
      P.matrixDetDef_90 (u ∘ I') / P.matrixDetDef_90 (u ∘ I) ∈ O) (i : Fin N) :
    f i / (P.x b ^ k * P.matrixDetDef_90 (u ∘ I) ^ m) ∈ O ∨
      ∃ l ∉ U, u l ≠ 0 ∧ u l ∈ O ∧ (u l)⁻¹ ∈ O := by
  obtain ⟨I', hI', hf, hu⟩ := hF O b hQ hb
  have core_arithmetic_eq_lem_15176 := hu ⟨j, val_eq_lem_458 O hj0 (artin_galois_mem_of_mvpoly_poly_lem_90 O _ hb _) hj⟩
  by_cases core_arithmetic_eq_lem_7230 : ∀ l, I' l ∈ U
  · left
    rw [polynomial_rings_eq_lem_1776 _ _ _ _ (P.x_ne b) hI0 hI']
    exact mul_mem (hf i) (pow_mem (hI I' core_arithmetic_eq_lem_7230 hI') m)
  · push Not at core_arithmetic_eq_lem_7230
    obtain ⟨l, hl⟩ := core_arithmetic_eq_lem_7230
    exact Or.inr ⟨I' l, hl, polynomial_rings_ne_zero_of_val_lem_4 O (core_arithmetic_eq_lem_15176 l)⟩

theorem polynomial_rings_exists_lem_696 (hF : IsMatrixLinearEqPred736 P m k u f) (O : ValuationSubring P.K)
    (hQ : ∀ q : ℚ, (q : P.K) ∈ O) (b : Fin (P.M + 1)) (hb : ∀ i, P.x i / P.x b ∈ O) (j : Fin P.r)
    (hj0 : aeval (fun i => P.x i / P.x b) (P.g j) ≠ 0)
    (hj : (aeval (fun i => P.x i / P.x b) (P.g j))⁻¹ ∈ O)
    (U : Set (Fin t)) (hU : ∀ I : Fin P.n → Fin t, (∀ l, I l ∈ U) → P.matrixDetDef_90 (u ∘ I) = 0) :
    ∃ l ∉ U, u l ≠ 0 ∧ u l ∈ O ∧ (u l)⁻¹ ∈ O := by
  obtain ⟨I', hI', -, hu⟩ := hF O b hQ hb
  have core_arithmetic_eq_lem_15176 := hu ⟨j, val_eq_lem_458 O hj0 (artin_galois_mem_of_mvpoly_poly_lem_90 O _ hb _) hj⟩
  by_cases core_arithmetic_eq_lem_7230 : ∀ l, I' l ∈ U
  · exact absurd (hU I' core_arithmetic_eq_lem_7230) hI'
  · push Not at core_arithmetic_eq_lem_7230
    obtain ⟨l, hl⟩ := core_arithmetic_eq_lem_7230
    exact ⟨I' l, hl, polynomial_rings_ne_zero_of_val_lem_4 O (core_arithmetic_eq_lem_15176 l)⟩

end Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs464
