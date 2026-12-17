module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation24
public import Proofs.Derivation.DerivationMatrixDetEq7
public import Proofs.MvPolynomial.MvpolyFinsetCoeff16
public import Proofs.MvPolynomial.MvpolyMem2
public import Proofs.Derivation.DerivationMatrixDetEq6

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs2660.AuxNs3507
open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.AuxNs1934.AuxNs228 aux_sym_5167.AuxNs890 aux_sym_5167.AuxNs890.AuxNs5351

theorem sum_prod_eq_lem_33 {K : Type*} [Field K] {t m : ℕ} (c : Fin t → K) (w : Fin t → Fin m → K) (J : K) :
    (∑ a, c a * ∏ e, w a e) / J ^ m = ∑ a, c a * ∏ e, (w a e / J) := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_div_assoc]

theorem aeval_mem_of_mvpoly_lem_14 (P : Pair) (b : Fin (P.M + 1)) (p : MvPolynomial (Fin (P.M + 1)) ℤ) :
    aeval (fun i => P.x i / P.x b) p ∈ P.aux_sym_7565 b := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, eq_intCast]; exact intCast_mem _ a
  | add p p' hp hp' => rw [map_add]; exact add_mem hp hp'
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (Algebra.subset_adjoin (Set.mem_range_self i))

theorem eq_of_aeval_lem_8 (P : Pair) (O : ValuationSubring P.K) (b : Fin (P.M + 1))
    (hQ : ∀ q : ℚ, (q : P.K) ∈ O) (hx : ∀ i, P.x i / P.x b ∈ O) (q : PrimeSpectrum (P.aux_sym_7565 b))
    (hq : ∀ s : P.aux_sym_7565 b, s ∉ q.asIdeal → O.valuation (s : P.K) = 1) {j : Fin P.r}
    (hj : O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1) {u : P.K} (hu : P.aevalDef_2 b q u) :
    O.valuation u = 1 ∧ ∃ s ∈ P.aux_sym_7565 b, O.valuation s = 1 ∧ s * u ∈ P.aux_sym_7565 b := by
  obtain ⟨hu0, hreg⟩ := hu
  obtain ⟨N, h1, h2⟩ := hreg j
  have hle := (O.valuation_le_one_iff _).2 (aux_mem_lem_1338 P O b hQ hx q hq h1)
  have hle' := (O.valuation_le_one_iff _).2 (aux_mem_lem_1338 P O b hQ hx q hq h2)
  rw [map_mul, map_pow, hj, one_pow, one_mul] at hle hle'
  have hmul : O.valuation u * O.valuation u⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hu0, map_one]
  refine ⟨le_antisymm hle ?_, ?_⟩
  · calc (1 : _) = O.valuation u * O.valuation u⁻¹ := hmul.symm
      _ ≤ O.valuation u * 1 := by gcongr
      _ = O.valuation u := mul_one _
  · obtain ⟨s, hs, aux_sym_10045⟩ := h1
    refine ⟨s * aeval (fun i => P.x i / P.x b) (P.g j) ^ N,
      mul_mem s.2 (pow_mem (aeval_mem_of_mvpoly_lem_14 P b (P.g j)) N), ?_, ?_⟩
    · rw [map_mul, map_pow, hj, one_pow, mul_one, hq s hs]
    · rw [mul_assoc]
      exact aux_sym_10045

theorem aux_eq_lem_9124 (P : Pair) (O : ValuationSubring P.K) (b i : Fin (P.M + 1))
    (hi : P.x i / P.x b ∈ O) :
    ∃ e : Fin 2, O.valuation (auxDef_7799 P (auxDef_2871 P.M (e, b, i))) = 1 ∧
      ∀ j, P.aux_sym_1508 j (auxDef_7799 P (auxDef_2871 P.M (e, b, i))) = P.aux_sym_1508 j (P.x i / P.x b) := by
  by_cases h : O.valuation (P.x i / P.x b) = 1
  · exact ⟨0, by rw [aux_eq_lem_4193]; exact ⟨h, fun _ => rfl⟩⟩
  · refine ⟨1, ?_⟩
    rw [aux_eq_lem_8110]
    refine ⟨Valuation.map_one_add_of_lt _
      (lt_of_le_of_ne ((O.valuation_le_one_iff _).mpr hi) h), fun j => ?_⟩
    rw [map_add, Derivation.map_one_eq_zero, zero_add]

theorem ne_zero_of_aeval_lem (P : Pair) {t : ℕ} (u : Fin t → P.K) (ι : Fin (2 * (P.M + 1) ^ 2) → Fin t)
    (hι : ∀ l, u (ι l) = auxDef_7799 P l) {m k N : ℕ} (f : Fin N → P.K) (hf : ∀ i, P.prodDef_20 m k (f i))
    (O : ValuationSubring P.K) (b : Fin (P.M + 1)) (hQ : ∀ q : ℚ, (q : P.K) ∈ O) (hx : ∀ i, P.x i / P.x b ∈ O)
    {j : Fin P.r} (hj : O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1) :
    ∃ I : Fin P.n → Fin t, P.aux_sym_10671 (u ∘ I) ≠ 0 ∧ (∀ i, f i / (P.x b ^ k * P.aux_sym_10671 (u ∘ I) ^ m) ∈ O) ∧
      ∀ l, O.valuation (u (I l)) = 1 := by
  obtain ⟨q, hq⟩ := aux_lem_30106 P O b hQ hx
  obtain ⟨σ₁, h₁⟩ := matrix_det_ne_zero_lem_44 P b
  obtain ⟨σ₀, h_step_36334⟩ := Finite.exists_max fun σ : Fin P.n → Fin (P.M + 1) =>
    O.valuation (Matrix.of fun i j => P.aux_sym_1508 j (P.x (σ i) / P.x b)).det
  have h₀ : (Matrix.of fun i j => P.aux_sym_1508 j (P.x (σ₀ i) / P.x b)).det ≠ 0 := by
    intro h
    have h' := h_step_36334 σ₁
    simp only [h, map_zero] at h'
    exact h₁ ((Valuation.zero_iff _).mp (le_antisymm h' zero_le))
  choose e he using fun i => aux_eq_lem_9124 P O b (σ₀ i) (hx _)
  let I₀ : Fin P.n → Fin (2 * (P.M + 1) ^ 2) := fun i => auxDef_2871 P.M (e i, b, σ₀ i)
  have hI : u ∘ (ι ∘ I₀) = auxDef_7799 P ∘ I₀ := funext fun i => hι (I₀ i)
  have hu : ∀ i, O.valuation ((auxDef_7799 P ∘ I₀) i) = 1 := fun i => (he i).1
  have hdu : ∀ i j, P.aux_sym_1508 j ((auxDef_7799 P ∘ I₀) i) = P.aux_sym_1508 j (P.x (σ₀ i) / P.x b) :=
    fun i => (he i).2
  refine ⟨ι ∘ I₀, ?_, fun i => ?_, fun l => ?_⟩
  · rw [hI]
    exact ne_zero_of_matrix_det_lem_13 P O b σ₀ h₀ _ hu hdu
  · obtain ⟨t', c, w, hc, hw, heq⟩ := hf i b q
    rw [hI, ← div_div, heq, sum_prod_eq_lem_33]
    refine sum_mem fun a _ =>
      mul_mem (aux_mem_lem_1338 P O b hQ hx q hq (hc a)) (prod_mem fun l _ => ?_)
    have hw' := fun i => eq_of_aeval_lem_8 P O b hQ hx q hq hj (hw a l i)
    exact mem_of_matrix_det_lem_15 P O b hQ hx σ₀ h_step_36334 h₀ _ hu hdu (w a l) (fun i => (hw' i).1)
      fun i => (hw' i).2
  · show O.valuation (u (ι (I₀ l))) = 1
    rw [hι]
    exact hu l

end aux_sym_5167.AuxNs2660.AuxNs3507
