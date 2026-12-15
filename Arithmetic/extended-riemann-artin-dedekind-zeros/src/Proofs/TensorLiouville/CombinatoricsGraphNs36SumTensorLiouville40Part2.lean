module

public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs36CombinatoricsGraphNs276Part2

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CombinatoricsGraphNs36
open Flat (PolynomialRingsNs1990)

theorem tensor_liouville_prop_lem_40 {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [∀ v, Fintype (X v)] {G : Flat} {T : (∀ v, X v) → ℚ} {y : V → EuclideanPlaneR2} {c C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (k : A → EuclideanPlaneR2),
      G.val (core_arithmetic_eq_lem_4396 T y) + c * PolynomialRingsNs1990 k - C * PolynomialRingsNs1990 k ^ 2 ≤
        G.val (core_arithmetic_eq_lem_4396 (IsSumEqPred36 T A) fun p => y p.1 + k p.2)) :
    CombinatoricsGraphChainNs G T y c := by
  intro A _ _ _ k
  have h0 : G.val (core_arithmetic_eq_lem_4396 (IsSumEqPred36 T A) fun p => y p.1) ≤ G.val (core_arithmetic_eq_lem_4396 T y) := by
    rw [combinatorics_graph_eq_lem_5746, combinatorics_graph_eq_lem_5184]
    exact core_arithmetic_le_lem_5644 G _ fun p => Or.inr ⟨p.1, rfl, le_rfl⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hD : 0 < C * PolynomialRingsNs1990 k ^ 2 + 1 := by positivity
  obtain ⟨τ, h_le_hyp_8702, hτ1, h_step_hyp_22758⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ τ * (C * PolynomialRingsNs1990 k ^ 2 + 1) ≤ ε :=
    ⟨_, lt_min one_pos (div_pos hε hD), min_le_left _ _, (le_div_iff₀ hD).1 (min_le_right _ _)⟩
  have h_exp_le_hyp_16 := (G.convex_measure_eq_of_convex_lem (IsSumEqPred36 T A)).2 (Set.mem_univ fun p : V × A => y p.1)
    (Set.mem_univ fun p : V × A => y p.1 + k p.2) (sub_nonneg.2 hτ1) h_le_hyp_8702.le (sub_add_cancel 1 τ)
  have hy : ((1 - τ) • fun p : V × A => y p.1) + (τ • fun p : V × A => y p.1 + k p.2) =
      fun p => y p.1 + τ • k p.2 := by
    funext p; simp only [Pi.add_apply, Pi.smul_apply]; module
  simp only [hy, smul_eq_mul] at h_exp_le_hyp_16
  have hk := h A fun a => τ • k a
  rw [convex_measure_eq_lem_1714 k h_le_hyp_8702.le] at hk
  nlinarith [mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 hτ1)]

variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
  {T : (∀ v, X v) → ℚ} {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

theorem tensor_liouville_le_lem_124 (h : CombinatoricsGraphChainNs2 T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 1 ≤ L) :
    G.val (core_arithmetic_eq_lem_4396 T (absDef_522 ξ L)) ≤ (L - 1) * IsLogAbsExistsPred10 T (.inl true) + IsLogAbsExistsPred10 T (.inl false) +
      IsIntegralLePred8 T ξ + IsLogAbsExistsPred10 T (.inl false) * Y ^ 2 / 4 := by
  have hy : Function.update (absDef_522 ξ 1) (.inl true) !₂[0, L] = absDef_522 ξ L := by
    funext v; rcases v with (_ | _) | e <;> simp [absDef_522]
  classical
  have hm := G.move T (absDef_522 ξ 1) (.inl true) !₂[0, L]
    {a : X (.inl true) | ∃ x, T x ≠ 0 ∧ x (.inl true) = a}
    fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hx, rfl⟩
  have hd : dist (absDef_522 ξ 1 (.inl true)) !₂[0, L] = L - 1 := by
    rw [EuclideanSpace.dist_eq]
    simp [absDef_522, Fin.sum_univ_two]
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
  rw [hy, G.prop_fld_1792, hd] at hm
  change _ ≤ _ + IsLogAbsExistsPred10 T (.inl true) * (L - 1) at hm
  have core_arithmetic_prop_lem_2620 := convex_measure_le_lem_1910 h G one_pos
  norm_num at core_arithmetic_prop_lem_2620
  linarith

private theorem tensor_liouville_le_lem_116 (G : Flat) {L η : ℝ} (hL : 0 < L) (hη : 0 ≤ η) :
    (L / 2 + η) * G.val (core_arithmetic_eq_lem_4396 T (absDef_522 ξ L)) ≤
      η * G.val (core_arithmetic_eq_lem_4396 T (absDef_522 ξ (L / 2))) + L / 2 * G.val (core_arithmetic_eq_lem_4396 T (absDef_522 ξ (L + η))) := by
  have hs : 0 < L / 2 + η := by linarith
  have h_exp_le_hyp_16 := (G.convex_measure_eq_of_convex_lem T).2 (Set.mem_univ (absDef_522 ξ (L / 2)))
    (Set.mem_univ (absDef_522 ξ (L + η))) (div_nonneg hη hs.le)
    (div_nonneg (by linarith : (0 : ℝ) ≤ L / 2) hs.le) (by field_simp <;> ring)
  have hy : (η / (L / 2 + η)) • absDef_522 ξ (L / 2) +
      (L / 2 / (L / 2 + η)) • absDef_522 ξ (L + η) = absDef_522 ξ L := by
    funext v; ext i
    rcases v with (_ | _) | e <;> fin_cases i <;> simp [absDef_522] <;> field_simp <;> ring
  simp only [hy, smul_eq_mul, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hs] at h_exp_le_hyp_16
  linarith

section sum
variable (h : CombinatoricsGraphChainNs2 T ξ Y Γ ρ) (G : Flat) {L D δ Q : ℝ} (hL : 2 ≤ L)
  (h_le_hyp_2316 : IsLogAbsExistsPred10 T (.inl false) ≤ IsLogAbsExistsPred10 T (.inl true) + δ) (hQ : ∀ s, IsLogAbsExistsPred10 T (.inl s) * Y ^ 2 ≤ Q)
  (hf : L * IsLogAbsExistsPred10 T (.inl true) + IsIntegralLePred8 T ξ - D ≤ G.val (core_arithmetic_eq_lem_4396 T (absDef_522 ξ L)))
include h hL hQ hf

include h_le_hyp_2316 in
private theorem tensor_liouville_le_lem_264 {η : ℝ} (hη : 0 ≤ η) :
    G.val (core_arithmetic_eq_lem_4396 T (absDef_522 ξ L)) + (IsLogAbsExistsPred10 T (.inl true) - 2 * ((D + δ + Q / 4) / L)) * η ≤
      G.val (core_arithmetic_eq_lem_4396 T (absDef_522 ξ (L + η))) := by
  have hc := tensor_liouville_le_lem_116 (T := T) (ξ := ξ) (L := L) G (by linarith) hη
  have ho := tensor_liouville_le_lem_124 h G (L := L / 2) (by linarith)
  have e : L / 2 * (2 * ((D + δ + Q / 4) / L)) * η = (D + δ + Q / 4) * η := by
    field_simp <;> ring
  refine le_of_mul_le_mul_left ?_ (by linarith : (0 : ℝ) < L / 2)
  nlinarith [hQ false]

private theorem tensor_liouville_le_lem_232 (h_ne_zero_hyp_604 : 0 ≤ Q) :
    IsLogAbsExistsPred10 T (.inl true) - (D + Q / 8) / L ≤ IsLogAbsExistsPred10 T (.inl false) := by
  have h_le_hyp_4022 : 0 < L := by linarith
  have hi := convex_measure_le_lem_1910 h G h_le_hyp_4022
  have h1 : IsLogAbsExistsPred10 T (.inl false) * Y ^ 2 / (4 * L) ≤ Q / 8 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith [hQ false, mul_nonneg (sub_nonneg.2 hL) h_ne_zero_hyp_604]
  by_contra hc
  have := mul_lt_mul_of_pos_left (not_le.1 hc) h_le_hyp_4022
  linarith [div_mul_cancel₀ (D + Q / 8) h_le_hyp_4022.ne']

include h_le_hyp_2316 in
private theorem tensor_liouville_le_lem_174 (hD : 0 ≤ D) (hδ : 0 ≤ δ) {A : Type} [Fintype A] [DecidableEq A]
    {k : A → EuclideanPlaneR2} {q : A} {ϖ : ℝ} (hk : CombinatoricsGraphNs276 k q ϖ) (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∃ a, k a 1 = 0) :
    G.val (core_arithmetic_eq_lem_4396 T (absDef_522 ξ L)) + (IsLogAbsExistsPred10 T (.inl true) - 4 * (D + δ + Q) / L) * PolynomialRingsNs1990 k -
        IsLogAbsExistsPred10 T (.inl true) / L * PolynomialRingsNs1990 k ^ 2 ≤
      G.val (core_arithmetic_eq_lem_4396 (IsSumEqPred36 T A) fun p => absDef_522 ξ L p.1 + k p.2) := by
  obtain ⟨a, ha⟩ := polynomial_rings_le_of_mvpoly_poly_lem_152
  obtain ⟨b, hb⟩ := hk.left
  have h_le_hyp_4022 : 0 < L := by linarith
  have ho := log_exp_exists_lem_4 T (.inl true)
  have h_ne_zero_hyp_604 := (mul_nonneg ho (sq_nonneg Y)).trans (hQ true)
  have hV := convex_measure_le_lem_3032 k
  have hd : ∀ i j n, k i n - k j n ≤ PolynomialRingsNs1990 k := fun i j n => by
    rw [convex_measure_eq_lem_5086]
    exact (le_abs_self _).trans ((PiLp.dist_apply_le _ _ n).trans
      (convex_measure_le_lem_4282 (Set.finite_range k).isBounded ⟨i, rfl⟩ ⟨j, rfl⟩))
  have h_mem_hyp_4070 : k q 1 ≤ PolynomialRingsNs1990 k := by linarith [hd q a 1]
  have h_le_hyp_3602 : ϖ ≤ PolynomialRingsNs1990 k := by linarith [hd q b 0, hk.right]
  have hwV : integralDef_10 k ≤ PolynomialRingsNs1990 k := by linarith [convex_measure_eq_lem_5860 k, convex_measure_le_lem_1950 k q, (hk.box q).2.2]
  have PolynomialRingsNs2176 : (integralDef_24 k + integralDef_10 k) * IsLogAbsExistsPred10 T (.inl true) = PolynomialRingsNs1990 k * IsLogAbsExistsPred10 T (.inl true) := by
    rw [convex_measure_eq_lem_5860]
  have hY : (Y / L) ^ 2 * IsLogAbsExistsPred10 T (.inl true) ≤ Q / L / 2 := by
    rw [div_div, div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (pow_pos h_le_hyp_4022 2) (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right (hQ true) (by linarith : (0 : ℝ) ≤ L * 2),
      mul_nonneg (mul_nonneg h_le_hyp_4022.le (sub_nonneg.2 hL)) h_ne_zero_hyp_604]
  linarith [combinatorics_graph_le_lem_336 h G hk h_le_hyp_4022, tensor_liouville_le_lem_264 h G hL h_le_hyp_2316 hQ hf (hk.box q).2.2,
    mul_le_mul_of_nonneg_left (tensor_liouville_le_lem_232 h G hL hQ hf h_ne_zero_hyp_604) (by linarith [convex_measure_le_lem_4180 k a] : 0 ≤ integralDef_10 k),
    mul_le_mul_of_nonneg_left hwV (div_nonneg (by linarith : 0 ≤ D + Q / 8) h_le_hyp_4022.le),
    mul_le_mul_of_nonneg_left h_mem_hyp_4070 (div_nonneg (by linarith : 0 ≤ D + δ + Q / 4) h_le_hyp_4022.le),
    mul_le_mul_of_nonneg_left hY hV,
    mul_le_mul_of_nonneg_left h_le_hyp_3602 (mul_nonneg (div_nonneg ho h_le_hyp_4022.le) hV),
    mul_nonneg (div_nonneg (by linarith : 0 ≤ D + 2 * δ + 23 * Q / 8) h_le_hyp_4022.le) hV,
    show PolynomialRingsNs1990 k * (ϖ / L) * IsLogAbsExistsPred10 T (.inl true) = IsLogAbsExistsPred10 T (.inl true) / L * PolynomialRingsNs1990 k * ϖ by ring,
    show 4 * (D + δ + Q) / L * PolynomialRingsNs1990 k = 2 * ((D + δ + Q / 4) / L) * PolynomialRingsNs1990 k + (D + Q / 8) / L * PolynomialRingsNs1990 k +
      PolynomialRingsNs1990 k * (Q / L / 2) + (D + 2 * δ + 23 * Q / 8) / L * PolynomialRingsNs1990 k by ring]

include h_le_hyp_2316 in
theorem tensor_liouville_prop_lem_172 (hD : 0 ≤ D) (hδ : 0 ≤ δ) :
    CombinatoricsGraphChainNs G T (absDef_522 ξ L) (IsLogAbsExistsPred10 T (.inl true) - 4 * (D + δ + Q) / L) := by
  refine tensor_liouville_prop_lem_40 (C := IsLogAbsExistsPred10 T (.inl true) / L)
    (div_nonneg (log_exp_exists_lem_4 _ _) (by linarith)) fun A _ _ _ k => ?_
  obtain ⟨q, hq⟩ := Finite.exists_max fun a => k a 0
  obtain ⟨b, hb⟩ := Finite.exists_min fun a => k a 0
  obtain ⟨m, hm⟩ := Finite.exists_min fun a => k a 1
  have hs := tensor_liouville_le_lem_174 h G hL h_le_hyp_2316 hQ hf hD hδ (k := fun a => k a + !₂[-k q 0, -k m 1]) (q := q)
    (ϖ := k q 0 - k b 0) ⟨fun a => ⟨by simp; linarith [hb a], by simp; linarith [hq a],
      by simp; linarith [hm a]⟩, ⟨b, by simp; ring⟩, by simp⟩ ⟨m, by simp⟩
  have ht := G.matrix_linear_prop_lem_16 (core_arithmetic_eq_lem_4396 (IsSumEqPred36 T A) fun p => absDef_522 ξ L p.1 + k p.2) !₂[-k q 0, -k m 1]
  change G.val (core_arithmetic_eq_lem_4396 (IsSumEqPred36 T A) fun p => absDef_522 ξ L p.1 + k p.2 + _) = _ at ht
  simp only [add_assoc] at ht
  rwa [integrable_abs_eq_zero_lem, ht] at hs

end sum

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CombinatoricsGraphNs36
