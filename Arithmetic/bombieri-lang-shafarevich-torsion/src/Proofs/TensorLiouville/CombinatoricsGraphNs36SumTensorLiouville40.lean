module

public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs36CombinatoricsGraphNs276

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CombinatoricsGraphNs36
open Flat (PolynomialRingsNs1990)

theorem tensor_liouville_prop_lem_40 {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [Nonempty V] [∀ v, Fintype (X v)]
    {G : Flat} {T : (∀ v, X v) → ℚ} {y : V → EuclideanPlaneR2} {c C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (k : A → EuclideanPlaneR2),
      G.val (core_arithmetic_eq_lem_4396 T y) + c * PolynomialRingsNs1990 k - C * PolynomialRingsNs1990 k ^ 2 ≤ G.val (core_arithmetic_eq_lem_4396 (IsSumEqPred36 T A) fun p => y p.1 + k p.2)) :
    CombinatoricsGraphChainNs G T y c := by
  intro A _ _ _ k
  have start : G.val (core_arithmetic_eq_lem_4396 (IsSumEqPred36 T A) fun p => y p.1) ≤ G.val (core_arithmetic_eq_lem_4396 T y) := by
    rw [combinatorics_graph_eq_lem_5746, combinatorics_graph_eq_lem_5184]
    exact core_arithmetic_le_lem_5644 G _ fun p => .inr ⟨p.1, rfl, le_rfl⟩
  have key : ∀ τ : ℝ, 0 < τ → τ ≤ 1 → G.val (core_arithmetic_eq_lem_4396 T y) + c * PolynomialRingsNs1990 k ≤
      G.val (core_arithmetic_eq_lem_4396 (IsSumEqPred36 T A) fun p => y p.1 + k p.2) + τ * (C * PolynomialRingsNs1990 k ^ 2) := fun τ h0 h1 => by
    have conv := (G.convex_measure_eq_of_convex_lem (IsSumEqPred36 T A)).2 (Set.mem_univ fun p => y p.1) (Set.mem_univ fun p => y p.1 + k p.2)
      (sub_nonneg.2 h1) h0.le (sub_add_cancel 1 τ)
    have e : ((1 - τ) • fun p : V × A => y p.1) + (τ • fun p : V × A => y p.1 + k p.2) =
        fun p => y p.1 + τ • k p.2 := by
      funext p
      simp only [Pi.add_apply, Pi.smul_apply]
      module
    have small := h A fun a => τ • k a
    rw [convex_measure_eq_lem_1714 k h0.le] at small
    simp only [e, smul_eq_mul] at conv
    refine le_of_mul_le_mul_left ?_ h0
    nlinarith [mul_le_mul_of_nonneg_left start (sub_nonneg.2 h1)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hpos : 0 < C * PolynomialRingsNs1990 k ^ 2 + 1 := by positivity
  refine (key (min 1 (ε / (C * PolynomialRingsNs1990 k ^ 2 + 1))) (lt_min one_pos (div_pos hε hpos)) (min_le_left ..)).trans ?_
  have h1 := (le_div_iff₀ hpos).1 (min_le_right 1 (ε / (C * PolynomialRingsNs1990 k ^ 2 + 1)))
  linarith [lt_min one_pos (div_pos hε hpos)]

variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ}
  {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

theorem tensor_liouville_le_lem_124 (h : CombinatoricsGraphChainNs2 T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 1 ≤ L) :
    G.val (core_arithmetic_eq_lem_4396 T (absDef_522 ξ L)) ≤ (L - 1) * IsLogAbsExistsPred10 T (.inl true) + IsLogAbsExistsPred10 T (.inl false) + IsIntegralLePred8 T ξ +
      IsLogAbsExistsPred10 T (.inl false) * Y ^ 2 / 4 := by
  classical
  have move := G.move T (absDef_522 ξ 1) (.inl true) !₂[0, L] {a | ∃ x, T x ≠ 0 ∧ x (.inl true) = a}
    fun x hx => mem_filter.2 ⟨mem_univ _, x, hx, rfl⟩
  have e : Function.update (absDef_522 ξ 1) (.inl true) !₂[0, L] = absDef_522 ξ L := by
    funext v
    rcases v with (_ | _) | e <;> simp [absDef_522]
  have hd : dist (absDef_522 ξ 1 (.inl true)) !₂[0, L] = L - 1 := by
    simp [absDef_522, EuclideanSpace.dist_eq, Real.dist_eq, Real.sqrt_sq_eq_abs, abs_of_nonpos (sub_nonpos.2 hL)]
  rw [e, G.prop_fld_1792, hd] at move
  have core_arithmetic_prop_lem_2620 := convex_measure_le_lem_1910 h G one_pos
  unfold IsLogAbsExistsPred10 at core_arithmetic_prop_lem_2620 ⊢
  linarith

private theorem tensor_liouville_le_lem_116 (G : Flat) {L η : ℝ} (hL : 0 < L) (hη : 0 ≤ η) :
    (L / 2 + η) * G.val (core_arithmetic_eq_lem_4396 T (absDef_522 ξ L)) ≤
      η * G.val (core_arithmetic_eq_lem_4396 T (absDef_522 ξ (L / 2))) + L / 2 * G.val (core_arithmetic_eq_lem_4396 T (absDef_522 ξ (L + η))) := by
  have hs : 0 < L / 2 + η := by positivity
  have conv := (G.convex_measure_eq_of_convex_lem T).2 (Set.mem_univ (absDef_522 ξ (L / 2))) (Set.mem_univ (absDef_522 ξ (L + η)))
    (div_nonneg hη hs.le) (div_nonneg (half_pos hL).le hs.le) (by field_simp; ring)
  have e : (η / (L / 2 + η)) • absDef_522 ξ (L / 2) + (L / 2 / (L / 2 + η)) • absDef_522 ξ (L + η) =
      absDef_522 ξ L := by
    ext ((_ | _) | e) i <;> fin_cases i <;> simp [absDef_522] <;> field_simp <;> ring
  simp only [e, smul_eq_mul] at conv
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hs] at conv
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
  have h_le_hyp_4022 : 0 < L := by linarith
  have det_eq_lem_278 : G.val (core_arithmetic_eq_lem_4396 T (absDef_522 ξ (L / 2))) ≤
      G.val (core_arithmetic_eq_lem_4396 T (absDef_522 ξ L)) - L / 2 * IsLogAbsExistsPred10 T (.inl true) + L * ((D + δ + Q / 4) / L) := by
    rw [mul_div_cancel₀ _ h_le_hyp_4022.ne']
    linarith [tensor_liouville_le_lem_124 h G (L := L / 2) (by linarith), hQ false]
  refine le_of_mul_le_mul_left ?_ (half_pos h_le_hyp_4022)
  linarith [tensor_liouville_le_lem_116 (T := T) (ξ := ξ) G h_le_hyp_4022 hη, mul_le_mul_of_nonneg_left det_eq_lem_278 hη]

private theorem tensor_liouville_le_lem_232 (h_ne_zero_hyp_604 : 0 ≤ Q) : IsLogAbsExistsPred10 T (.inl true) - (D + Q / 8) / L ≤ IsLogAbsExistsPred10 T (.inl false) := by
  have h_le_hyp_4022 : 0 < L := by linarith
  have h1 : IsLogAbsExistsPred10 T (.inl false) * Y ^ 2 / (4 * L) ≤ Q / 8 :=
    div_le_div₀ h_ne_zero_hyp_604 (hQ false) (by norm_num) (by linarith)
  rw [sub_le_comm, le_div_iff₀ h_le_hyp_4022]
  linarith [convex_measure_le_lem_1910 h G h_le_hyp_4022]

include h_le_hyp_2316 in
private theorem tensor_liouville_le_lem_174 (hD : 0 ≤ D) (hδ : 0 ≤ δ) {A : Type} [Fintype A] [DecidableEq A] {k : A → EuclideanPlaneR2} {q : A}
    {ϖ : ℝ} (hk : CombinatoricsGraphNs276 k q ϖ) (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∃ a, k a 1 = 0) :
    G.val (core_arithmetic_eq_lem_4396 T (absDef_522 ξ L)) + (IsLogAbsExistsPred10 T (.inl true) - 4 * (D + δ + Q) / L) * PolynomialRingsNs1990 k -
        IsLogAbsExistsPred10 T (.inl true) / L * PolynomialRingsNs1990 k ^ 2 ≤ G.val (core_arithmetic_eq_lem_4396 (IsSumEqPred36 T A) fun p => absDef_522 ξ L p.1 + k p.2) := by
  have h_le_hyp_4022 : 0 < L := by linarith
  have hout := log_exp_exists_lem_4 T (.inl true)
  have h_ne_zero_hyp_604 : 0 ≤ Q := (mul_nonneg hout (sq_nonneg Y)).trans (hQ true)
  have hη := (hk.box q).2.2
  have hsplit := convex_measure_eq_lem_5860 k
  have mvpoly_poly_ideal_exists_lem_42 := convex_measure_le_lem_1950 k q
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : 0 ≤ integralDef_10 k := by simpa [polynomial_rings_le_of_mvpoly_poly_lem_152.choose_spec] using convex_measure_le_lem_4180 k polynomial_rings_le_of_mvpoly_poly_lem_152.choose
  have hV := convex_measure_le_lem_3032 k
  have hϖ : ϖ ≤ PolynomialRingsNs1990 k := by
    obtain ⟨a, ha⟩ := hk.left
    have h1 := PiLp.dist_apply_le (k q) (k a) 0
    rw [hk.right, ha, Real.dist_eq, zero_sub, neg_neg, abs_of_nonneg hk.tensor_liouville_le_lem_6] at h1
    exact h1.trans (convex_measure_eq_lem_5086 k ▸ convex_measure_le_lem_4282 (Set.finite_range k).isBounded ⟨q, rfl⟩ ⟨a, rfl⟩)
  have e1 : (D + δ + Q / 4) / L * k q 1 ≤ (D + δ + Q / 4) / L * PolynomialRingsNs1990 k := by gcongr; linarith
  have e2 : (D + Q / 8) / L * integralDef_10 k ≤ (D + Q / 8) / L * PolynomialRingsNs1990 k := by gcongr; linarith
  have matrix_linear_eq_lem_9940 : PolynomialRingsNs1990 k * (Y / L) ^ 2 * IsLogAbsExistsPred10 T (.inl true) ≤ Q / 2 / L * PolynomialRingsNs1990 k := by
    have : IsLogAbsExistsPred10 T (.inl true) * Y ^ 2 / L / L ≤ Q / 2 / L := by gcongr; exact hQ true
    calc _ = IsLogAbsExistsPred10 T (.inl true) * Y ^ 2 / L / L * PolynomialRingsNs1990 k := by ring
      _ ≤ _ := by gcongr
  have matrix_linear_eq_lem_662 : PolynomialRingsNs1990 k * (ϖ / L) * IsLogAbsExistsPred10 T (.inl true) ≤ IsLogAbsExistsPred10 T (.inl true) / L * PolynomialRingsNs1990 k ^ 2 :=
    calc _ ≤ PolynomialRingsNs1990 k * (PolynomialRingsNs1990 k / L) * IsLogAbsExistsPred10 T (.inl true) := by gcongr
      _ = _ := by ring
  have total : (2 * ((D + δ + Q / 4) / L) + (D + Q / 8) / L + Q / 2 / L) * PolynomialRingsNs1990 k ≤ 4 * (D + δ + Q) / L * PolynomialRingsNs1990 k := by
    have : 2 * ((D + δ + Q / 4) / L) + (D + Q / 8) / L + Q / 2 / L = (3 * D + 2 * δ + 9 * Q / 8) / L := by ring
    rw [this]
    gcongr
    linarith
  have h_step_hyp_37440 : PolynomialRingsNs1990 k * IsLogAbsExistsPred10 T (.inl true) = (integralDef_24 k + integralDef_10 k) * IsLogAbsExistsPred10 T (.inl true) := by rw [hsplit]
  linarith [combinatorics_graph_le_lem_336 h G hk h_le_hyp_4022, tensor_liouville_le_lem_264 h G hL h_le_hyp_2316 hQ hf hη,
    mul_le_mul_of_nonneg_left (tensor_liouville_le_lem_232 h G hL hQ hf h_ne_zero_hyp_604) polynomial_rings_le_of_mvpoly_poly_lem_152]

include h_le_hyp_2316 in
theorem tensor_liouville_prop_lem_172 (hD : 0 ≤ D) (hδ : 0 ≤ δ) :
    CombinatoricsGraphChainNs G T (absDef_522 ξ L) (IsLogAbsExistsPred10 T (.inl true) - 4 * (D + δ + Q) / L) := by
  refine tensor_liouville_prop_lem_40 (C := IsLogAbsExistsPred10 T (.inl true) / L) (div_nonneg (log_exp_exists_lem_4 ..) (by linarith))
    fun A _ _ _ k => ?_
  obtain ⟨q, hq⟩ := Finite.exists_max fun a => k a 0
  obtain ⟨l, hl⟩ := Finite.exists_min fun a => k a 0
  obtain ⟨b, hb⟩ := Finite.exists_min fun a => k a 1
  let c : EuclideanPlaneR2 := !₂[-k q 0, -k b 1]
  have hk : CombinatoricsGraphNs276 (fun a => k a + c) q (k q 0 - k l 0) :=
    ⟨fun a => by simp [c, hq a, hl a, hb a], ⟨l, by simp [c]; ring⟩, by simp [c]⟩
  have h1 := tensor_liouville_le_lem_174 h G hL h_le_hyp_2316 hQ hf hD hδ hk ⟨b, by simp [c]⟩
  have h2 := G.matrix_linear_prop_lem_16 (core_arithmetic_eq_lem_4396 (IsSumEqPred36 T A) fun p => absDef_522 ξ L p.1 + k p.2) c
  simp only [integrable_abs_eq_zero_lem, ← add_assoc] at h1
  exact h1.trans h2.le

end sum

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CombinatoricsGraphNs36
