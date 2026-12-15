module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ReindexTensorLiouvilleEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

section Shapes
variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

omit [DecidableEq σ] in
theorem ConvexMeasureShapesNs.split {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureShapesNs ω S n a)
    (hσ : 2 * (Fintype.card σ : ℝ) ≤ S) (θ : ℝ≥0) :
    ConvexMeasureShapesNs ω S n fun P => Sum.elim (fun α i μ => min (a P α i μ) θ) (fun α i μ => a P α i μ - θ) := by
  refine ⟨fun P hP => ⟨?_, ?_⟩, ?_⟩
  · rintro (α | α)
    exacts [((ha.1 P hP).1 α).convex_measure_eq_lem_94 θ, ((ha.1 P hP).1 α).core_arithmetic_eq_lem_220 θ]
  · rintro (α | α) m μ
    · exact (NNReal.coe_le_coe.2 (min_le_left _ _)).trans ((ha.1 P hP).2 α m μ)
    · exact (NNReal.coe_le_coe.2 tsub_le_self).trans ((ha.1 P hP).2 α m μ)
  · refine ⟨?_, ha.2.2⟩
    simp only [Fintype.card_sum, Nat.cast_add]
    linarith

omit [DecidableEq σ] [DecidableEq σ'] in
theorem ConvexMeasureShapesNs.swap {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} (h : ConvexMeasureShapesNs ω S n fun P => Sum.elim (a P) (a' P)) :
    ConvexMeasureShapesNs ω S n fun P => Sum.elim (a' P) (a P) := by
  refine ⟨fun P hP => ⟨?_, ?_⟩, ?_⟩
  · rintro (α | α)
    exacts [(h.1 P hP).1 (Sum.inr α), (h.1 P hP).1 (Sum.inl α)]
  · rintro (α | α) m μ
    exacts [(h.1 P hP).2 (Sum.inr α) m μ, (h.1 P hP).2 (Sum.inl α) m μ]
  · refine ⟨?_, h.2.2⟩
    have := h.2.1
    simp only [Fintype.card_sum, Nat.cast_add] at this ⊢
    linarith

omit [DecidableEq σ] [DecidableEq σ'] in
theorem ConvexMeasureShapesNs.convex_measure_eq_lem_22 {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} (h : ConvexMeasureShapesNs ω S n fun P => Sum.elim (a P) (a' P)) :
    ConvexMeasureShapesNs ω S n a := by
  refine ⟨fun P hP => ⟨fun α => (h.1 P hP).1 (Sum.inl α), fun α m μ => (h.1 P hP).2 (Sum.inl α) m μ⟩, ?_, h.2.2⟩
  have := h.2.1
  simp only [Fintype.card_sum, Nat.cast_add] at this
  have : (0 : ℝ) ≤ Fintype.card σ' := Nat.cast_nonneg _
  linarith

private theorem CombinatoricsGraphNs232.ConvexMeasureNs74.swap {w : CombinatoricsGraphNs232} {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} (hst : ConvexMeasureShapesNs ω S n fun P => Sum.elim (a P) (a' P)) {q : σ → ℕ}
    {q' : σ' → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {B e : ℝ}
    (h : w.ConvexMeasureNs74 ω S n (fun P => Sum.elim (a P) (a' P)) (Sum.elim q q') B e) :
    w.ConvexMeasureNs74 ω S n (fun P => Sum.elim (a' P) (a P)) (Sum.elim q' q) B e := by
  have h1 := (h.artin_galois_prop_of_prime_lem_48 (q' := fun x => Sum.elim q' q (Equiv.sumComm σ σ' x))
    (by funext x; rcases x with x | x <;> rfl)).tensor_liouville_eq_of_matrix_lem hst (Equiv.sumComm σ σ')
  exact h1.artin_galois_prop_of_prime_lem_44 fun P _ => by funext x; rcases x with x | x <;> rfl

end Shapes

theorem CombinatoricsGraphNs232.ConvexMeasureNs74.convex_measure_prop_of_log_prime_lem_2 {w : CombinatoricsGraphNs232} {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : ConvexMeasureNs2052 ω S G) {n r : ℕ}
    {a : Nat.Primes → ℕ → ℝ → ℝ≥0} (ha : ∀ P ∈ ω.S, ConvexMeasureNs1910 n (a P))
    (h_le_hyp_10786 : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) {t : ℝ≥0} (ht : 2 * (t : ℝ) ≤ S)
    (hr : 2 * (2 : ℝ) ^ (r + 1) ≤ S) {Q₀ Q₁ Q₂ : ℕ} [NeZero Q₀] [NeZero Q₁] [NeZero Q₂]
    (h_step_hyp_43780 : ArtinGaloisNs1154 ω S n fun _ : Unit => Q₀) (hQ₁ : ArtinGaloisNs1154 ω S n fun _ : Unit => Q₁)
    (hQ₂ : ArtinGaloisNs1154 ω S n fun _ : Unit => Q₂) (matrix_linear_le_lem_662 : (Q₁ : ℝ) * S ^ 20 ≤ Q₀) (h12 : (Q₂ : ℝ) * S ^ 20 ≤ Q₁)
    {B e : ℝ} (hB : B + 2 * S ^ 30 ≤ G) (he : e + 2 / S ≤ 1)
    (h : w.ConvexMeasureNs74 ω S n (fun P (β : Fin (2 ^ r)) m μ => card_le_lem_910 (2 * t) β (a P m μ)) (fun _ => Q₀) B e) :
    w.ConvexMeasureNs74 ω S n (fun P (k : Fin (2 ^ (r + 1))) m μ => card_le_lem_910 t k (a P m μ)) (fun _ => Q₂)
      (B + 3 * S ^ 30) (e + 3 / S) := by
  have hS : (100 : ℝ) ≤ S := hreg.1
  have h_le_hyp_4048 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
  have hG : (0 : ℝ) ≤ G := le_trans (by positivity) hreg.2.1
  have h_le_hyp_14602 : (0 : ℝ) ≤ S ^ 30 := by positivity
  have h_mem_hyp_3180 : (0 : ℝ) ≤ 1 / S := by positivity
  have hpr : (2 : ℝ) ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
  have h_le_hyp_9106 : 2 / S = 1 / S + 1 / S := by ring
  have h_le_hyp_10088 : 3 / S = 1 / S + 1 / S + 1 / S := by ring
  have hp0 : (0 : ℝ) < 2 ^ r := by positivity
  have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ t := t.2
  have core_arithmetic_lt_lem_330 : ∀ x : ℝ≥0, x ≤ 2 * t → (x : ℝ) ≤ S := fun x hx =>
    (NNReal.coe_le_coe.2 hx).trans (by push_cast; linarith)
  have h2t : t ≤ 2 * t := by
    rw [two_mul]
    exact le_add_self
  have h_eq_hyp_5286 : (Q₂ : ℝ) * S ^ 20 ≤ Q₀ := by
    have : (Q₁ : ℝ) ≤ Q₁ * S ^ 20 := le_mul_of_one_le_right (Nat.cast_nonneg _) h_le_hyp_4048
    linarith
  have hF : ConvexMeasureShapesNs ω S n fun P (β : Fin (2 ^ r)) m μ => card_le_lem_910 (2 * t) β (a P m μ) := by
    refine ⟨fun P hP => ⟨fun β => (ha P hP).card_le_lem_910 _ _, fun β m μ => core_arithmetic_lt_lem_330 _ (convex_measure_le_lem_1480 _ _ _)⟩, ?_, h_le_hyp_10786⟩
    simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    linarith
  have h1 := h.split hreg hF (by simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]; linarith)
    (artin_galois_eq_lem_1054 h_step_hyp_43780 _) (artin_galois_eq_lem_1054 hQ₁ _) (fun _ => matrix_linear_le_lem_662) (θ := t) (by linarith) (by linarith) (by linarith)
  have hF₁ : ConvexMeasureShapesNs ω S n fun P => Sum.elim (fun (β : Fin (2 ^ r)) m μ => min (card_le_lem_910 (2 * t) β (a P m μ)) t)
      (fun (β : Fin (2 ^ r)) m μ => card_le_lem_910 (2 * t) β (a P m μ) - t) := by
    refine ⟨fun P hP => ⟨?_, ?_⟩, ?_, h_le_hyp_10786⟩
    · rintro (β | β)
      exacts [((ha P hP).card_le_lem_910 _ _).convex_measure_eq_lem_94 t, ((ha P hP).card_le_lem_910 _ _).core_arithmetic_eq_lem_220 t]
    · rintro (β | β) m μ
      · exact core_arithmetic_lt_lem_330 _ ((min_le_right _ _).trans h2t)
      · exact core_arithmetic_lt_lem_330 _ (tsub_le_self.trans (convex_measure_le_lem_1480 _ _ _))
    · simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
      linarith
  have h2 := h1.split hreg hF₁
    (by simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]; linarith)
    (artin_galois_prop_lem_1940 (artin_galois_eq_lem_1054 h_step_hyp_43780 _) (artin_galois_eq_lem_1054 hQ₁ _)) (artin_galois_eq_lem_1054 hQ₂ _)
    (by rintro (x | x); exacts [h_eq_hyp_5286, h12]) (θ := 0) (by simp; linarith) (by linarith) (by linarith)
  have h_step_hyp_13738 := hF₁.split
    (by simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]; linarith) 0
  have h4 := h2.swap h_step_hyp_13738
  have h5 := h4.drop hreg h_step_hyp_13738.swap (artin_galois_prop_lem_1940 (artin_galois_eq_lem_1054 hQ₂ _) (artin_galois_prop_lem_1940 (artin_galois_eq_lem_1054 h_step_hyp_43780 _) (artin_galois_eq_lem_1054 hQ₁ _)))
    (by linarith) (by linarith)
  have core_arithmetic_eq_lem_23628 := h5.tensor_liouville_eq_of_matrix_lem h_step_hyp_13738.swap.convex_measure_eq_lem_22 (bijDef_18 r) (q' := fun _ => Q₂)
  have key : ∀ P (x : Fin (2 ^ r) ⊕ Fin (2 ^ r)) m μ,
      Sum.elim (fun (β : Fin (2 ^ r)) m μ => min (card_le_lem_910 (2 * t) β (a P m μ)) t)
        (fun (β : Fin (2 ^ r)) m μ => card_le_lem_910 (2 * t) β (a P m μ) - t) x m μ - 0 =
        card_le_lem_910 t (bijDef_18 r x) (a P m μ) := by
    rintro P (β | β) m μ
    · simp only [Sum.elim_inl, tsub_zero]
      rw [convex_measure_eq_lem_3506, convex_measure_eq_lem_3492]
    · simp only [Sum.elim_inr, tsub_zero]
      rw [convex_measure_eq_lem_3568, convex_measure_eq_lem_3788]
  have h7 := core_arithmetic_eq_lem_23628.artin_galois_prop_of_prime_lem_44 (b := fun P (k : Fin (2 ^ (r + 1))) m μ => card_le_lem_910 t k (a P m μ)) fun P _ => by
    funext k m μ
    exact (key P ((bijDef_18 r).symm k) m μ).trans (by rw [Equiv.apply_symm_apply])
  exact h7.mono (by linarith) (by linarith)

end AnalyticZeroFree
