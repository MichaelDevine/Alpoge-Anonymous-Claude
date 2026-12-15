module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureMemPart2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart59
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MonoPart2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618PrimeLe10
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private def artinGaloisDef_82 (A : ℕ) (a : Fin A) : Fin A ⊕ {x : Fin A × Fin A // x.2 ≠ a} ≃ Fin A × Fin A where
  toFun := Sum.elim (fun α => (α, a)) Subtype.val
  invFun x := if h : x.2 = a then Sum.inl x.1 else Sum.inr ⟨x, h⟩
  left_inv y := by
    rcases y with α | ⟨x, hx⟩
    · simp
    · simp [hx]
  right_inv x := by
    by_cases h : x.2 = a
    · obtain ⟨α, b⟩ := x
      simp only at h
      subst h
      simp
    · simp [h]

private theorem artin_galois_eq_lem_9954 {A : ℕ} {D : Type} [Fintype D] [DecidableEq D] {Q : Fin A × Fin A → ℕ}
    [∀ x, NeZero (Q x)] {X : (x : Fin A × Fin A) → towerBound → convexMeasureDef_696 D (Q x)} (hX : MatrixLinearNs1134 fun o x => X x o)
    (a : Fin A) : MatrixLinearNs1134 fun o (α : Fin A) => X (α, a) o := by
  let f : ((x : Fin A × Fin A) → convexMeasureDef_696 D (Q x)) →+ ((α : Fin A) → convexMeasureDef_696 D (Q (α, a))) :=
    { toFun := fun g α => g (α, a), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := by
    intro c
    refine ⟨fun x => if h : x.2 = a then cast (congrArg (fun b => convexMeasureDef_696 D (Q (x.1, b))) h.symm) (c x.1) else 0, ?_⟩
    funext α
    simp [f]
  exact MatrixLinearNs1134.comp hX (convex_measure_prop_of_surj_lem_8 f hf)

theorem CombinatoricsGraphNs232.ConvexMeasureNs74.sum_prod_mem_of_mvpoly_poly_lem {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : w.ConvexMeasureNs2052 ω S G) {n A : ℕ}
    (hA : (A : ℝ) ^ 2 ≤ S) {β : L ≃ₐ[ℚ] L} {s : Fin A → Nat.Primes → Fin A → ℕ → ℝ → ℝ≥0}
    {q : Fin A → Fin A → ℕ} [∀ a α, NeZero (q a α)] {B e : Fin A → ℝ} (hB : ∀ a, B a ≤ G)
    (hBs : ∑ a, B a ≤ G) (he : ∀ a, e a ≤ 1) (hst : ∀ a, ∀ P ∈ ω.S, ∀ α, ConvexMeasureNs1910 n (s a P α))
    (hle : ∀ a P α m μ, (s a P α m μ : ℝ) ≤ 1) (h_eq_hyp_5914 : w.ArtinGaloisNs1154 ω S n fun x : Fin A × Fin A => q x.2 x.1)
    (h : ∀ a, w.ConvexMeasureNs74 ω S n (s a) β (q a) (B a) (e a)) :
    w.ConvexMeasureNs74 ω S n (fun P (x : Fin A × Fin A) => s x.2 P x.1) β (fun x : Fin A × Fin A => q x.2 x.1)
      (∑ a, B a + S ^ 31) (∑ a, e a + 1 / S) := by
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have deriv_coeff_nat_deg_le_lem_6 : S ^ 30 ≤ S ^ 31 := pow_le_pow_right₀ hS1 (by norm_num)
  have witt_subspace_eq_zero_lem_174 : ConvexMeasureNs1910 n (0 : ℕ → ℝ → ℝ≥0) :=
    ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  rcases Nat.eq_zero_or_pos A with rfl | h_ne_zero_hyp_1938
  · intro X _
    have h0 : (fun P (x : Fin 0 × Fin 0) => s x.2 P x.1) = 0 := by
      funext P x
      exact x.1.elim0
    rw [h0]
    refine (w.artin_galois_prop_lem_682 ω hS0 n _).mono ?_ ?_
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
      positivity
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
      positivity
  have h_le_hyp_10786 : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := by
    intro P hP
    obtain ⟨diff_on_diff_exists_lem_8, hq⟩ := h_eq_hyp_5914 (⟨0, h_ne_zero_hyp_1938⟩, ⟨0, h_ne_zero_hyp_1938⟩)
    have h4 := hq P hP
    have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast P.2.one_lt.le
    have hpos : (0 : ℝ) < (P : ℝ) ^ n := by positivity
    have h_le_hyp_11598 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
    have hle' : (P : ℝ) ^ n ≤ (q ⟨0, h_ne_zero_hyp_1938⟩ ⟨0, h_ne_zero_hyp_1938⟩ : ℝ) := by nlinarith
    have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ (q ⟨0, h_ne_zero_hyp_1938⟩ ⟨0, h_ne_zero_hyp_1938⟩ : ℝ) := by
      have := NeZero.pos (q ⟨0, h_ne_zero_hyp_1938⟩ ⟨0, h_ne_zero_hyp_1938⟩)
      exact_mod_cast this
    have hlq : 0 ≤ Real.log (q ⟨0, h_ne_zero_hyp_1938⟩ ⟨0, h_ne_zero_hyp_1938⟩ : ℝ) := Real.log_nonneg polynomial_rings_eq_lem_774
    have hd : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast w.card_le_lem_8
    calc (n : ℝ) * Real.log P = Real.log ((P : ℝ) ^ n) := by rw [Real.log_pow]
      _ ≤ Real.log (q ⟨0, h_ne_zero_hyp_1938⟩ ⟨0, h_ne_zero_hyp_1938⟩ : ℝ) := Real.log_le_log hpos hle'
      _ ≤ (Fintype.card w.D : ℝ) * Real.log (q ⟨0, h_ne_zero_hyp_1938⟩ ⟨0, h_ne_zero_hyp_1938⟩ : ℝ) := by nlinarith
      _ ≤ S := diff_on_diff_exists_lem_8
  have h_step_hyp_146 : (A : ℝ) ≤ S := by
    have h1 : (1 : ℝ) ≤ A := by exact_mod_cast h_ne_zero_hyp_1938
    nlinarith
  have hcard : ((Fintype.card (Fin A × Fin A) : ℕ) : ℝ) ≤ S := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    nlinarith
  set t : Fin A → Nat.Primes → Fin A × Fin A → ℕ → ℝ → ℝ≥0 :=
    fun a P x => if x.2 = a then s a P x.1 else 0 with ht
  have h_step_hyp_45486 : ∀ a, ConvexMeasureShapesNs ω S n (t a) := by
    intro a
    refine ⟨fun P hP => ⟨fun x => ?_, fun x m μ => ?_⟩, hcard, h_le_hyp_10786⟩
    · by_cases hx : x.2 = a
      · simp only [ht, hx, if_true]
        exact hst a P hP x.1
      · simp only [ht, hx, if_false]
        exact witt_subspace_eq_zero_lem_174
    · by_cases hx : x.2 = a
      · simp only [ht, hx, if_true]
        exact (hle a P x.1 m μ).trans hS1
      · simp only [ht, hx, if_false, Pi.zero_apply, NNReal.coe_zero]
        exact hS0
  have hsum : ∑ a, t a = fun P (x : Fin A × Fin A) => s x.2 P x.1 := by
    funext P x
    simp [ht, Finset.sum_apply]
  have h_step_hyp_2438 : ConvexMeasureShapesNs ω S n (fun P (x : Fin A × Fin A) => s x.2 P x.1) :=
    ⟨fun P hP => ⟨fun x => hst x.2 P hP x.1, fun x m μ => (hle x.2 P x.1 m μ).trans hS1⟩, hcard, h_le_hyp_10786⟩
  have h_step_hyp_24042 : ∀ a, w.ConvexMeasureNs74 ω S n (t a) β (fun x : Fin A × Fin A => q x.2 x.1) (B a) (e a) := by
    intro a X hX
    have h1 := h a (fun α => X (α, a)) (artin_galois_eq_lem_9954 hX a)
    have hsa : ConvexMeasureShapesNs ω S n (s a) :=
      ⟨fun P hP => ⟨hst a P hP, fun α m μ => (hle a P α m μ).trans hS1⟩, by simpa using h_step_hyp_146, h_le_hyp_10786⟩
    have h2 := h1.convex_measure_eq_of_prime_lem hsa
      (fun (y : {x : Fin A × Fin A // x.2 ≠ a}) o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X y.1 o))
    have artin_galois_eq_lem_7136 : ConvexMeasureShapesNs ω S n (fun P => Sum.elim (s a P) (0 : {x : Fin A × Fin A // x.2 ≠ a} → ℕ → ℝ → ℝ≥0)) := by
      refine ⟨fun P hP => ⟨?_, ?_⟩, ?_, h_le_hyp_10786⟩
      · rintro (α | y)
        · exact hst a P hP α
        · exact witt_subspace_eq_zero_lem_174
      · rintro (α | y) m μ
        · exact (hle a P α m μ).trans hS1
        · simpa using hS0
      · rw [Fintype.card_congr (artinGaloisDef_82 A a)]
        exact hcard
    have h3 := h2.tensor_liouville_eq_of_matrix_lem artin_galois_eq_lem_7136 (artinGaloisDef_82 A a)
    have e1 : t a = fun P => Sum.elim (s a P) (0 : {x : Fin A × Fin A // x.2 ≠ a} → ℕ → ℝ → ℝ≥0) ∘
        (artinGaloisDef_82 A a).symm := by
      funext P x
      by_cases hx : x.2 = a
      · obtain ⟨α, b⟩ := x
        simp only at hx
        subst hx
        simp [ht, artinGaloisDef_82]
      · simp [ht, artinGaloisDef_82, hx]
    have e2 : (fun (x : Fin A × Fin A) o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X x o)) =
        Sum.elim (fun (α : Fin A) o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X (α, a) o))
          (fun (y : {x : Fin A × Fin A // x.2 ≠ a}) o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X y.1 o)) ∘
          (artinGaloisDef_82 A a).symm := by
      funext x
      by_cases hx : x.2 = a
      · obtain ⟨α, b⟩ := x
        simp only at hx
        subst hx
        simp [artinGaloisDef_82]
      · simp [artinGaloisDef_82, hx]
    show w.ConvexMeasureNs1088 ω S n (t a) (fun (x : Fin A × Fin A) o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X x o)) (B a) (e a)
    rw [e1, e2]
    exact h3
  have hS := CombinatoricsGraphNs232.ConvexMeasureNs74.core_arithmetic_prop_lem_8 hreg Finset.univ (by simpa using h_step_hyp_146) (fun a _ => h_step_hyp_45486 a) (by rw [hsum]; exact h_step_hyp_2438)
    h_eq_hyp_5914 (fun a _ => hB a) hBs (fun a _ => he a) (fun a _ => h_step_hyp_24042 a)
  rw [hsum] at hS
  intro X hX
  exact (hS X hX).mono (by linarith) le_rfl

end AnalyticZeroFree.Field.Quantitative
