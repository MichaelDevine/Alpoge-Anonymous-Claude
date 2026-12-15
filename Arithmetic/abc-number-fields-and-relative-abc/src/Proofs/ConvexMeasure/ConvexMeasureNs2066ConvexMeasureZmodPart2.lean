import Proofs.CoreArithmetic.CoreArithmeticNs42CoreArithmeticEq

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs42.CombinatoricsGraphNs812.ConvexMeasureNs2066
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E Arithmetic2.E.CoreArithmeticNs42

theorem convex_measure_prop_of_zmod_lem_170 {q : ℕ} [NeZero q] {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → towerBound → ZMod q}
    (h : MatrixLinearNs370.MatrixLinearNs1134 (fun ω α => E α ω)) (β : σ) : MatrixLinearNs370.MatrixLinearNs1134 (E β) :=
  h.comp (MatrixLinearNs370.convex_measure_prop_of_surj_lem_8 (Pi.evalAddMonoidHom (fun _ : σ => ZMod q) β) fun c =>
      ⟨fun _ => c, rfl⟩)

section
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ} {ζ : SchemesCurvesNs758 W n}
  {κ κ₁ : ℝ} {l : ℝ≥0}

theorem convex_measure_eq_of_zmod_lem_364 (hz : ZmodZmodStruct ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : σ → towerBound → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) (β : σ)
    (hF : MatrixLinearNs370.MatrixLinearNs1134 (fun ω α => F α ω)) :
    ζ F (fun q => if q.1 = β then a q else 0) = ζ (fun _ : Unit => F β) (fun q => a (β, q.2)) := by
  let i : Unit ↪ σ := ⟨fun _ => β, fun x y _ => Subsingleton.elim x y⟩
  have hc : ∀ q : σ × Fin n, q.1 ∉ Set.range i → (if q.1 = β then a q else 0) = 0 := by
    intro q hq
    rw [if_neg]
    intro h
    exact hq ⟨(), h.symm⟩
  rw [hz.sub F i _ hF hc]
  congr 1
  funext q
  exact if_pos rfl

theorem sum_le_of_zmod_lem_12 (hz : ZmodZmodStruct ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ]
    (E E' : σ → towerBound → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) (β : σ)
    (hE : MatrixLinearNs370.MatrixLinearNs1134 (fun ω α => E α ω)) (h_exp_le_hyp_114 : MatrixLinearNs370.MatrixLinearNs1134 (fun ω α => E' α ω)) :
    dist (ζ E (fun q => if q.1 = β then a q else 0)) (ζ E' (fun q => if q.1 = β then a q else 0))
      ≤ 4 * (l * ∑ j, a (β, j)) * √(MatrixLinearNs370.H fun ω => E β ω - E' β ω) := by
  rw [convex_measure_eq_of_zmod_lem_364 hz E a β hE, convex_measure_eq_of_zmod_lem_364 hz E' a β h_exp_le_hyp_114]
  exact hz.mod (E β) (E' β) (fun q => a (β, q.2)) (convex_measure_prop_of_zmod_lem_170 hE β) (convex_measure_prop_of_zmod_lem_170 h_exp_le_hyp_114 β)

theorem sum_le_of_zmod_lem_6 (hz : ZmodZmodStruct ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ]
    (E E' : σ → towerBound → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0)
    (hE : MatrixLinearNs370.MatrixLinearNs1134 (fun ω α => E α ω)) (h_exp_le_hyp_114 : MatrixLinearNs370.MatrixLinearNs1134 (fun ω α => E' α ω)) :
    dist (ζ E a) (ζ E' a) ≤ ∑ α, 4 * (l * ∑ j, a (α, j)) *
        √(MatrixLinearNs370.H fun ω => E α ω - E' α ω) := by
  have hsplit : ∀ s : Finset σ, dist (ζ E fun q => if q.1 ∈ s then a q else 0)
      (ζ E' fun q => if q.1 ∈ s then a q else 0)
      ≤ ∑ α ∈ s, 4 * (l * ∑ j, a (α, j)) * √(MatrixLinearNs370.H fun ω => E α ω - E' α ω) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      let i : Empty ↪ σ := Function.Embedding.ofIsEmpty
      have hc : ∀ q : σ × Fin n, q.1 ∉ Set.range i →
          (if q.1 ∈ (∅ : Finset σ) then a q else 0) = 0 :=
        fun q _ => by simp
      rw [hz.sub E i _ hE hc, hz.sub E' i _ h_exp_le_hyp_114 hc, show E ∘ i = E' ∘ i from funext fun x => x.elim,
          dist_self]
      simp
    | insert β s hβ ih =>
      have mvpoly_poly_submodule_exists_lem_6 : (fun q : σ × Fin n => if q.1 ∈ insert β s then a q else 0) =
          (fun q => if q.1 = β then a q else 0) + fun q => if q.1 ∈ s then a q else 0 := by
        funext q
        by_cases h : q.1 = β
        · simp [h, hβ]
        · simp [h]
      rw [mvpoly_poly_submodule_exists_lem_6, hz.add E _ _ hE, hz.add E' _ _ h_exp_le_hyp_114, Finset.sum_insert hβ]
      exact (convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add (sum_le_of_zmod_lem_12 hz E E' a β hE h_exp_le_hyp_114) ih)
  simpa using hsplit Finset.univ

end

theorem convex_measure_eq_lem_5506 : IsCoreArithmeticEqPred624 := by
  intro hV h_step_hyp_16226
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_hyp_22036, -⟩ := hV
  intro A d n S σ _ _ Z P E E' p p' a hP hE h_exp_le_hyp_114 hpp
  obtain ⟨hu, hpr⟩ := hE
  obtain ⟨hu', h_not_hyp_156⟩ := h_exp_le_hyp_114
  have hp0 : 0 ≤ p := le_trans (by exact MeasureTheory.measureReal_nonneg) hpr
  have h_le_hyp_9426 : 0 ≤ p' := le_trans (by exact MeasureTheory.measureReal_nonneg) h_not_hyp_156
  have diff_on_diff_exists_lem_8 : Real.log (((P : ℕ) ^ n : ℕ) : ℝ) ≤ n * S.artinGaloisDef_1300 := by
    rw [Nat.cast_pow, Real.log_pow]
    exact mul_le_mul_of_nonneg_left (S.hP P hP).2 (Nat.cast_nonneg n)
  have hH : ∀ α, MatrixLinearNs370.H (fun ω => E α ω - E' α ω) ≤
      Real.binEntropy (p + p') + (p + p') * (n * S.artinGaloisDef_1300) := by
    intro α
    have h1 := h_step_hyp_22036 _ Z E E' p p' ⟨hu, hpr⟩ ⟨hu', h_not_hyp_156⟩ hpp α
    have h2 := mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (add_nonneg hp0 h_le_hyp_9426)
    linarith
  refine (sum_le_of_zmod_lem_6 (S.convex_measure_prop_lem_1608 P hP) E E' a hu hu').trans ?_
  calc ∑ α, 4 * (S.lam * ∑ j, a (α, j)) * √(MatrixLinearNs370.H fun ω => E α ω - E' α ω)
      ≤ ∑ α, 4 * (S.lam * ∑ j, a (α, j)) * √(Real.binEntropy (p + p') + (p + p') * (n * S.artinGaloisDef_1300)) := by
        gcongr with α
        exact hH α
    _ = (∑ x, (a x : ℝ)) * S.coreArithmeticDef_620 (p + p') := by
        rw [ConvexMeasureNs412.coreArithmeticDef_620, Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ => ?_
        push_cast
        ring

end Arithmetic2.E.CoreArithmeticNs42.CombinatoricsGraphNs812.ConvexMeasureNs2066
