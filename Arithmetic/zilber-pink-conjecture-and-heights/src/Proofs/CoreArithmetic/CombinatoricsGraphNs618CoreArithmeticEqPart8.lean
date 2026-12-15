module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Zmod344
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumLe1002

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1120 D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ] (b : σ → ℕ → ℝ → ℝ≥0)

theorem core_arithmetic_eq_of_zmod_lem_152 {m : ℕ} (E : σ → towerBound → ZMod m) {i j i' j' : σ} (hi'i : i' ≠ i) (h_ne_hyp_268 : i' ≠ j)
    (h_ne_hyp_86 : j' ≠ i) (s χ : ZMod m) :
    zmodZmodDef_24 (zmodZmodDef_24 E i' j' χ) i j s = zmodZmodDef_24 (zmodZmodDef_24 E i j s) i' j' χ := by
  funext α ω
  by_cases hα : α = i
  · subst hα
    simp [zmodZmodDef_24, Function.update_of_ne hi'i.symm, Function.update_of_ne h_ne_hyp_268.symm, Function.update_of_ne hi'i]
  · by_cases hα' : α = i'
    · subst hα'
      simp [zmodZmodDef_24, Function.update_of_ne hi'i, Function.update_of_ne h_ne_hyp_86]
    · simp [zmodZmodDef_24, Function.update_of_ne hα, Function.update_of_ne hα']

theorem core_arithmetic_eq_of_zmod_lem_82 (hb : ∀ α, ConvexMeasureNs1910 n (b α)) {i' j' : σ} (hi'j' : i' ≠ j') (h_ne_zero_hyp_1932 : b i' = b j')
    (χ : ZMod (p ^ n)) (E : σ → towerBound → ZMod (p ^ n)) (hE : MatrixLinearNs1134 fun ω α => E α ω) :
    Cone.ideal_mem_of_mvpoly_poly_lem S n b (fun ω α => zmodZmodDef_24 E i' j' χ α ω) = Cone.ideal_mem_of_mvpoly_poly_lem S n b (fun ω α => E α ω) := by
  have key := Cone.zmod_eq_lem_790 S hb hi'j' 0 (fun m μ _ => by simp [h_ne_zero_hyp_1932]) 1 χ hE
  convert key using 2
  funext ω α
  by_cases hα : α = i'
  · subst hα; simp [zmodZmodDef_24]
  · simp [zmodZmodDef_24, Function.update_of_ne hα]

theorem core_arithmetic_eq_of_zmod_lem_32 (hb : ∀ α, ConvexMeasureNs1910 n (b α)) {i j i' j' : σ} (hij : i ≠ j) (hi'i : i' ≠ i) (h_ne_hyp_268 : i' ≠ j) (h_ne_hyp_86 : j' ≠ i)
    (h_ne_hyp_94 : j' ≠ j) (hi'j' : i' ≠ j') (h_ne_zero_hyp_1932 : b i' = b j') (χ : ZMod (p ^ n)) (E : σ → towerBound → ZMod (p ^ n))
    (hE : MatrixLinearNs1134 fun ω α => E α ω) :
    (MatrixLinearNs1134 fun ω α => zmodZmodDef_24 E i' j' χ α ω) ∧
      Cone.ideal_mem_of_mvpoly_poly_lem S n b (fun ω α => zmodZmodDef_24 E i' j' χ α ω) = Cone.ideal_mem_of_mvpoly_poly_lem S n b (fun ω α => E α ω) ∧
      ∀ s : ℤ, zmodDef_344 S n b (zmodZmodDef_24 E i' j' χ) i j s = zmodDef_344 S n b E i j s := by
  refine ⟨core_arithmetic_eq_of_prime_zmod_lem_6 hi'j' hE χ, core_arithmetic_eq_of_zmod_lem_82 S b hb hi'j' h_ne_zero_hyp_1932 χ E hE, fun s => ?_⟩
  unfold zmodDef_344
  rw [core_arithmetic_eq_of_zmod_lem_152 E hi'i h_ne_hyp_268 h_ne_hyp_86]
  exact core_arithmetic_eq_of_zmod_lem_82 S b hb hi'j' h_ne_zero_hyp_1932 χ _ (core_arithmetic_eq_of_prime_zmod_lem_6 hij hE _)

theorem core_arithmetic_prop_of_zmod_lem_90 (hb : ∀ α, ConvexMeasureNs1910 n (b α)) {i j : σ} (hij : i ≠ j) (qs : List (σ × σ × ZMod (p ^ n)))
    (hoff : ∀ q ∈ qs, q.1 ≠ i ∧ q.1 ≠ j ∧ q.2.1 ≠ i ∧ q.2.1 ≠ j) (h_ne_zero_hyp_1932 : ∀ q ∈ qs, b q.1 = b q.2.1)
    (hdisj : (qs.flatMap fun q => [q.1, q.2.1]).Nodup) (E : σ → towerBound → ZMod (p ^ n))
    (hE : MatrixLinearNs1134 fun ω α => E α ω) :
    let E' := qs.foldr (fun q F => zmodZmodDef_24 F q.1 q.2.1 q.2.2) E
    (MatrixLinearNs1134 fun ω α => E' α ω) ∧ Cone.ideal_mem_of_mvpoly_poly_lem S n b (fun ω α => E' α ω) = Cone.ideal_mem_of_mvpoly_poly_lem S n b (fun ω α => E α ω) ∧
      ∀ s : ℤ, zmodDef_344 S n b E' i j s = zmodDef_344 S n b E i j s := by
  dsimp only
  induction qs with
  | nil => exact ⟨hE, rfl, fun _ => rfl⟩
  | cons q qs ih =>
    rw [List.flatMap_cons] at hdisj
    have hq : q.1 ≠ q.2.1 := by
      have h1 := (List.nodup_append.1 hdisj).1
      simpa using h1
    obtain ⟨hU, hM, hL⟩ := ih (fun r hr => hoff r (List.mem_cons_of_mem q hr))
      (fun r hr => h_ne_zero_hyp_1932 r (List.mem_cons_of_mem q hr)) (List.nodup_append.1 hdisj).2.1
    obtain ⟨h1, h2, h3, h4⟩ := hoff q (List.mem_cons_self ..)
    obtain ⟨hU', hM', hL'⟩ := core_arithmetic_eq_of_zmod_lem_32 S b hb hij h1 h2 h3 h4 hq (h_ne_zero_hyp_1932 q (List.mem_cons_self ..)) q.2.2 _ hU
    simp only [List.foldr_cons]
    exact ⟨hU', hM'.trans hM, fun s => (hL' s).trans (hL s)⟩

end AnalyticZeroFree.Field
