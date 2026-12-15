module

public import Proofs.WittSubspace.Frames2WittSubspaceEqPart4
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1358Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3
public import Proofs.CoreArithmetic.MatrixLinearNs1650WittSubspaceNs1120Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.MatrixLinear.MatrixLinearNs370AlgClosureLoc6

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.Frames2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 ArtinDedekindLSeries.WittSubspaceNs408
open PlacedTensorLiouville.MatrixLinearNs1650 (PolynomialRingsNs74 MatrixLinearExpansionNs artin_galois_eq_lem_1890)

namespace CoreArithmeticNs3982

variable {p : ℕ} [Fact p.Prime]

theorem core_arithmetic_le_lem_3692 {L : Type*} [CoreArithmeticExtendNs4 L] {x y : FilteredRingGrading L} (h : ∀ ε > 0, MatrixLinearExpansionNs x y ε) : x = y := by
  have le : ∀ {x y : FilteredRingGrading L}, (∀ ε > 0, MatrixLinearExpansionNs x y ε) → ∀ a, x.step a ≤ y.step a := fun {x y} h a => by
    rw [y.left a]
    exact le_iInf₂ fun b hb => by simpa [sub_sub_cancel] using (h (a - b) (sub_pos.2 hb)).1 a
  exact FilteredRingGrading.ext (funext fun a => le_antisymm (le h a) (le (fun ε hε => (h ε hε).symm) a))

theorem core_arithmetic_eq_of_zmod_lem_50 {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {q : ℕ} [NeZero q] {E : σ → towerBound → ZMod q}
    (hE : MatrixLinearNs1134 fun ω α => E α ω) (i : τ ↪ σ) : MatrixLinearNs1134 fun ω k => E (i k) ω := by
  classical
  let f : (σ → ZMod q) →+ (τ → ZMod q) :=
    { toFun := fun g k => g (i k), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun g =>
    ⟨Function.extend i g 0, funext fun k => i.injective.extend_apply g 0 k⟩
  exact hE.comp (MatrixLinearNs370.convex_measure_prop_of_surj_lem_8 f hf)

theorem core_arithmetic_prop_of_matrix_coeff_lem {σ τ : Type} [Fintype σ] [DecidableEq σ] (i : τ ↪ σ) (M : Matrix τ σ (WittSubspaceNs46 p))
    (h : ∀ k α, (M k α).coeff 0 = if α = i k then 1 else 0) : IsFrame M := by
  have e : (fun k α => (M k α).coeff 0) = fun k => Pi.basisFun (MatrixLinearNs370.AlgClosureLoc6 p) σ (i k) := by
    funext k α
    rw [h, Pi.basisFun_apply, Pi.single_apply]
  unfold IsFrame
  rw [e]
  exact (Pi.basisFun _ σ).linearIndependent.comp _ i.injective

end CoreArithmeticNs3982

open CoreArithmeticNs3982 in
theorem ArtinGaloisNs962 : CoreArithmeticNs3982 := by
  intro _ p _ _ W n ζ ξ κ _ _ ex rule tr A σ τ _ _ _ _ Z w i a IsConvexMeasureExistsPred82 hw ha
  classical
  obtain ⟨_, _, hζ⟩ := ex.zeta
  let S : Matrix τ σ ℤ := (1 : Matrix σ σ ℤ).submatrix i id
  let a' : τ × Fin n → ℝ≥0 := fun q => a (i q.1, q.2)
  let T : Bool → Type := fun b => cond b τ σ
  let artinGaloisDef_540 : ∀ b, Fintype (T b) := fun b => by cases b <;> (dsimp only [T, cond]; infer_instance)
  let L : ∀ b, Matrix (T b) σ (WittSubspaceNs46 p) := fun b => match b with
    | false => (1 : Matrix σ σ (WittSubspaceNs46 p))
    | true => S.map (Int.cast : ℤ → WittSubspaceNs46 p)
  let b : ∀ b, T b × Fin n → ℝ≥0 := fun b => match b with
    | false => a
    | true => a'
  have absDef_256 : IsFrame (S.map (Int.cast : ℤ → WittSubspaceNs46 p)) := core_arithmetic_prop_of_matrix_coeff_lem i _ fun k α => by
    by_cases h : α = i k <;> simp [S, Matrix.one_apply, h, eq_comm]
  have matrix_linear_le_lem_2192 : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ], IsFrame (1 : Matrix ρ ρ (WittSubspaceNs46 p)) := fun {ρ} _ _ =>
    core_arithmetic_prop_of_matrix_coeff_lem (Function.Embedding.refl ρ) _ fun k α => by
      by_cases h : α = k <;> simp [Matrix.one_apply, h, Ne.symm]
  obtain ⟨E, hE, sum_ne_zero_of_abs_lem⟩ := tr Z w L b IsConvexMeasureExistsPred82 hw fun b => by cases b; exacts [matrix_linear_le_lem_2192, absDef_256]
  have h_lt_hyp_2190 : MatrixLinearNs1134 fun ω k => E (i k) ω := core_arithmetic_eq_of_zmod_lem_50 hE i
  have lin_indep_exists_lem : (fun k ω => ∑ β, ((S k β : ℤ) : ZMod (p ^ n)) * E β ω) = fun k => E (i k) := by
    funext k ω
    simp [S, Matrix.one_apply]
  have hU : MatrixLinearNs1134 fun ω k => ∑ β, ((S k β : ℤ) : ZMod (p ^ n)) * E β ω := by
    convert h_lt_hyp_2190 using 3 with ω k
    exact congrFun (congrFun lin_indep_exists_lem k) ω
  have pulled := rule.pull E S (1 : Matrix τ τ (WittSubspaceNs46 p)) a' hE hU matrix_linear_le_lem_2192
  rw [lin_indep_exists_lem, rule.base _ a' h_lt_hyp_2190, Matrix.one_mul] at pulled
  have base := rule.base E a hE
  have h_step_hyp_33792 : S.map (Int.cast : ℤ → WittSubspaceNs46 p) * w = w.submatrix i id := by
    ext k l
    simp [S, Matrix.mul_apply, Matrix.one_apply]
  have sub := hζ.sub E i a hE ha
  refine core_arithmetic_le_lem_3692 fun ε hε => ?_
  obtain ⟨Φ, Ψ, hΦ, hΨ, -, hn'⟩ := sum_ne_zero_of_abs_lem (ε / 2) (half_pos hε)
  have h0 : MatrixLinearExpansionNs (artin_galois_eq_lem_1890 hΦ (ζ E a)) (ξ Z w a) (ε / 2) := by
    have := hn' false
    rw [← base]
    simpa [L, b, Matrix.one_mul] using this
  have h1 : MatrixLinearExpansionNs (artin_galois_eq_lem_1890 hΦ (ζ E a)) (ξ Z (w.submatrix i id) a') (ε / 2) := by
    have e : ζ E a = ξ E (S.map (Int.cast : ℤ → WittSubspaceNs46 p)) a' := sub.trans pulled
    rw [e, ← h_step_hyp_33792]
    simpa [L, b] using hn' true
  simpa [add_halves] using h0.symm.trans h1

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.Frames2
