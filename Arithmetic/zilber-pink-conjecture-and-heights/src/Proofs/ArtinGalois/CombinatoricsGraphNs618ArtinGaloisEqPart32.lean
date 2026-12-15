module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinearEqPart5
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticEqPart8
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MvpolyPoly60
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618MvpolyPoly60

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal NumberField
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs3206
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c : ℕ}
  {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
  {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734]
  {N : ℕ} [NeZero N] {AlgebraicNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] (MatrixLinearNs2022 : ArtinGaloisNs2146 w sc g c σ₀ σ₁ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers)

open Classical in
theorem artin_galois_eq_of_prime_zmod_lem_64 (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) (n : ℕ) (hb : ∀ i, ConvexMeasureNs1910 n (MatrixLinearNs2022.b i))
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n)) (hE : MatrixLinearNs1134 fun o i => E i o)
    (s : ZMod ((P : ℕ) ^ n)) :
    w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n MatrixLinearNs2022.b (zmodZmodDef_12 MatrixLinearNs2022 E s) =
      w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n MatrixLinearNs2022.b (zmodZmodDef_24 E (none, MatrixLinearNs2022.τ) (some (.inr MatrixLinearNs2022.j), MatrixLinearNs2022.τ) s) := by
  rw [CombinatoricsGraphNs232.convex_measure_eq_of_prime_zmod_lem_6 _ P hP, CombinatoricsGraphNs232.convex_measure_eq_of_prime_zmod_lem_6 _ P hP]
  congr 1
  let H : Finset (L ≃ₐ[ℚ] L) → Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n) :=
    fun T i o => if i.1 = none ∧ i.2 ∈ T then E i o + s * E (some (.inr MatrixLinearNs2022.j), i.2) o else E i o
  have coeff_ne_zero_of_val_lem : ∀ τ' : L ≃ₐ[ℚ] L,
      ((none, τ') : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ≠ (some (.inr MatrixLinearNs2022.j), τ') := by
    intro τ' h
    simp at h
  have h1 : H {MatrixLinearNs2022.τ} = zmodZmodDef_24 E (none, MatrixLinearNs2022.τ) (some (.inr MatrixLinearNs2022.j), MatrixLinearNs2022.τ) s := by
    funext i o
    rcases i with ⟨_ | γ, τ'⟩
    · by_cases h : τ' = MatrixLinearNs2022.τ
      · subst h; simp [H, zmodZmodDef_24]
      · simp [H, zmodZmodDef_24, Function.update_apply, h]
    · simp [H, zmodZmodDef_24, Function.update_apply]
  have step : ∀ (T : Finset (L ≃ₐ[ℚ] L)) (a : L ≃ₐ[ℚ] L), a ∉ T → a ≠ MatrixLinearNs2022.τ →
      H (insert MatrixLinearNs2022.τ (insert a T)) = zmodZmodDef_24 (H (insert MatrixLinearNs2022.τ T)) (none, a) (some (.inr MatrixLinearNs2022.j), a) s := by
    intro T a h_step_hyp_25766 h_mem_hyp_1332
    funext i o
    rcases i with ⟨_ | γ, τ'⟩
    · by_cases h : τ' = a
      · subst h; simp [H, zmodZmodDef_24, h_step_hyp_25766, h_mem_hyp_1332]
      · simp [H, zmodZmodDef_24, Function.update_apply, h]
    · simp [H, zmodZmodDef_24, Function.update_apply]
  have key : ∀ T : Finset (L ≃ₐ[ℚ] L), MatrixLinearNs2022.τ ∉ T →
      (MatrixLinearNs1134 fun o i => H (insert MatrixLinearNs2022.τ T) i o) ∧
        Cone.ideal_mem_of_mvpoly_poly_lem (w.combinatoricsGraphDef_32.sys P hP) n MatrixLinearNs2022.b (fun o i => H (insert MatrixLinearNs2022.τ T) i o) =
          Cone.ideal_mem_of_mvpoly_poly_lem (w.combinatoricsGraphDef_32.sys P hP) n MatrixLinearNs2022.b (fun o i => H {MatrixLinearNs2022.τ} i o) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨?_, rfl⟩
      simp only [insert_empty_eq, h1]
      exact AnalyticZeroFree.ConvexMeasureNs1320.core_arithmetic_eq_lem_11714 hE (coeff_ne_zero_of_val_lem MatrixLinearNs2022.τ) s
    | @insert a T h_step_hyp_25766 ih =>
      intro hτ
      have h_mem_hyp_1332 : a ≠ MatrixLinearNs2022.τ := fun h => hτ (h ▸ Finset.mem_insert_self a T)
      have ih' := ih fun h => hτ (Finset.mem_insert_of_mem h)
      rw [step T a h_step_hyp_25766 h_mem_hyp_1332]
      refine ⟨AnalyticZeroFree.ConvexMeasureNs1320.core_arithmetic_eq_lem_11714 ih'.1 (coeff_ne_zero_of_val_lem a) s, ?_⟩
      rw [← ih'.2]
      have h_diff_on_diff_eventually_hyp : ∀ m, ∀ μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 (P : ℕ),
          MatrixLinearNs2022.b (none, a) (m + ((0 : Fin 2) : ℕ)) μ ≤ MatrixLinearNs2022.b (some (.inr MatrixLinearNs2022.j), a) m μ := by
        intro m μ _
        simp [ArtinGaloisNs2146.b, MatrixLinearNs2022.eq a h_mem_hyp_1332]
      have h_coeff_eq_hyp_48 := Cone.zmod_eq_lem_790 (w.combinatoricsGraphDef_32.sys P hP) hb (coeff_ne_zero_of_val_lem a) (0 : Fin 2) h_diff_on_diff_eventually_hyp 1 s ih'.1
      rw [← h_coeff_eq_hyp_48]
      congr 1
      funext o i
      by_cases hi : i = (none, a)
      · subst hi; simp [zmodZmodDef_24]
      · simp [zmodZmodDef_24, Function.update_apply, hi]
  have core_arithmetic_eq_lem_7230 : zmodZmodDef_12 MatrixLinearNs2022 E s = H (insert MatrixLinearNs2022.τ (Finset.univ.erase MatrixLinearNs2022.τ)) := by
    funext i o
    rcases i with ⟨_ | γ, τ'⟩
    · simp [H, zmodZmodDef_12]
    · simp [H, zmodZmodDef_12]
  rw [core_arithmetic_eq_lem_7230, (key _ (Finset.notMem_erase _ _)).2, h1]

open Classical in
theorem artin_galois_eq_of_prime_zmod_lem_42 (P : Nat.Primes) (hP : 7 ≤ (P : ℕ))
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ sc.n)) (hE : MatrixLinearNs1134 fun o i => E i o)
    (s : ZMod ((P : ℕ) ^ sc.n)) :
    w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P sc.n MatrixLinearNs2022.b (zmodZmodDef_12 MatrixLinearNs2022 E s) =
      w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P sc.n MatrixLinearNs2022.b (zmodZmodDef_24 E (none, MatrixLinearNs2022.τ) (some (.inr MatrixLinearNs2022.j), MatrixLinearNs2022.τ) s) := by
  have hb : ∀ i, ConvexMeasureNs1910 sc.n (MatrixLinearNs2022.b i) := by
    intro i
    obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := MatrixLinearNs2022.convex_measure_eq_lem_2594 i
    refine ⟨fun m => ?_, ⟨MatrixLinearNs2022.MatrixLinearNs298.toNNReal * B, fun m μ => mul_le_mul_of_nonneg_left (hB m μ) (zero_le)⟩,
      fun m μ => mul_le_mul_of_nonneg_left (hd m μ) (zero_le), fun m hm' => ?_⟩
    · exact (hm m).const_mul _
    · funext μ
      simp [ArtinGaloisNs2146.b, hz m hm']
  exact artin_galois_eq_of_prime_zmod_lem_64 MatrixLinearNs2022 P hP sc.n hb E hE s

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs3206
