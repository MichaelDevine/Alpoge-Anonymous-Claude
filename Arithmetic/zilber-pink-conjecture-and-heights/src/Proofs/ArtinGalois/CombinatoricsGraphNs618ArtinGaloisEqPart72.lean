module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1034
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Zmod280
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogSumLePart7
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart10
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumLe1002
public import Proofs.ConvexMeasure.ConvexMeasureNs506ConvexMeasureLePart3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Field

namespace ArtinGaloisNs1086

theorem artin_galois_eq_of_zmod_lem_50 {ι : Type} [DecidableEq ι] {m : ℕ} (E : ι → towerBound → ZMod m) {i j i' j' : ι} (hi'i : i' ≠ i)
    (h_ne_hyp_268 : i' ≠ j) (h_ne_hyp_86 : j' ≠ i) (s χ : ZMod m) :
    zmodZmodDef_24 (zmodZmodDef_24 E i' j' χ) i j s = zmodZmodDef_24 (zmodZmodDef_24 E i j s) i' j' χ := by
  funext α ω
  by_cases hα : α = i
  · subst hα
    simp [zmodZmodDef_24, Function.update_of_ne hi'i.symm, Function.update_of_ne h_ne_hyp_268.symm, Function.update_of_ne hi'i]
  · by_cases hα' : α = i'
    · subst hα'
      simp [zmodZmodDef_24, Function.update_of_ne hi'i, Function.update_of_ne h_ne_hyp_86]
    · simp [zmodZmodDef_24, Function.update_of_ne hα, Function.update_of_ne hα']

theorem artin_galois_eq_of_prime_zmod_lem_16 (w : AnalyticZeroFree.CombinatoricsGraphNs232) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] {b : ι → ℕ → ℝ → ℝ≥0} (hb : ∀ i, ConvexMeasureNs1910 n (b i)) {i j : ι} (hij : i ≠ j) (h_ne_zero_hyp_1932 : b i = b j)
    (χ : ZMod ((P : ℕ) ^ n)) {F : ι → towerBound → ZMod ((P : ℕ) ^ n)} (hF : MatrixLinearNs1134 fun o α => F α o) :
    w.ideal_mem_of_mvpoly_poly_lem P n b (zmodZmodDef_24 F i j χ) = w.ideal_mem_of_mvpoly_poly_lem P n b F := by
  have key := AnalyticZeroFree.CombinatoricsGraphNs232.zmod_eq_lem_790 w P h7 hb hij 0 (fun m μ _ => by simp [h_ne_zero_hyp_1932]) 1 χ hF
  convert key using 2
  funext α o
  by_cases h : α = i
  · subst h; simp [zmodZmodDef_24]
  · simp [zmodZmodDef_24, Function.update_of_ne h]

def convexMeasureDef_306 {κ G : Type} [DecidableEq κ] [DecidableEq G] {m : ℕ} (E : Option κ × G → towerBound → ZMod m) (j : κ)
    (convexMeasureDef_462 : G) (c : G → ZMod m) (S : Finset G) : Option κ × G → towerBound → ZMod m :=
  fun i o => if i.1 = none ∧ i.2 ∈ S ∧ i.2 ≠ convexMeasureDef_462 then E i o + c i.2 * E (some j, i.2) o else E i o

variable {κ G : Type} [DecidableEq κ] [DecidableEq G] {m : ℕ}

theorem artin_galois_eq_of_zmod_lem_26 (E : Option κ × G → towerBound → ZMod m) (j : κ) (convexMeasureDef_462 : G) (c : G → ZMod m) :
    convexMeasureDef_306 E j convexMeasureDef_462 c ∅ = E := by
  funext i o
  simp [convexMeasureDef_306]

theorem artin_galois_eq_of_zmod_lem_36 (E : Option κ × G → towerBound → ZMod m) (j : κ) (convexMeasureDef_462 : G) (c : G → ZMod m) (S : Finset G) :
    convexMeasureDef_306 E j convexMeasureDef_462 c (insert convexMeasureDef_462 S) = convexMeasureDef_306 E j convexMeasureDef_462 c S := by
  funext i o
  simp only [convexMeasureDef_306, Finset.mem_insert]
  split_ifs <;> first | rfl | (exfalso; tauto)

theorem artin_galois_eq_of_zmod_lem_38 (E : Option κ × G → towerBound → ZMod m) (j : κ) (convexMeasureDef_462 : G) (c : G → ZMod m) {S : Finset G} {a : G}
    (ha : a ∉ S) (matrix_linear_ne_zero_lem_686 : a ≠ convexMeasureDef_462) :
    convexMeasureDef_306 E j convexMeasureDef_462 c (insert a S) = zmodZmodDef_24 (convexMeasureDef_306 E j convexMeasureDef_462 c S) (none, a) (some j, a) (c a) := by
  funext i o
  by_cases hi : i = (none, a)
  · subst hi
    simp [zmodZmodDef_24, convexMeasureDef_306, ha, matrix_linear_ne_zero_lem_686]
  · rw [zmodZmodDef_24, Function.update_of_ne hi]
    obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := i
    simp only [ne_eq, Prod.mk.injEq, not_and] at hi
    simp only [convexMeasureDef_306, Finset.mem_insert]
    split_ifs <;> first | rfl | (exfalso; tauto)

theorem artin_galois_eq_of_prime_zmod_lem_12 (w : AnalyticZeroFree.CombinatoricsGraphNs232) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {n : ℕ} [Fintype κ] [Fintype G]
    (b : Option κ × G → ℕ → ℝ → ℝ≥0) (hb : ∀ i, ConvexMeasureNs1910 n (b i)) (j : κ) (convexMeasureDef_462 : G)
    (heq : ∀ τ', τ' ≠ convexMeasureDef_462 → b (none, τ') = b (some j, τ')) (c : G → ZMod ((P : ℕ) ^ n))
    (E : Option κ × G → towerBound → ZMod ((P : ℕ) ^ n)) (hE : MatrixLinearNs1134 fun o i => E i o) (S : Finset G) :
    (MatrixLinearNs1134 fun o i => convexMeasureDef_306 E j convexMeasureDef_462 c S i o) ∧ w.ideal_mem_of_mvpoly_poly_lem P n b (convexMeasureDef_306 E j convexMeasureDef_462 c S) = w.ideal_mem_of_mvpoly_poly_lem P n b E ∧
      ∀ x, w.ideal_mem_of_mvpoly_poly_lem P n b (zmodZmodDef_24 (convexMeasureDef_306 E j convexMeasureDef_462 c S) (none, convexMeasureDef_462) (some j, convexMeasureDef_462) x) =
        w.ideal_mem_of_mvpoly_poly_lem P n b (zmodZmodDef_24 E (none, convexMeasureDef_462) (some j, convexMeasureDef_462) x) := by
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
  have val_fld_5684 : ((none : Option κ), convexMeasureDef_462) ≠ (some j, convexMeasureDef_462) := by simp
  refine Finset.induction_on S ?_ ?_
  · rw [artin_galois_eq_of_zmod_lem_26]
    exact ⟨hE, rfl, fun _ => rfl⟩
  · intro a S ha ih
    by_cases matrix_linear_ne_zero_lem_686 : a = convexMeasureDef_462
    · subst matrix_linear_ne_zero_lem_686
      rw [artin_galois_eq_of_zmod_lem_36]
      exact ih
    · rw [artin_galois_eq_of_zmod_lem_38 E j convexMeasureDef_462 c ha matrix_linear_ne_zero_lem_686]
      obtain ⟨hU, hM, hL⟩ := ih
      have coeff_ne_zero_of_val_lem : ((none : Option κ), a) ≠ (some j, a) := by simp
      refine ⟨AnalyticZeroFree.core_arithmetic_eq_of_prime_zmod_lem_6 coeff_ne_zero_of_val_lem hU _, (artin_galois_eq_of_prime_zmod_lem_16 w h7 hb coeff_ne_zero_of_val_lem (heq a matrix_linear_ne_zero_lem_686) _ hU).trans hM, fun x => ?_⟩
      rw [artin_galois_eq_of_zmod_lem_50 _ (i := (none, convexMeasureDef_462)) (j := (some j, convexMeasureDef_462)) (by simpa using matrix_linear_ne_zero_lem_686) (by simp) (by simp)]
      rw [artin_galois_eq_of_prime_zmod_lem_16 w h7 hb coeff_ne_zero_of_val_lem (heq a matrix_linear_ne_zero_lem_686) _ (AnalyticZeroFree.core_arithmetic_eq_of_prime_zmod_lem_6 val_fld_5684 hU x)]
      exact hL x

end ArtinGaloisNs1086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem artin_galois_prop_of_prime_zmod_lem_28 (w : CombinatoricsGraphNs232 L) {P : Nat.Primes} (hP : P ∈ w.IsMultiplicativeSpectrumPoint) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {σ₀ σ₁ : Type} [Fintype σ₀]
    [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (convexMeasureDef_462 : L ≃ₐ[ℚ] L)
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (heq : ∀ τ', τ' ≠ convexMeasureDef_462 → b (none, τ') = b (some (.inr j), τ')) (hb : ∀ i, ConvexMeasureNs1910 n (b i)) (V : Option (σ₀ ⊕ σ₁) → towerBound → 𝓞 L)
    {τ τ' : ℝ} (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n)) (hE : w.IsPrimeZmodPropPred2 P n τ E V)
    (u : 𝓞 L) {Θ : Type} [Fintype Θ] (Z : towerBound → Θ) (inf_place_fld_8 : Θ → 𝓞 L)
    (h_le_hyp_8596 : card_abs_prod_le_lem (fun o => inf_place_fld_8 (Z o) ≠ V none o + u * V (some (.inr j)) o) ≤ τ') (A₀ : Finset (σ₀ ⊕ σ₁))
    (κ : σ₀ ⊕ σ₁ → Θ → 𝓞 L) (hκ : ∀ γ ∈ A₀, ∀ o, V (some γ) o = κ γ (Z o)) :
    ∃ s : ℤ, (s : ZMod ((P : ℕ) ^ n)) = w.matrix_linear_exists_lem_470 P n (convexMeasureDef_462 • u) ∧
    ∃ E' : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n), MatrixLinearNs1134 (fun o i => E' i o) ∧
      (∀ i, i.1 ≠ none ∨ i.2 = convexMeasureDef_462 → E' i = E i) ∧
      w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n b E' = w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n b E ∧
      (∀ x : ZMod ((P : ℕ) ^ n), w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n b (zmodZmodDef_24 E' (none, convexMeasureDef_462) (some (.inr j), convexMeasureDef_462) x) =
        w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n b (zmodZmodDef_24 E (none, convexMeasureDef_462) (some (.inr j), convexMeasureDef_462) x)) ∧
      card_abs_prod_le_lem (fun o => primeZmodZmodDef_6 E' (none, convexMeasureDef_462) (some (.inr j), convexMeasureDef_462) (some s) o ≠ w.matrix_linear_exists_lem_470 P n (convexMeasureDef_462 • inf_place_fld_8 (Z o))) ≤
        2 * τ + τ' ∧
      (∀ τ'', τ'' ≠ convexMeasureDef_462 → card_abs_prod_le_lem (fun o => E' (none, τ'') o ≠ w.matrix_linear_exists_lem_470 P n (τ'' • inf_place_fld_8 (Z o))) ≤ 2 * τ + τ') ∧
      ∀ γ ∈ A₀, ∀ τ'', card_abs_prod_le_lem (fun o => E' (some γ, τ'') o ≠ w.matrix_linear_exists_lem_470 P n (τ'' • κ γ (Z o))) ≤ τ := by
  classical
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
  have val_fld_2826 : MatrixLinearNs1134 fun o (i : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) => E i o := by
    have := hE.1
    convert this
  obtain ⟨hU, hM, hL⟩ := ArtinGaloisNs1086.artin_galois_eq_of_prime_zmod_lem_12 w.combinatoricsGraphDef_32 h7 b hb (.inr j) convexMeasureDef_462 heq
    (fun τ'' => w.matrix_linear_exists_lem_470 P n (τ'' • u)) E val_fld_2826 Finset.univ
  set E' := ArtinGaloisNs1086.convexMeasureDef_306 E (.inr j) convexMeasureDef_462 (fun τ'' => w.matrix_linear_exists_lem_470 P n (τ'' • u)) Finset.univ with h_exp_le_hyp_114
  have h_step_hyp_48690 : ∀ i : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L), i.1 ≠ none ∨ i.2 = convexMeasureDef_462 → E' i = E i := by
    intro i hi
    funext o
    rw [h_exp_le_hyp_114, ArtinGaloisNs1086.convexMeasureDef_306, if_neg]
    rintro ⟨h1, -, h3⟩
    rcases hi with hi | hi
    · exact hi h1
    · exact h3 hi
  have matrix_linear_mem_of_ideal_lem_42 : ∀ τ'', τ'' ≠ convexMeasureDef_462 → ∀ o,
      E' (none, τ'') o = E (none, τ'') o + w.matrix_linear_exists_lem_470 P n (τ'' • u) * E (some (.inr j), τ'') o := by
    intro τ'' hτ o
    simp [h_exp_le_hyp_114, ArtinGaloisNs1086.convexMeasureDef_306, hτ]
  have key : ∀ τ'' o, E (none, τ'') o = w.matrix_linear_exists_lem_470 P n (τ'' • V none o) →
      E (some (.inr j), τ'') o = w.matrix_linear_exists_lem_470 P n (τ'' • V (some (.inr j)) o) →
      inf_place_fld_8 (Z o) = V none o + u * V (some (.inr j)) o →
      E (none, τ'') o + w.matrix_linear_exists_lem_470 P n (τ'' • u) * E (some (.inr j), τ'') o = w.matrix_linear_exists_lem_470 P n (τ'' • inf_place_fld_8 (Z o)) := by
    intro τ'' o h1 h2 h3
    rw [h1, h2, h3, smul_add, smul_mul', map_add, w.matrix_eq_lem_990 hP]
  have bound : ∀ τ'', card_abs_prod_le_lem (fun o => E (none, τ'') o + w.matrix_linear_exists_lem_470 P n (τ'' • u) * E (some (.inr j), τ'') o ≠
      w.matrix_linear_exists_lem_470 P n (τ'' • inf_place_fld_8 (Z o))) ≤ 2 * τ + τ' := by
    intro τ''
    calc _ ≤ τ + (τ + τ') := PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506.convex_measure_le_lem_1206 (hE.2 none τ'')
          (PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506.convex_measure_ne_lem_36 (hE.2 (some (.inr j)) τ'') h_le_hyp_8596) (fun o h1 h23 => by
            simp only [not_not, not_or, ne_eq] at h1 h23 ⊢
            exact key τ'' o h1 h23.1 h23.2)
      _ = 2 * τ + τ' := by ring
  refine ⟨((w.matrix_linear_exists_lem_470 P n (convexMeasureDef_462 • u)).val : ℤ), by rw [Int.cast_natCast, ZMod.natCast_zmod_val], E', by convert hU, h_step_hyp_48690, hM,
    hL, ?_, ?_, ?_⟩
  · have h0 : E' (none, convexMeasureDef_462) = E (none, convexMeasureDef_462) := h_step_hyp_48690 _ (Or.inr rfl)
    have h1 : E' (some (.inr j), convexMeasureDef_462) = E (some (.inr j), convexMeasureDef_462) := h_step_hyp_48690 _ (Or.inl (by simp))
    have hs : (((w.matrix_linear_exists_lem_470 P n (convexMeasureDef_462 • u)).val : ℤ) : ZMod ((P : ℕ) ^ n)) = w.matrix_linear_exists_lem_470 P n (convexMeasureDef_462 • u) := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    simp only [primeZmodZmodDef_6, Option.elim, h0, h1, hs]
    exact bound convexMeasureDef_462
  · intro τ'' hτ
    simp only [matrix_linear_mem_of_ideal_lem_42 τ'' hτ]
    exact bound τ''
  · intro γ hγ τ''
    rw [h_step_hyp_48690 (some γ, τ'') (Or.inl (by simp))]
    simp only [← hκ γ hγ]
    exact hE.2 (some γ) τ''

end AnalyticZeroFree.Field.Quantitative
