module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618SchemesCurvesNs116
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogExpGalois
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart88
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart11
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Zmod44
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasure1232
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MonoPart3
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisExistsPart5
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureLePart7
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart32
public import Proofs.CoreArithmetic.ArtinGaloisNs3206LogLe1496
public import Proofs.CoreArithmetic.AnalyticZeroFreeLogLe1304
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart10
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeSumLe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Field

open Classical in
theorem artin_galois_le_of_galois_lem_6 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (hH : IsExpGaloisExistsPred L) :
    ∃ c' : ℕ, 1 ≤ c' ∧ ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), w.ArtinGaloisNs1530 c' sc g → w.ArtinGaloisNs846 sc.ω →
      w.artinGaloisDef_1328 ≤ sc.T →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
      (h_step_hyp_47426 h_step_hyp_44734 : Type) [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734]
      (N : ℕ) [NeZero N] (AlgebraicNumbers : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (AlgebraicNumbers γ)] (MatrixLinearNs2022 : ArtinGaloisNs2146 w sc g c' σ₀ σ₁ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers),
    ∀ (k : ℕ), (k : ℝ) ≤ sc.T ^ 61 →
    ∀ v : ℤ, |v| ≤ (k : ℤ) + 2 →
    ∃ z : w.W.M.F, w.ConvexMeasureReductionNs2 z ∧ ConvexMeasureNs836 z (⌈2 * MatrixLinearNs2022.MatrixLinearNs298 * sc.T ^ 4⌉₊ + 4) ∧ w.height_2 z ≤ (g.β * sc.T) ^ c' ∧
      sc.ω.ConvexMeasureNs2124 (sc.T ^ 190)⁻¹ fun P =>
        ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ sc.n),
          w.IsPrimeZmodPropPred2 P sc.n (sc.τ / 4) E MatrixLinearNs2022.V →
          dist (w.zmodZmodDef P z) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P sc.n MatrixLinearNs2022.b
            (zmodZmodDef_24 E (none, MatrixLinearNs2022.τ) (some (.inr MatrixLinearNs2022.j), MatrixLinearNs2022.τ) (v : ZMod ((P : ℕ) ^ sc.n)))) ≤
            g.β * (sc.T ^ 190)⁻¹ := by
  obtain ⟨cH, h_le_hyp_11060⟩ := hH 200
  refine ⟨3 * cH + 1001, by omega, ?_⟩
  intro w sc g h_step_hyp_34260 hIn h_lt_hyp_1864 σ₀ σ₁ _ _ _ _ h_step_hyp_47426 h_step_hyp_44734 _ _ _ _ N _ AlgebraicNumbers _ MatrixLinearNs2022 k hk v core_arithmetic_eq_lem_15176
  have h_step_hyp_17082 : w.ArtinGaloisNs2642 cH sc g sc.T := (CombinatoricsGraphNs232.ArtinGaloisNs1530.mono w (by omega) h_step_hyp_34260).2
  obtain ⟨⟨he, -⟩, -, -, h_step_hyp_55652, hlo, hΛ, -, -, -⟩ := h_step_hyp_34260.1
  have hT := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  have val_fld_5822 : 1 ≤ sc.T := by linarith
  have h_step_hyp_23530 : sc.T ^ 200 ≤ g.β := le_trans (pow_le_pow_right₀ val_fld_5822 (by omega)) h_step_hyp_55652
  have h_le_hyp_2972 : 1 ≤ g.β := le_trans (one_le_pow₀ val_fld_5822) h_step_hyp_23530
  have h_mem_hyp_3552 : 100 ≤ g.β * sc.T := by nlinarith
  have h_le_hyp_5008 : 1 ≤ g.β * sc.T := by linarith
  have h_step_hyp_18100 := MatrixLinearNs2022.prop_fld_398
  have h_eq_hyp_6572 := MatrixLinearNs2022.prop_fld_672
  have h_le_hyp_13260 : 0 ≤ MatrixLinearNs2022.MatrixLinearNs298 := by linarith
  have h_eq_hyp_7952 : ((MatrixLinearNs2022.MatrixLinearNs298.toNNReal : ℝ)) = MatrixLinearNs2022.MatrixLinearNs298 := Real.coe_toNNReal _ h_le_hyp_13260
  have val_fld_2938 : 1 ≤ (g.β * sc.T) ^ (3 * cH + 1001) := one_le_pow₀ h_le_hyp_5008
  have h_le_hyp_8238 : 1000 ≤ 3 * cH + 1000 := by omega
  have hD1 : 1 ≤ Fintype.card w.D := w.card_le_lem_8
  have h_card_le_hyp_180 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast hD1
  have h_eq_hyp_8870 : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [w.finrank_card_le_lem_2, ← Nat.card_eq_fintype_card]; exact IsGalois.card_aut_eq_finrank ℚ L
  have h_le_hyp_12796 : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ sc.T := by
    rw [Fintype.card_prod, h_eq_hyp_8870]; push_cast; linarith [MatrixLinearNs2022.card]
  have h_le_hyp_6240 : 1 ≤ Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) := Fintype.card_pos
  have h_card_le_hyp_242 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) := by exact_mod_cast h_le_hyp_6240
  have h_step_hyp_27566 : (Fintype.card w.D : ℝ) ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by exact_mod_cast Fintype.card_pos
    exact le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h1) MatrixLinearNs2022.card
  have h_step_hyp_40126 : 0 ≤ w.artinGaloisDef_1328 := le_trans (by positivity) w.finrank_card_le_lem_22
  have hinv : (sc.T ^ 1000)⁻¹ ≤ (sc.T ^ (4 * 200 + 4))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by norm_num))
  have h_le_hyp_1822 : sc.τ ≤ (sc.T ^ 1000)⁻¹ := core_arithmetic_le_lem_6088 hT (by omega : 1000 ≤ 3 * cH + 1001) sc.polynomial_rings_lt_lem_40 he sc.prop_fld_2020
  have h_step_hyp_8564 : ∀ P ∈ sc.ω.S, 7 ≤ (P : ℕ) := by
    intro P hP
    have h1 := (sc.computable_exists_lem_38 P hP).1
    have h2 : g.β * sc.T ≤ (g.β * sc.T) ^ (3 * cH + 1001) := by
      calc g.β * sc.T = (g.β * sc.T) ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ h_le_hyp_5008 (by omega)
    have : (7 : ℝ) ≤ (P : ℕ) := by linarith
    exact_mod_cast this
  have h_step_hyp_21332 : ∀ α, MatrixLinearNs1134 (ArtinGaloisNs3206.IsMvpolyPolyEqPred104 MatrixLinearNs2022 v α) := fun α => by
    cases α with
    | none => exact ArtinGaloisNs3206.convex_measure_eq_lem_2300 MatrixLinearNs2022 v
    | some γ => exact MatrixLinearNs2022.prop_fld_380 γ
  have h_log_hyp_370 : ∀ x : ℕ, 0 < x → (Fintype.card w.D : ℝ) * Real.log x ≤ sc.T → (x : ℝ) ≤ Real.exp sc.T := by
    intro x hx h
    have hx' : (0 : ℝ) < x := by exact_mod_cast hx
    have h_ne_zero_hyp_608 : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx)
    have : Real.log x ≤ sc.T := le_trans (le_mul_of_one_le_left h_ne_zero_hyp_608 h_card_le_hyp_180) h
    exact (Real.log_le_iff_le_exp hx').1 this
  have h_mono_hyp_24 : ∀ x : ℝ, sc.Y ^ sc.n * (g.β * sc.T) ^ (3 * cH + 1001) ≤ x → 0 ≤ x →
      sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ x := by
    intro x hx hx0
    rcases le_or_gt (sc.Y ^ sc.n) 0 with h | h
    · have : sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (by positivity)
      linarith
    · have := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_le_hyp_5008 (by omega : cH ≤ 3 * cH + 1001)) h.le
      linarith
  have h_le_hyp_13630 : (AlgebraicNumbers (.inr MatrixLinearNs2022.j) : ℝ) ≤ N := by
    have : (AlgebraicNumbers (.inr MatrixLinearNs2022.j) : ℝ) ≤ AlgebraicNumbers (.inr MatrixLinearNs2022.j) * sc.T ^ (3 * cH + 1001) :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ val_fld_5822)
    linarith [MatrixLinearNs2022.val_fld_5894.1]
  have h_step_hyp_52320 : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ (ArtinGaloisNs3206.matrix_linear_eq_lem_11738 N AlgebraicNumbers α : ℝ) := fun α => by
    cases α with
    | none => exact h_mono_hyp_24 _ (((MatrixLinearNs2022.prop_fld_1736 _).1).trans h_le_hyp_13630) (by positivity)
    | some γ => exact h_mono_hyp_24 _ (MatrixLinearNs2022.prop_fld_1736 γ).1 (by positivity)
  have h_step_hyp_50322 : ∀ α, (ArtinGaloisNs3206.matrix_linear_eq_lem_11738 N AlgebraicNumbers α : ℝ) ≤ Real.exp sc.T := fun α => by
    cases α with
    | none => exact h_log_hyp_370 N (NeZero.pos N) MatrixLinearNs2022.val_fld_5894.2
    | some γ => exact h_log_hyp_370 _ (NeZero.pos _) (MatrixLinearNs2022.prop_fld_1736 γ).2
  have J : ∀ i : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L), w.ArtinGaloisNs814 sc.ω i.2 (ArtinGaloisNs3206.matrix_linear_eq_lem_11738 N AlgebraicNumbers i.1) sc.n (MatrixLinearNs2022.a i)
      (sc.T ^ cH) (g.β * sc.T ^ cH) (sc.T ^ 200)⁻¹ (sc.T ^ (4 * 200 + 4))⁻¹ (sc.T ^ 200)⁻¹ := fun i =>
    Classical.choice (h_le_hyp_11060 w i.2 sc g h_step_hyp_17082 (MatrixLinearNs2022.a i) (ArtinGaloisNs3206.matrix_linear_eq_lem_11738 N AlgebraicNumbers i.1) (MatrixLinearNs2022.convex_measure_eq_lem_2594 i) (MatrixLinearNs2022.prop_fld_2110 i)
      (MatrixLinearNs2022.le_one i) (h_step_hyp_52320 i.1) (h_step_hyp_50322 i.1))
  have h_ne_zero_hyp_1696 := g.val_fld_5168
  have h_eq_hyp_8132 : (g.β * sc.T) ^ (3 * cH + 1000) ≤ sc.ω.Λ := le_trans (pow_le_pow_right₀ h_le_hyp_5008 (by omega)) hΛ
  obtain ⟨-, ⟨y, hyR, -, h_step_hyp_46142⟩, -⟩ := w.combinatorics_graph_prop_of_card_zmod_lem_6 (δ := (sc.T ^ 200)⁻¹) J MatrixLinearNs2022.convex_measure_eq_lem_2594
    (ArtinGaloisNs3206.IsMvpolyPolyEqPred104 MatrixLinearNs2022 v) h_step_hyp_21332 (fun _ => 1) (fun _ => le_rfl)
    (N := Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) le_rfl h_le_hyp_6240 (one_le_pow₀ val_fld_5822) (by positivity)
    (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ val_fld_5822)) (by positivity) (by positivity) hIn
    (ArtinGaloisNs3206.log_le_lem_1126 hT h_le_hyp_2972 h_card_le_hyp_242 h_le_hyp_12796 (Nat.cast_nonneg _) h_step_hyp_27566 h_step_hyp_40126 h_lt_hyp_1864 h_eq_hyp_8132)
  simp only [one_mul] at h_step_hyp_46142
  have h_eq_hyp_1724 := CombinatoricsGraphNs232.SchemesCurvesNs116.smul w MatrixLinearNs2022.convex_measure_eq_lem_2594 h_step_hyp_46142 MatrixLinearNs2022.MatrixLinearNs298.toNNReal
  have hy1 := IsRat.convex_measure_prop_lem_1232 hyR MatrixLinearNs2022.MatrixLinearNs298.toNNReal
  have hb : ∀ i, ConvexMeasureNs1910 sc.n (MatrixLinearNs2022.b i) := fun i => ConvexMeasureNs1910.smul (MatrixLinearNs2022.convex_measure_eq_lem_2594 i) MatrixLinearNs2022.MatrixLinearNs298.toNNReal
  have h_eq_hyp_636 : (Fintype.card w.D : ℝ) * ((((k + 2) * AlgebraicNumbers (.inr MatrixLinearNs2022.j) : ℕ)) : ℝ) / N ≤ 3 * (sc.T ^ 939)⁻¹ := by
    have h_ne_zero_hyp_604 : (0 : ℝ) < AlgebraicNumbers (.inr MatrixLinearNs2022.j) := by exact_mod_cast NeZero.pos _
    have hD0 : (0 : ℝ) < Fintype.card w.D := by linarith
    have val_fld_4070 : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
    have h_le_hyp_4876 : (AlgebraicNumbers (.inr MatrixLinearNs2022.j) : ℝ) * sc.T ^ (3 * cH + 1000) ≤ N / Fintype.card w.D := by
      rw [le_div_iff₀ hD0]
      have h1 := MatrixLinearNs2022.val_fld_5894.1
      have e1 : sc.T ^ (3 * cH + 1001) = sc.T ^ (3 * cH + 1000) * sc.T := pow_succ _ _
      rw [e1] at h1
      have hp : 0 ≤ (AlgebraicNumbers (.inr MatrixLinearNs2022.j) : ℝ) * sc.T ^ (3 * cH + 1000) := by positivity
      calc (AlgebraicNumbers (.inr MatrixLinearNs2022.j) : ℝ) * sc.T ^ (3 * cH + 1000) * Fintype.card w.D
          ≤ (AlgebraicNumbers (.inr MatrixLinearNs2022.j) : ℝ) * sc.T ^ (3 * cH + 1000) * sc.T := mul_le_mul_of_nonneg_left h_step_hyp_27566 hp
        _ = (AlgebraicNumbers (.inr MatrixLinearNs2022.j) : ℝ) * (sc.T ^ (3 * cH + 1000) * sc.T) := by ring
        _ ≤ N := h1
    have h2 := core_arithmetic_le_lem_916 hT h_le_hyp_8238 hk h_ne_zero_hyp_604 h_le_hyp_4876
    have e : (Fintype.card w.D : ℝ) * ((((k + 2) * AlgebraicNumbers (.inr MatrixLinearNs2022.j) : ℕ)) : ℝ) / N
        = ((k : ℝ) + 2) * AlgebraicNumbers (.inr MatrixLinearNs2022.j) / (N / Fintype.card w.D) := by
      push_cast
      field_simp
    rw [e]
    exact h2
  have hsum : 2 * (sc.τ / 4) + Fintype.card w.D * ((((k + 2) * AlgebraicNumbers (.inr MatrixLinearNs2022.j) : ℕ)) : ℝ) / N ≤
      (sc.T ^ (4 * 200 + 4))⁻¹ := by
    have := core_arithmetic_le_lem_274 hT sc.core_arithmetic_lt_lem_244.le h_le_hyp_1822 h_eq_hyp_636
    linarith
  have hmono : ∀ (P : Nat.Primes) {ε ε' : ℝ}
      (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ sc.n)) (V : Option (σ₀ ⊕ σ₁) → towerBound → 𝓞 L),
      w.IsPrimeZmodPropPred2 P sc.n ε E V → ε ≤ ε' → w.IsPrimeZmodPropPred2 P sc.n ε' E V :=
    fun P _ _ E V h hle => ⟨h.1, fun α τ' => (h.2 α τ').trans hle⟩
  have h_step_hyp_55576 := ArtinGaloisNs3206.card_ne_of_abs_lem_2 MatrixLinearNs2022 v core_arithmetic_eq_lem_15176
  have h_step_hyp_4898 : ∀ P ∈ sc.ω.S, ∃ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ sc.n),
      w.IsPrimeZmodPropPred2 P sc.n (sc.T ^ (4 * 200 + 4))⁻¹ E (fun α => w.artinGaloisDef_1058 1 (ArtinGaloisNs3206.IsMvpolyPolyEqPred104 MatrixLinearNs2022 v α)) := by
    intro P hP
    obtain ⟨E, hE⟩ := CombinatoricsGraphNs232.zmod_prop_lem_14 (by omega) h_step_hyp_34260 hIn MatrixLinearNs2022 P hP
    exact ⟨_, hmono P _ _ (ArtinGaloisNs3206.zmod_eq_of_prime_lem_98 MatrixLinearNs2022 P sc.n v E hE h_step_hyp_55576) hsum⟩
  have h_step_hyp_16176 : ∀ P ∈ sc.ω.S, ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ sc.n),
      MatrixLinearNs1134 (fun o i => E i o) → norm_integral_eq_of_measurable_lem (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P sc.n MatrixLinearNs2022.b E) ≤ MatrixLinearNs2022.MatrixLinearNs298 * sc.T := by
    intro P hP E hE
    refine (w.combinatoricsGraphDef_32.log_card_le_lem_150 P (h_step_hyp_8564 P hP) hb (ϱ := MatrixLinearNs2022.MatrixLinearNs298.toNNReal) (fun i μ _ => ?_) hE).trans ?_
    · show MatrixLinearNs2022.MatrixLinearNs298.toNNReal * MatrixLinearNs2022.a i 0 μ ≤ MatrixLinearNs2022.MatrixLinearNs298.toNNReal
      exact mul_le_of_le_one_right (by positivity) (MatrixLinearNs2022.le_one i 0 μ)
    · rw [h_eq_hyp_7952]
      apply mul_le_mul_of_nonneg_left _ h_le_hyp_13260
      have hP1 : (1 : ℝ) ≤ (P : ℕ) := by
        have := h_step_hyp_8564 P hP
        exact_mod_cast (by omega : 1 ≤ (P : ℕ))
      have h_step_hyp_49020 : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P hP).2
      have h_log_le_hyp_12 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by linarith) h_step_hyp_49020
      have h_ne_zero_hyp_608 : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg hP1
      have hnl : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T :=
        le_trans (mul_le_mul_of_nonneg_left h_log_le_hyp_12 (Nat.cast_nonneg _)) sc.log_le_fld_60
      have key := mul_le_mul h_le_hyp_12796 hnl (mul_nonneg (Nat.cast_nonneg _) h_ne_zero_hyp_608) val_fld_2864.le
      calc Real.sqrt (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) * sc.n * Real.log ((P : ℕ) : ℝ))
          ≤ Real.sqrt (sc.T * sc.T) := Real.sqrt_le_sqrt (by rw [mul_assoc]; exact key)
        _ = sc.T := Real.sqrt_mul_self val_fld_2864.le
  obtain ⟨h_coeff_eq_hyp_48, h_step_hyp_27450⟩ := core_arithmetic_le_lem_6046 hT h_le_hyp_12796
  obtain ⟨he1, hfin⟩ := core_arithmetic_le_lem_896 hT (Nat.cast_nonneg _) h_le_hyp_12796 h_step_hyp_23530 h_eq_hyp_6572
  obtain ⟨z, h_step_hyp_51068, h_step_hyp_41922, h_step_hyp_12788, -, hzy⟩ := w.core_arithmetic_prop_of_zmod_lem_56 (ζ := sc.T) hb hy1 h_eq_hyp_1724 hIn
    (lt_of_le_of_lt h_coeff_eq_hyp_48 h_step_hyp_27450) h_step_hyp_4898 (fun P hP E hE => h_step_hyp_16176 P hP E (by convert hE)) (le_trans h_le_hyp_2972 h_step_hyp_18100) hT val_fld_2864.le le_rfl (by positivity)
    (by rw [h_eq_hyp_7952]; exact mul_le_of_le_one_right h_le_hyp_13260 he1)
  refine ⟨z, h_step_hyp_51068, h_step_hyp_41922, ?_, ?_⟩
  · refine h_step_hyp_12788.trans (hy1.ht.trans ?_)
    rw [h_eq_hyp_7952]
    refine le_trans (ArtinGaloisNs3206.log_le_lem_996 hT h_le_hyp_2972 h_card_le_hyp_242 h_le_hyp_12796 h_step_hyp_40126 h_lt_hyp_1864 h_le_hyp_13260 h_eq_hyp_6572) ?_
    exact pow_le_pow_right₀ h_le_hyp_5008 (by omega)
  ·
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono _ h_eq_hyp_1724 h_coeff_eq_hyp_48 (fun P hP hQ E hE => ?_)
    have h_exp_le_hyp_114 := hmono P _ _ (ArtinGaloisNs3206.zmod_eq_of_prime_lem_98 MatrixLinearNs2022 P sc.n v E hE h_step_hyp_55576) hsum
    have hd := hQ _ h_exp_le_hyp_114
    change dist _ (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P sc.n MatrixLinearNs2022.b _) ≤ _ at hd
    rw [ArtinGaloisNs3206.artin_galois_eq_of_prime_zmod_lem_42 MatrixLinearNs2022 P (h_step_hyp_8564 P hP) E (by convert hE.1), h_eq_hyp_7952] at hd
    have hz' := hzy
    rw [h_eq_hyp_7952] at hz'
    calc dist (w.zmodZmodDef P z) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P sc.n MatrixLinearNs2022.b
          (zmodZmodDef_24 E (none, MatrixLinearNs2022.τ) (some (.inr MatrixLinearNs2022.j), MatrixLinearNs2022.τ) (v : ZMod ((P : ℕ) ^ sc.n))))
        ≤ dist (w.zmodZmodDef P z) (w.zmodZmodDef P (MatrixLinearNs2022.MatrixLinearNs298.toNNReal • y)) + dist (w.zmodZmodDef P (MatrixLinearNs2022.MatrixLinearNs298.toNNReal • y))
          (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P sc.n MatrixLinearNs2022.b
            (zmodZmodDef_24 E (none, MatrixLinearNs2022.τ) (some (.inr MatrixLinearNs2022.j), MatrixLinearNs2022.τ) (v : ZMod ((P : ℕ) ^ sc.n)))) :=
          dist_triangle _ _ _
      _ ≤ dist z (MatrixLinearNs2022.MatrixLinearNs298.toNNReal • y) +
          MatrixLinearNs2022.MatrixLinearNs298 * (41 * (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) * (sc.T ^ 200)⁻¹ +
            (sc.T ^ 200)⁻¹) := add_le_add (w.prime_le_lem_62 P z _) hd
      _ ≤ g.β * (sc.T ^ 190)⁻¹ := by linarith

end AnalyticZeroFree.Field.Quantitative
