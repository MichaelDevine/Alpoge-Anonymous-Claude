module

public import Proofs.TensorLiouville.TensorLiouvilleNs136TendstoEventually2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs136
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {I : Finset matrixDef_658} {E : Finset ℝ} {s : WittSubspaceNs1120 matrixDef_658 ρ κ}

theorem CoreArithmeticNs54.abs_sum_le_lem_56 [Nonempty ρ] {φ : CoreArithmeticNs1488 (CombinatoricsGraphStruct42 E)} {j n : ℕ} {L K : ℝ} {τ : CombinatoricsGraphStruct42 E → κ ⊕ ρ → ℕ}
    (h : CoreArithmeticNs54 φ s I j L n τ) (hL : 1 ≤ L) (hK : -K ≤ combinatoricsGraphDef_650 φ s I j L) :
    -(|K| + ∑ i, |s.β i| + 1) ≤ tensorLiouvilleDef_138 φ s I j L n τ := by
  obtain ⟨π, hπ⟩ := tensor_liouville_exists_lem_12 h.ne
  have h1 := (hπ.tensor_liouville_prop_lem_218 h.pos h.ne).abs_sum_le_lem_152 s.β
  simp only [hπ.sum_eq_lem_2312] at h1
  have hb : (1 : ℝ) ≤ Fintype.card ρ := by exact_mod_cast Fintype.card_pos
  have h2 : 1 / L ≤ 1 := (div_le_one (by linarith)).2 hL
  have h3 : Fintype.card ρ * -|K| ≤
      Fintype.card ρ * (tensorLiouvilleDef_138 φ s I j L n τ + ∑ i, coreArithmeticDef_958 τ i / n * s.β i + 1 / L) := by
    nlinarith [h.top, le_abs_self K, abs_nonneg K]
  linarith [le_of_mul_le_mul_left h3 (by linarith)]

theorem log_card_ne_zero_lem_2 (hs : s.CoreArithmeticModelNs (Local2 I E)) : ∃ K : ℝ, ∀ (F : Flat) (j n : ℕ) (L : ℝ) τ (π : ρ → κ → ℕ),
    #I ≤ j → 1 ≤ L → 0 < n → coreArithmeticDef_476 s I E j n τ ≠ 0 → TensorLiouvilleNs72 s.v τ π →
    tensorLiouvilleDef_138 (coreArithmeticDef_2422 F.toLogPlacedTensorCost (absDef_260 E j L)) s I j L n τ ≤
      K - L * (Real.log (Fintype.card ρ) - IsMatrixSumLePred (sumDef_184 π n)) := by
  classical
  obtain ⟨K, hK⟩ := sum_ne_zero_lem_14 hs
  refine ⟨K, fun F j n L τ π hj hL hn h0 hπ => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [tensorLiouvilleDef_138, hπ.sum_eq_lem_2142, sub_le_iff_le_add, div_le_iff₀' hn', core_arithmetic_eq_lem_6898]
  linarith [hK F j n L τ hj hL hn h0]

theorem log_prime_le_of_coprime_lem [Nonempty ρ] (F : Flat) (hs : s.CoreArithmeticModelNs (Local2 I E)) (Φ : ℕ × ℕ → CoreArithmeticNs1488 (CombinatoricsGraphStruct42 E))
    (hΦ : ∀ p {X : CombinatoricsGraphStruct42 E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), Integral T → T ≠ 0 →
      (Φ p).val T ≤ F.val (core_arithmetic_eq_lem_4396 T (absDef_260 E p.2 p.1)))
    (J : MatrixStruct66 matrixDef_658)
    (matrix_eq_zero_lem_168 : ∀ β, Tendsto (fun p => combinatoricsGraphDef_650 (Φ p) (s.convexMeasureDef_232 β) I p.2 p.1) tensorLiouvilleDef_106 (𝓝 (J (s.convexMeasureDef_232 β))))
    {n : ℕ × ℕ → ℕ} {τ : ℕ × ℕ → CombinatoricsGraphStruct42 E → κ ⊕ ρ → ℕ} {π : ℕ × ℕ → ρ → κ → ℕ}
    (h : ∀ᶠ p in tensorLiouvilleDef_106, CoreArithmeticNs54 (Φ p) s I p.2 p.1 (n p) (τ p) ∧ TensorLiouvilleNs72 s.v (τ p) (π p)) :
    ∃ w : Matrix ρ κ ℝ, MatrixStruct68 s.v (fun i => ∑ r, w r i) w ∧ IsSumLePred8 J s (fun i => ∑ r, w r i) ∧
      Tendsto (fun p => Fintype.card ρ * (matrixDef_120 s.v (sumDef_184 (π p) (n p)) - IsMatrixSumLePred (sumDef_184 (π p) (n p)))) tensorLiouvilleDef_106
        (𝓝 (matrixDef_120 s.v w)) := by
  obtain ⟨K, hK⟩ := log_card_ne_zero_lem_2 hs
  have hJs : Tendsto (fun p => combinatoricsGraphDef_650 (Φ p) s I p.2 p.1) tensorLiouvilleDef_106 (𝓝 (J s)) := matrix_eq_zero_lem_168 s.β
  obtain ⟨w, hw, hcol, h_tendsto_hyp_12⟩ := matrix_tendsto_eq_of_log_lem (v := s.v) tensorLiouvilleDef_106 (π := fun p => sumDef_184 (π p) (n p))
    (tendsto_le_lem_50.mono_left tendsto_le_lem_60) (K := K + (|1 - J s| + ∑ i, |s.β i| + 1)) (by
      filter_upwards [h, tendsto_le_lem_60 (tendsto_eventually_lem_2 (I := I)),
        hJs.eventually (lt_mem_nhds (sub_one_lt (J s)))] with p ⟨ht, hπ⟩ ⟨hL, hj⟩ polynomial_rings_le_of_mvpoly_poly_lem_152
      refine ⟨hπ.tensor_liouville_prop_lem_218 ht.pos ht.ne, ?_⟩
      have h1 := ht.abs_sum_le_lem_56 (K := 1 - J s) (by linarith) (by linarith)
      have h2 := hK F p.2 (n p) p.1 (τ p) (π p) hj (by linarith) ht.pos ht.ne hπ
      have h3 : tensorLiouvilleDef_138 (Φ p) s I p.2 p.1 (n p) (τ p) ≤
          tensorLiouvilleDef_138 (coreArithmeticDef_2422 F.toLogPlacedTensorCost (absDef_260 E p.2 p.1)) s I p.2 p.1 (n p) (τ p) := by
        classical
        have := hΦ p _ (tensor_liouville_prop_lem_162 _ (sum_ne_zero_lem_26 s p.2) (n p) (τ p)) ht.ne
        simp only [tensorLiouvilleDef_138, core_arithmetic_eq_lem_6898]
        gcongr
      linarith)
  refine ⟨w, hw, fun β => ?_, h_tendsto_hyp_12⟩
  have hlim := (hJs.add (tendsto_finsetSum univ fun i _ => (hcol i).mul_const (β i - s.β i))).sub
    ((tendsto_eq_lem_248 1).const_mul (Fintype.card ρ : ℝ))
  rw [mul_zero, sub_zero] at hlim
  refine le_of_tendsto_of_tendsto hlim (matrix_eq_zero_lem_168 β) ?_
  filter_upwards [h] with p ⟨ht, hπ⟩
  have h1 := card_sum_le_lem_98 (Φ p) s p.1 ht.pos ht.ne β
  have h2 := ht.top
  simp only [hπ.sum_eq_lem_2312, mul_assoc, ← mul_sum, mul_sub, sum_sub_distrib]
  linarith

theorem prime_exists_lem_44 [Nonempty ρ] (C : MinimalFlatLiouvilleBundle) (hs : s.CoreArithmeticModelNs (Local2 I E)) (K₀ : ℝ) :
    ∃ K : ℝ, ∀ (j : ℕ) (L : ℝ), #I ≤ j → 2 ≤ L → -K₀ ≤ combinatoricsGraphDef_650 (coreArithmeticDef_2422 C.F.toLogPlacedTensorCost (absDef_260 E j L)) s I j L →
      ∃ n τ π, CoreArithmeticNs54 (coreArithmeticDef_2422 C.F.toLogPlacedTensorCost (absDef_260 E j L)) s I j L n τ ∧ TensorLiouvilleNs72 s.v τ π ∧
        ∀ (P : Finset ℕ) (ψ : ℕ → CoreArithmeticNs1488 (CombinatoricsGraphStruct42 E)), (∀ ℓ ∈ P, ℓ.Prime) →
          (∀ ℓ ∈ P, ∀ T : (CombinatoricsGraphStruct42 E → Fin n → AbsStruct24 ρ κ I j) → ℚ,
            (ψ ℓ).val T = IsAbsExistsPred324 C.F.toLogPlacedTensorCost ℓ (Flat.PolynomialRingsNs1990 (absDef_260 E j L)) T (absDef_260 E j L)) →
          ∑ ℓ ∈ P, Real.log ℓ * (combinatoricsGraphDef_650 (coreArithmeticDef_2422 C.F.toLogPlacedTensorCost (absDef_260 E j L)) s I j L - combinatoricsGraphDef_650 (ψ ℓ) s I j L) ≤
            Fintype.card ρ * (matrixDef_120 s.v (sumDef_184 π n) - IsMatrixSumLePred (sumDef_184 π n)) +
              Fintype.card ρ * (K + ∑ ℓ ∈ P, Real.log ℓ) / L := by
  classical
  obtain ⟨K, hK⟩ := tensor_liouville_prop_of_log_card_lem C hs
  set D := |K₀| + ∑ i, |s.β i| + 1 with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨1 + K * (D + 1), fun j L hj hL polynomial_rings_le_of_mvpoly_poly_lem_152 => ?_⟩
  have h_le_hyp_4022 : 0 < L := by linarith
  obtain ⟨n, τ, ht, diff_on_diff_exists_lem_8⟩ := log_exists_lem_48 (coreArithmeticDef_2422 C.F.toLogPlacedTensorCost (absDef_260 E j L)) hs hj h_le_hyp_4022 K
  have hn : (0 : ℝ) < n := by exact_mod_cast ht.pos
  have core_arithmetic_le_lem_6836 := ht.abs_sum_le_lem_56 (by linarith) polynomial_rings_le_of_mvpoly_poly_lem_152
  rw [tensorLiouvilleDef_138, le_sub_iff_add_le, le_div_iff₀' hn, core_arithmetic_eq_lem_6898] at core_arithmetic_le_lem_6836
  obtain ⟨π, h1, h2, h3, h_step_hyp_50860⟩ := hK j n L (n * D) τ hj hL ht.pos (by positivity) ht.ne (by linarith)
  have hπ : TensorLiouvilleNs72 s.v τ π := ⟨h1, h2, h3⟩
  refine ⟨n, τ, π, ht, hπ, fun P ψ hP hψ => ?_⟩
  set x := coreArithmeticDef_476 s I E j n τ
  have matrix_linear_le_lem_796 (ℓ : ℕ) (hℓ : ℓ ∈ P) :
      combinatoricsGraphDef_650 (coreArithmeticDef_2422 C.F.toLogPlacedTensorCost (absDef_260 E j L)) s I j L - combinatoricsGraphDef_650 (ψ ℓ) s I j L ≤ Fintype.card ρ *
        ((C.F.val (core_arithmetic_eq_lem_4396 x (absDef_260 E j L)) -
          IsAbsExistsPred324 C.F.toLogPlacedTensorCost ℓ (Flat.PolynomialRingsNs1990 (absDef_260 E j L)) x (absDef_260 E j L)) / n + 1 / L) := by
    have a1 := ht.top
    have a2 : _ ≤ combinatoricsGraphDef_650 (ψ ℓ) s I j L := card_sum_le_lem_98 (ψ ℓ) s L ht.pos ht.ne s.β
    simp only [tensorLiouvilleDef_138, core_arithmetic_eq_lem_6898, hψ ℓ hℓ, sub_div] at a1 a2 ⊢
    linarith
  have hsum := (div_le_iff₀' hn).2 ((h_step_hyp_50860 P hP).trans (le_of_le_of_eq (add_le_add_left (add_le_add_right diff_on_diff_exists_lem_8 _) _)
    (c := n * (matrixDef_120 s.v (sumDef_184 π n) - IsMatrixSumLePred (sumDef_184 π n) + (1 + K * (D + 1)) / L)) (by
      rw [hπ.sum_eq_lem_2142]
      simp only [matrixDef_120, sumDef_184]
      ring)))
  refine (sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_left (matrix_linear_le_lem_796 ℓ hℓ) (Real.log_natCast_nonneg ℓ)).trans ?_
  simp only [mul_left_comm _ (Fintype.card ρ : ℝ), ← mul_sum, mul_add (Real.log _), sum_add_distrib, ← mul_div_assoc,
    ← sum_div, mul_one]
  rw [mul_div_assoc, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [add_div _ (∑ ℓ ∈ P, _)]
  linarith

end PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs136
