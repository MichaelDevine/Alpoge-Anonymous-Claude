module

public import Proofs.TensorLiouville.TensorLiouvilleNs136TendstoEventually2Part2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs136
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {I : Finset matrixDef_658} {E : Finset ℝ}
  {s : WittSubspaceNs1120 matrixDef_658 ρ κ}

theorem CoreArithmeticNs54.abs_sum_le_lem_56 [Nonempty ρ] {φ : CoreArithmeticNs1488 (CombinatoricsGraphStruct42 E)} {j n : ℕ} {L K : ℝ}
    {τ : CombinatoricsGraphStruct42 E → κ ⊕ ρ → ℕ}
    (h : CoreArithmeticNs54 φ s I j L n τ) (hL : 1 ≤ L) (hK : -K ≤ combinatoricsGraphDef_650 φ s I j L) :
    -(|K| + ∑ i, |s.β i| + 1) ≤ tensorLiouvilleDef_138 φ s I j L n τ := by
  obtain ⟨π, hπ⟩ := tensor_liouville_exists_lem_12 h.ne
  have hβ := (hπ.tensor_liouville_prop_lem_218 h.pos h.ne).abs_sum_le_lem_152 s.β
  simp only [hπ.sum_eq_lem_2312] at hβ
  have hc : (1 : ℝ) ≤ Fintype.card ρ := Nat.one_le_cast.2 Fintype.card_pos
  have h1 : 1 / L ≤ 1 := (div_le_one (by linarith)).2 hL
  have hA : -|K| ≤ tensorLiouvilleDef_138 φ s I j L n τ + ∑ i, coreArithmeticDef_958 τ i / n * s.β i + 1 / L := by
    nlinarith [h.top, mul_nonneg (sub_nonneg.2 hc) (abs_nonneg K), le_abs_self K]
  linarith

theorem log_card_ne_zero_lem_2 (hs : s.CoreArithmeticModelNs (Local2 I E)) :
    ∃ K : ℝ, ∀ (F : Flat) (j n : ℕ) (L : ℝ) τ (π : ρ → κ → ℕ),
    #I ≤ j → 1 ≤ L → 0 < n → coreArithmeticDef_476 s I E j n τ ≠ 0 → TensorLiouvilleNs72 s.v τ π →
    tensorLiouvilleDef_138 (coreArithmeticDef_2422 F.toLogPlacedTensorCost (absDef_260 E j L)) s I j L n τ ≤
      K - L * (Real.log (Fintype.card ρ) - IsMatrixSumLePred (sumDef_184 π n)) := by
  classical
  obtain ⟨K, hK⟩ := sum_ne_zero_lem_14 hs
  refine ⟨K, fun F j n L τ π hj hL hn h hπ => ?_⟩
  rw [tensorLiouvilleDef_138, core_arithmetic_eq_lem_6898, hπ.sum_eq_lem_2142, sub_le_iff_le_add, div_le_iff₀ (Nat.cast_pos.2 hn)]
  linarith [hK F j n L τ hj hL hn h]

theorem log_prime_le_of_coprime_lem [Nonempty ρ] (F : Flat) (hs : s.CoreArithmeticModelNs (Local2 I E))
    (Φ : ℕ × ℕ → CoreArithmeticNs1488 (CombinatoricsGraphStruct42 E))
    (hΦ : ∀ p {X : CombinatoricsGraphStruct42 E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), Integral T → T ≠ 0 →
      (Φ p).val T ≤ F.val (core_arithmetic_eq_lem_4396 T (absDef_260 E p.2 p.1)))
    (J : MatrixStruct66 matrixDef_658)
    (matrix_eq_zero_lem_168 : ∀ β, Tendsto (fun p => combinatoricsGraphDef_650 (Φ p) (s.convexMeasureDef_232 β) I p.2 p.1) tensorLiouvilleDef_106 (𝓝 (J (s.convexMeasureDef_232 β))))
    {n : ℕ × ℕ → ℕ} {τ : ℕ × ℕ → CombinatoricsGraphStruct42 E → κ ⊕ ρ → ℕ} {π : ℕ × ℕ → ρ → κ → ℕ}
    (h : ∀ᶠ p in tensorLiouvilleDef_106, CoreArithmeticNs54 (Φ p) s I p.2 p.1 (n p) (τ p) ∧ TensorLiouvilleNs72 s.v (τ p) (π p)) :
    ∃ w : Matrix ρ κ ℝ, MatrixStruct68 s.v (fun i => ∑ r, w r i) w ∧ IsSumLePred8 J s (fun i => ∑ r, w r i) ∧
      Tendsto (fun p => Fintype.card ρ * (matrixDef_120 s.v (sumDef_184 (π p) (n p)) -
        IsMatrixSumLePred (sumDef_184 (π p) (n p)))) tensorLiouvilleDef_106
        (𝓝 (matrixDef_120 s.v w)) := by
  classical
  obtain ⟨K, hK⟩ := log_card_ne_zero_lem_2 hs
  have hs0 : Tendsto (fun p => combinatoricsGraphDef_650 (Φ p) s I p.2 p.1) tensorLiouvilleDef_106 (𝓝 (J s)) := matrix_eq_zero_lem_168 s.β
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ p in tensorLiouvilleDef_106, TensorLiouvilleNs58 s.v (sumDef_184 (π p) (n p)) ∧ (p.1 : ℝ) *
      (Real.log (Fintype.card ρ) - IsMatrixSumLePred (sumDef_184 (π p) (n p))) ≤
        K + |1 - J s| + ∑ i, |s.β i| + 1 := by
    filter_upwards [h, tendsto_le_lem_60 (tendsto_eventually_lem_2 (I := I)),
      hs0.eventually (lt_mem_nhds (sub_one_lt _))]
      with p ⟨ht, hπ⟩ ⟨hL, hj⟩ h_step_hyp_17242
    have h1 := ht.abs_sum_le_lem_56 (K := |1 - J s|) (by linarith) (by linarith [le_abs_self (1 - J s)])
    rw [abs_abs] at h1
    exact ⟨hπ.tensor_liouville_prop_lem_218 ht.pos ht.ne, by linarith [h1.trans (le_trans (by
                            unfold tensorLiouvilleDef_138; gcongr; exact hΦ p _ (tensor_liouville_prop_lem_162 _ (sum_ne_zero_lem_26 s p.2) _ _) ht.ne)
                            (hK F p.2 (n p) p.1 (τ p) (π p) hj (by linarith) ht.pos ht.ne hπ))]⟩
  obtain ⟨w, hw, hcol, h_tendsto_hyp_12⟩ := matrix_tendsto_eq_of_log_lem tensorLiouvilleDef_106 (tendsto_le_lem_50.mono_left tendsto_le_lem_60) matrix_linear_eq_of_mvpoly_poly_lem_12
  refine ⟨w, hw, fun β => ?_, h_tendsto_hyp_12⟩
  have hlim := (hs0.add (tendsto_finsetSum univ fun i _ => (hcol i).mul_const (β i - s.β i))).sub
    (tendsto_eq_lem_248 (Fintype.card ρ))
  rw [sub_zero] at hlim
  refine le_of_tendsto_of_tendsto hlim (matrix_eq_zero_lem_168 β) ?_
  filter_upwards [h] with p ⟨ht, hπ⟩
  simp only [hπ.sum_eq_lem_2312, mul_sub, sum_sub_distrib, mul_assoc, ← mul_sum]
  linarith [card_sum_le_lem_98 (Φ p) s p.1 ht.pos ht.ne β, ht.top, mul_one_div (Fintype.card ρ : ℝ) p.1]

theorem prime_exists_lem_44 [Nonempty ρ] (C : MinimalFlatLiouvilleBundle) (hs : s.CoreArithmeticModelNs (Local2 I E)) (K₀ : ℝ) :
    ∃ K : ℝ, ∀ (j : ℕ) (L : ℝ), #I ≤ j → 2 ≤ L →
      -K₀ ≤ combinatoricsGraphDef_650 (coreArithmeticDef_2422 C.F.toLogPlacedTensorCost (absDef_260 E j L)) s I j L →
      ∃ n τ π, CoreArithmeticNs54 (coreArithmeticDef_2422 C.F.toLogPlacedTensorCost (absDef_260 E j L)) s I j L n τ ∧ TensorLiouvilleNs72 s.v τ π ∧
        ∀ (P : Finset ℕ) (ψ : ℕ → CoreArithmeticNs1488 (CombinatoricsGraphStruct42 E)), (∀ ℓ ∈ P, ℓ.Prime) →
          (∀ ℓ ∈ P, ∀ T : (CombinatoricsGraphStruct42 E → Fin n → AbsStruct24 ρ κ I j) → ℚ,
            (ψ ℓ).val T = IsAbsExistsPred324 C.F.toLogPlacedTensorCost ℓ (Flat.PolynomialRingsNs1990 (absDef_260 E j L)) T (absDef_260 E j L)) →
          ∑ ℓ ∈ P, Real.log ℓ * (combinatoricsGraphDef_650 (coreArithmeticDef_2422 C.F.toLogPlacedTensorCost (absDef_260 E j L)) s I j L -
            combinatoricsGraphDef_650 (ψ ℓ) s I j L) ≤
            Fintype.card ρ * (matrixDef_120 s.v (sumDef_184 π n) - IsMatrixSumLePred (sumDef_184 π n)) +
              Fintype.card ρ * (K + ∑ ℓ ∈ P, Real.log ℓ) / L := by
  classical
  obtain ⟨K, hK⟩ := tensor_liouville_prop_of_log_card_lem C hs
  refine ⟨1 + K * (|K₀| + ∑ i, |s.β i| + 2), fun j L hj hL h0 => ?_⟩
  obtain ⟨n, τ, ht, diff_on_diff_exists_lem_8⟩ := log_exists_lem_48 (L := L) (coreArithmeticDef_2422 C.F.toLogPlacedTensorCost (absDef_260 E j L)) hs hj
    (by linarith) K
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 ht.pos
  have hD := ht.abs_sum_le_lem_56 (by linarith) h0
  rw [tensorLiouvilleDef_138, core_arithmetic_eq_lem_6898, le_sub_iff_add_le, le_div_iff₀ hn] at hD
  obtain ⟨π, hsupp, artin_galois_le_lem_3434, hcol, hd⟩ := hK j n L (n * (|K₀| + ∑ i, |s.β i| + 1)) τ hj hL ht.pos
    (by positivity) ht.ne (by linarith)
  have hπ : TensorLiouvilleNs72 s.v τ π := ⟨hsupp, artin_galois_le_lem_3434, hcol⟩
  refine ⟨n, τ, π, ht, hπ, fun P ψ hP hψ => ?_⟩
  specialize hd P hP
  rw [← hπ.sum_eq_lem_2142] at hd
  change _ ≤ n * (matrixDef_120 s.v (sumDef_184 π n) - IsMatrixSumLePred (sumDef_184 π n)) + _ + _ at hd
  have hper : ∀ ℓ ∈ P, Real.log ℓ * (combinatoricsGraphDef_650 (coreArithmeticDef_2422 C.F.toLogPlacedTensorCost (absDef_260 E j L)) s I j L -
      combinatoricsGraphDef_650 (ψ ℓ) s I j L) ≤
      Fintype.card ρ / n * (Real.log ℓ * (C.F.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_476 s I E j n τ) (absDef_260 E j L)) -
        IsAbsExistsPred324 C.F.toLogPlacedTensorCost ℓ (Flat.PolynomialRingsNs1990 (absDef_260 E j L)) (coreArithmeticDef_476 s I E j n τ) (absDef_260 E j L))) +
        Fintype.card ρ / L * Real.log ℓ := by
    intro ℓ hℓ
    have h1 : _ ≤ combinatoricsGraphDef_650 (ψ ℓ) s I j L := card_sum_le_lem_98 (ψ ℓ) s L ht.pos ht.ne s.β
    calc _ ≤ Real.log ℓ * (Fintype.card ρ *
          (tensorLiouvilleDef_138 (coreArithmeticDef_2422 C.F.toLogPlacedTensorCost (absDef_260 E j L)) s I j L n τ -
          tensorLiouvilleDef_138 (ψ ℓ) s I j L n τ + 1 / L)) :=
          mul_le_mul_of_nonneg_left (by linarith [ht.top]) (Real.log_natCast_nonneg ℓ)
      _ = _ := by simp only [tensorLiouvilleDef_138, core_arithmetic_eq_lem_6898, hψ ℓ hℓ]; ring
  have hsum := sum_le_sum hper
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
  calc _ ≤ _ := hsum
    _ ≤ Fintype.card ρ / n * (n * (matrixDef_120 s.v (sumDef_184 π n) - IsMatrixSumLePred (sumDef_184 π n)) + n / L +
          K * (n * (|K₀| + ∑ i, |s.β i| + 1) + n) / L) +
          Fintype.card ρ / L * ∑ ℓ ∈ P, Real.log ℓ := by
      gcongr; linarith
    _ = _ := by field_simp; ring

end PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs136
