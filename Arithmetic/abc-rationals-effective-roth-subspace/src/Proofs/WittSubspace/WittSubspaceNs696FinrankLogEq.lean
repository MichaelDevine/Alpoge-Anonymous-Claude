import Proofs.WittSubspace.WittSubspaceNs696InfPlaceFinPart3
import Proofs.WittSubspace.WittSubspaceNs696LogEqFin
import Proofs.WittSubspace.WittSubspaceNs696FinPlaceLe
import Proofs.WittSubspace.WittSubspaceNs696IdealNormIdealPart2
import Proofs.MatrixLinear.WittSubspaceNs696ProdEq98
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

private theorem finrank_log_eq_of_inf_place_fin_place_lem {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (h_eq_hyp_2504 : InfinitePlace K → Fin n → Fin R) (IsArtinGaloisExistsPred252 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hx : x ≠ 0) (hI : ∀ w i, L (h_eq_hyp_2504 w i) ⬝ᵥ x ≠ 0) (hT : ∀ v ∈ T, ∀ i, L (IsArtinGaloisExistsPred252 v i) ⬝ᵥ x ≠ 0) :
    infPlaceFinPlaceDef L T h_eq_hyp_2504 IsArtinGaloisExistsPred252 x = -Real.log (lhs L T h_eq_hyp_2504 IsArtinGaloisExistsPred252 x) / (Module.finrank ℚ K : ℝ) := by
  rw [inf_place_log_mem_of_fin_place_lem L T h_eq_hyp_2504 IsArtinGaloisExistsPred252 hx hI hT]
  unfold infPlaceFinPlaceDef
  congr 1
  have e1 : ∀ w : InfinitePlace K, ∑ i : Fin n, (w.mult : ℝ) * Real.log (infiniteNorm w x / w (L (h_eq_hyp_2504 w i)
      ⬝ᵥ x)) =
      -((w.mult : ℝ) * ∑ i, (Real.log (w (L (h_eq_hyp_2504 w i) ⬝ᵥ x)) - Real.log (infiniteNorm w x))) := by
    intro w
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_div (witt_subspace_lt_of_inf_place_lem w hx).ne' (InfinitePlace.pos_iff.mpr (hI w i)).ne']
    ring
  have e2 : ∀ v ∈ T, ∑ i : Fin n, Real.log (finiteNorm v x / v (L (IsArtinGaloisExistsPred252 v i) ⬝ᵥ x)) =
      -∑ i, (Real.log (v (L (IsArtinGaloisExistsPred252 v i) ⬝ᵥ x)) - Real.log (finiteNorm v x)) := by
    intro v core_arithmetic_eq_lem_15176
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_div (witt_subspace_lt_of_fin_place_lem_8 v hx).ne' (FinitePlace.pos_iff.mpr (hT v core_arithmetic_eq_lem_15176 i)).ne']
    ring
  rw [Finset.sum_congr rfl fun w _ => e1 w, Finset.sum_congr rfl e2, Finset.sum_neg_distrib,
    Finset.sum_neg_distrib]
  ring

set_option maxHeartbeats 800000 in
theorem witt_subspace_prop_of_finrank_log_lem (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ)
    (h_step_hyp_44312 : ℕ → ℕ) (hMin : IsInfPlaceFinPlaceExistsPred) (hMk : IsInfPlaceFinPlaceFinrankLePred14 C₃) (h_step_hyp_57458 : IsInfPlaceFinPlaceFinrankLePred C₇)
    (hSP : IsInfPlaceFinPlaceDiscrExistsPred4 h_step_hyp_44312) (h_le_hyp_930 : IsInfPlaceFinPlaceFinrankLePred10 G) {R d t : ℕ} (hn : 2 ≤ n)
    (hd : Module.finrank ℚ K = d) (L : Fin R → Fin n → K) (m : Fin R → ℕ) (hm : ∀ r, 0 < m r)
    (hInt : IsExpLePred6 (fun r j => (m r : K) * L r j) (Cₛ n R d * (1 + listHeight L)))
    (h_log_le_hyp_546 : ∀ r, Real.log (m r) ≤ Cₛ n R d * (1 + listHeight L)) (T : Finset (FinitePlace K))
    (h_eq_hyp_2504 : InfinitePlace K → Fin n → Fin R) (IsArtinGaloisExistsPred252 : FinitePlace K → Fin n → Fin R)
    (hF : Frames2 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252) {x : Fin n → K} (hx : x ≠ 0)
    (hA : (kappa38 G C₃ C₇ Cₛ h_step_hyp_44312 n R d t : ℝ) * infPlaceFinPlaceDiscrDef L < affineHeight x) :
    (∃ r, L r ≠ 0 ∧ L r ⬝ᵥ x = 0) ∨ (∃ U : Submodule K (Fin n → K), IsRigid L U ∧ x ∈ U) ∨
      infPlaceFinPlaceDef L T h_eq_hyp_2504 IsArtinGaloisExistsPred252 x ≤ ((n : ℝ) + 1 / ((t : ℝ) + 1)) * affineHeight x +
        (n.choose 2 : ℝ) * (Real.log (finPlaceIdealNormIdealDef_4 T) / (Module.finrank ℚ K : ℝ)) := by
  obtain ⟨hHs, h_le_hyp_1048, core_arithmetic_eq_lem_21646, -, -, -, h_step_hyp_15914, h_step_hyp_2850⟩ := log_height_eq_lem_8
  by_cases hD0 : (∃ w i, L (h_eq_hyp_2504 w i) ⬝ᵥ x = 0) ∨ ∃ v ∈ T, ∃ i, L (IsArtinGaloisExistsPred252 v i) ⬝ᵥ x = 0
  · left
    rcases hD0 with ⟨w, i, h0⟩ | ⟨v, core_arithmetic_eq_lem_15176, i, h0⟩
    · exact ⟨h_eq_hyp_2504 w i, (hF.1 w).ne_zero i, h0⟩
    · exact ⟨IsArtinGaloisExistsPred252 v i, (hF.2 v core_arithmetic_eq_lem_15176).ne_zero i, h0⟩
  right
  push_neg at hD0
  obtain ⟨hI, hT⟩ := hD0
  have core_arithmetic_le_lem_1142 : 0 < n := by omega
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hR : 0 < R := Fin.pos (h_eq_hyp_2504 w₀ ⟨0, core_arithmetic_le_lem_1142⟩)
  have h_lt_hyp_842 : 0 < d := by
    rw [← hd]
    exact Module.finrank_pos
  obtain ⟨hD, h_step_hyp_44056, h_le_hyp_4022, -⟩ := h_step_hyp_15914 K n R L T
  obtain ⟨h_sum_mem_hyp_86, finrank_card_exists_lem_2⟩ := core_arithmetic_eq_lem_21646 K n x hx
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast h_lt_hyp_842
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast core_arithmetic_le_lem_1142
  have h_eq_hyp_1778 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = infPlaceFinPlaceDiscrDef L := ⟨_, rfl⟩
  have h_mem_hyp_2294 : H = 1 + listHeight L + Real.log |(discr K : ℝ)| := by
    rw [hH]
    rfl
  have h_step_hyp_32114 : 1 ≤ H := by
    rw [h_mem_hyp_2294]
    linarith
  rw [← hH] at hA
  obtain ⟨h₁, hh₁⟩ : ∃ h₁ : ℝ, h₁ = (Cₛ n R d : ℝ) * (1 + listHeight L) := ⟨_, rfl⟩
  obtain ⟨L', hL'⟩ : ∃ L' : Fin R → Fin n → K, L' = fun r => (m r : K) • L r := ⟨_, rfl⟩
  have h_step_hyp_11864 : ∀ r j, L' r j = (m r : K) * L r j := fun r j => by rw [hL']; rfl
  have h_step_hyp_55758 : IsExpLePred6 L' h₁ := by
    intro r j
    rw [h_step_hyp_11864, hh₁]
    exact hInt r j
  have h_le_hyp_14738 : 0 ≤ h₁ := by
    rw [hh₁]
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have h_le_hyp_8528 : h₁ ≤ (Cₛ n R d : ℝ) * H := by
    rw [hh₁]
    exact mul_le_mul_of_nonneg_left (by rw [h_mem_hyp_2294]; linarith) (Nat.cast_nonneg _)
  have h_log_hyp_350 : ∀ r, Real.log (m r) ≤ h₁ := fun r => by
    rw [hh₁]
    exact h_log_le_hyp_546 r
  have h_nat_deg_hyp_70 : ∀ r, (m r : K) ≠ 0 := fun r => by exact_mod_cast (hm r).ne'
  have h_step_hyp_39358 : ∀ g : Fin n → Fin R, LinearIndependent K (fun i => L (g i)) →
      LinearIndependent K (fun i => L' (g i)) := by
    intro g hg
    have h2 := hg.units_smul fun i => Units.mk0 (m (g i) : K) (h_nat_deg_hyp_70 _)
    convert h2 using 1
    funext i
    rw [hL']
    simp [Pi.smul_apply', Units.smul_def]
  have hF' : Frames2 L' T h_eq_hyp_2504 IsArtinGaloisExistsPred252 := ⟨fun w => h_step_hyp_39358 _ (hF.1 w), fun v core_arithmetic_eq_lem_15176 => h_step_hyp_39358 _ (hF.2 v core_arithmetic_eq_lem_15176)⟩
  obtain ⟨μ, hμ, h_step_hyp_31552, h_step_hyp_60608, hμf⟩ := hSP n d K hd x hx
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (h_step_hyp_44312 d : ℝ) * (1 + Real.log |(discr K : ℝ)|) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have h_step_hyp_61516 : c ≤ (h_step_hyp_44312 d : ℝ) * H := by
    rw [hc]
    exact mul_le_mul_of_nonneg_left (by rw [h_mem_hyp_2294]; linarith) (Nat.cast_nonneg _)
  obtain ⟨x', hx'⟩ : ∃ x' : Fin n → K, x' = μ • x := ⟨_, rfl⟩
  rw [← hx', ← hc] at h_step_hyp_60608
  rw [← hx', ← hc] at hμf
  have h_log_height_le_hyp_4 : x' ≠ 0 := by
    rw [hx']
    exact smul_ne_zero hμ hx
  have h_ne_zero_hyp_1654 : ∀ j, IsIntegral ℤ (x' j) := fun j => by
    rw [hx']
    exact h_step_hyp_31552 j
  have h_eq_hyp_2950 : ∀ r, L' r ⬝ᵥ x' = (m r : K) * μ * (L r ⬝ᵥ x) := by
    intro r
    rw [hL', hx']
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have hI' : ∀ w i, L' (h_eq_hyp_2504 w i) ⬝ᵥ x' ≠ 0 := fun w i => by
    rw [h_eq_hyp_2950]
    exact mul_ne_zero (mul_ne_zero (h_nat_deg_hyp_70 _) hμ) (hI w i)
  have hT' : ∀ v ∈ T, ∀ i, L' (IsArtinGaloisExistsPred252 v i) ⬝ᵥ x' ≠ 0 := fun v core_arithmetic_eq_lem_15176 i => by
    rw [h_eq_hyp_2950]
    exact mul_ne_zero (mul_ne_zero (h_nat_deg_hyp_70 _) hμ) (hT v core_arithmetic_eq_lem_15176 i)
  have h_step_hyp_60338 : ∀ w i, L (h_eq_hyp_2504 w i) ⬝ᵥ x' ≠ 0 := fun w i => by
    rw [hx', dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero hμ (hI w i)
  have hT'' : ∀ v ∈ T, ∀ i, L (IsArtinGaloisExistsPred252 v i) ⬝ᵥ x' ≠ 0 := fun v core_arithmetic_eq_lem_15176 i => by
    rw [hx', dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero hμ (hT v core_arithmetic_eq_lem_15176 i)
  have hgx' : affineHeight x' = affineHeight x := by
    rw [hx']
    exact hHs K n x μ hμ
  have h_step_hyp_51908 : lhs L T h_eq_hyp_2504 IsArtinGaloisExistsPred252 x' = lhs L T h_eq_hyp_2504 IsArtinGaloisExistsPred252 x := by
    rw [hx']
    exact h_le_hyp_1048 K n R L T h_eq_hyp_2504 IsArtinGaloisExistsPred252 x μ hμ
  obtain ⟨a, ha⟩ : ∃ a : FinitePlace K → Fin n → ℕ,
      a = fun v i => IsFinPlaceLogFinPlaceNeZeroPred v (L' (IsArtinGaloisExistsPred252 v i) ⬝ᵥ x') := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : InfinitePlace K → Fin n → ℝ,
      b = fun (w : InfinitePlace K) i => Real.log (w (L' (h_eq_hyp_2504 w i) ⬝ᵥ x')) := ⟨_, rfl⟩
  have h_step_hyp_7594 : x' ∈ polynomial_rings_ne_zero_of_matrix_abs_lem (WittSubspaceNs1120.infPlaceFinPlaceDef_6 L' T h_eq_hyp_2504 IsArtinGaloisExistsPred252) a := by
    rw [ha]
    exact witt_subspace_mem_of_inf_place_fin_place_lem L' T h_eq_hyp_2504 IsArtinGaloisExistsPred252 (fun r j => (h_step_hyp_55758 r j).1) h_ne_zero_hyp_1654 hT'
  have core_arithmetic_prop_lem_3428 : infPlaceFinPlaceExpDef (WittSubspaceNs1120.infPlaceFinPlaceDef_6 L' T h_eq_hyp_2504 IsArtinGaloisExistsPred252) b x' = 1 := by
    rw [hb]
    exact inf_place_log_eq_of_fin_place_lem L' T h_eq_hyp_2504 IsArtinGaloisExistsPred252 core_arithmetic_le_lem_1142 hI'
  have h_card_le_hyp_258 : 0 ≤ Real.log n := Real.log_nonneg hnR
  have h_log_le_hyp_350 : Real.log n ≤ n := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n)
    linarith
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = affineHeight x + Real.log n + h₁ + c := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [hB]
    linarith
  have hwB : ∀ r (w : InfinitePlace K), Real.log (w (L' r ⬝ᵥ x')) ≤ B := by
    intro r w
    rcases eq_or_lt_of_le (apply_nonneg w (L' r ⬝ᵥ x')) with h0 | hpos
    · rw [← h0, Real.log_zero]
      exact hB0
    · rw [Real.log_le_iff_le_exp hpos]
      have h1 := exp_le_of_inf_place_lem_4 w (fun j => (h_step_hyp_55758 r j).2) x'
      have h2 := h_step_hyp_60608 w
      calc w (L' r ⬝ᵥ x') ≤ n * Real.exp h₁ * infiniteNorm w x' := h1
        _ ≤ n * Real.exp h₁ * Real.exp (affineHeight x + c) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = Real.exp B := by
          rw [hB]
          simp only [Real.exp_add]
          rw [Real.exp_log (by linarith : (0 : ℝ) < n)]
          ring
  obtain ⟨S₀, h_eq_hyp_2056⟩ : ∃ S₀ : ℝ, S₀ = R * (Real.log n + h₁ + c) := ⟨_, rfl⟩
  have h_le_hyp_472 : 0 ≤ S₀ := by
    rw [h_eq_hyp_2056]
    exact mul_nonneg (by linarith) (by linarith)
  have hBS : B ≤ affineHeight x + S₀ := by
    rw [hB, h_eq_hyp_2056]
    have := le_mul_of_one_le_left (by linarith : 0 ≤ Real.log n + h₁ + c) h_eq_hyp_1778
    linarith
  have h_le_hyp_6578 : ∀ w i, b w i ≤ affineHeight x + S₀ := fun w i => by
    rw [hb]
    exact (hwB _ w).trans hBS
  have h_le_hyp_5670 : -infPlaceSubmoduleLogDef (WittSubspaceNs1120.infPlaceFinPlaceDef_6 L' T h_eq_hyp_2504 IsArtinGaloisExistsPred252) a b ≤ d * (R * affineHeight x + S₀) := by
    have h1 := witt_subspace_eq_of_inf_place_fin_place_lem L' T h_eq_hyp_2504 IsArtinGaloisExistsPred252 hF' (fun r j => (h_step_hyp_55758 r j).1) h_ne_zero_hyp_1654 hT' hB0 hwB
    rw [← ha, ← hb, hd] at h1
    calc _ ≤ R * d * B := h1
      _ = d * (R * affineHeight x + S₀) := by
          rw [hB, h_eq_hyp_2056]
          ring
  obtain ⟨xs, lam, polynomial_rings_eq_of_mvpoly_poly_lem_560⟩ := hMin n R K L' T h_eq_hyp_2504 IsArtinGaloisExistsPred252 hF' a b
  obtain ⟨combinatorics_graph_ne_zero_lem_98, hlm⟩ := h_step_hyp_2850 K n R L' T h_eq_hyp_2504 IsArtinGaloisExistsPred252 hF' a b xs lam polynomial_rings_eq_of_mvpoly_poly_lem_560
  have hli : LinearIndependent K xs := polynomial_rings_eq_of_mvpoly_poly_lem_560.1
  have htop : complex_analytic_mem_lem xs n = ⊤ := abs_lt_of_lin_indep_lem hli
  obtain ⟨linear_recurrence_eq_lem_476, core_arithmetic_exists_lem_758, h_step_hyp_7948⟩ : ∃ linear_recurrence_eq_lem_476, x' ∈ complex_analytic_mem_lem xs linear_recurrence_eq_lem_476 ∧ ∀ k < linear_recurrence_eq_lem_476, x' ∉ complex_analytic_mem_lem xs k := by
    classical
    have hex : ∃ k, x' ∈ complex_analytic_mem_lem xs k := ⟨n, by rw [htop]; exact Submodule.mem_top⟩
    exact ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  have h_le_hyp_2058 : 1 ≤ linear_recurrence_eq_lem_476 := by
    rcases Nat.eq_zero_or_pos linear_recurrence_eq_lem_476 with h0 | h0
    · rw [h0, lin_indep_eq_lem_44, Submodule.mem_bot] at core_arithmetic_exists_lem_758
      exact absurd core_arithmetic_exists_lem_758 h_log_height_le_hyp_4
    · exact h0
  have h_le_hyp_12928 : linear_recurrence_eq_lem_476 ≤ n := by
    by_contra hcon
    push_neg at hcon
    exact h_step_hyp_7948 n hcon (by rw [htop]; exact Submodule.mem_top)
  have h_step_hyp_3990 : lam ⟨linear_recurrence_eq_lem_476 - 1, by omega⟩ ≤ 1 := by
    have h1 := (polynomial_rings_eq_of_mvpoly_poly_lem_560.2 ⟨linear_recurrence_eq_lem_476 - 1, by omega⟩).2.2 x' h_step_hyp_7594 (h_step_hyp_7948 (linear_recurrence_eq_lem_476 - 1) (by omega))
    rwa [core_arithmetic_prop_lem_3428] at h1
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ((C₃ n R d : ℝ) + C₇ n R d + h_step_hyp_44312 d + 1) * ((Cₛ n R d : ℝ) + 1) *
      ((n : ℝ) + R + 1) * ((d : ℝ) + 1) * ((R : ℝ) ^ n + 1) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (G n R d (n ^ 2 * (t + 1) - 1)
      (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1) : ℝ) := ⟨_, rfl⟩
  have h_step_hyp_12108 : (kappa38 G C₃ C₇ Cₛ h_step_hyp_44312 n R d t : ℝ) =
      8 * n ^ 2 * (t + 1) * M * (g + 1) + 4 ^ n * n * (2 * Cₛ n R d + n + 1) := by
    rw [hM, hg]
    unfold kappa38
    push_cast
    ring
  obtain ⟨h_lt_hyp_2154, h_le_hyp_10588, h_le_hyp_15442, h_step_hyp_60814, h_mem_hyp_158⟩ := matrix_linear_le_lem_874 (C₃ n R d) (C₇ n R d) (Cₛ n R d) (h_step_hyp_44312 d)
    n R d t (G n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1))
    (by omega) hR hM
  rw [← hg] at h_le_hyp_15442 h_step_hyp_60814 h_mem_hyp_158
  have hg0 : 0 ≤ g := by
    rw [hg]
    exact Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ C₃ n R d := Nat.cast_nonneg _
  have h7 : (0 : ℝ) ≤ C₇ n R d := Nat.cast_nonneg _
  have h_le_hyp_5574 : (0 : ℝ) ≤ (R : ℝ) ^ n := by positivity
  have val_fld_5760 : (0 : ℝ) ≤ 4 ^ n * n * (2 * Cₛ n R d + n + 1) := by positivity
  have h_step_hyp_41414 : (0 : ℝ) ≤ H := by linarith
  have h_log_hyp_334 : ∀ X : ℝ, X ≤ 8 * n ^ 2 * (t + 1) * M * (g + 1) →
      X * H ≤ (kappa38 G C₃ C₇ Cₛ h_step_hyp_44312 n R d t : ℝ) * H := fun X hX =>
    mul_le_mul_of_nonneg_right (by rw [h_step_hyp_12108]; linarith) h_step_hyp_41414
  have hsS : finPlaceDiscrLogDef K h₁ ≤ ((Cₛ n R d : ℝ) + 1) * H := by
    have e : finPlaceDiscrLogDef K h₁ = 1 + h₁ + Real.log |(discr K : ℝ)| := rfl
    have core_arithmetic_le_lem_3670 : 1 + Real.log |(discr K : ℝ)| ≤ H := by
      rw [h_mem_hyp_2294]
      linarith
    rw [e]
    linarith
  have h_le_hyp_1180 : finPlaceDiscrLogDef K h₁ + S₀ ≤ M * H := by
    have e : finPlaceDiscrLogDef K h₁ = 1 + h₁ + Real.log |(discr K : ℝ)| := rfl
    have core_arithmetic_le_lem_4728 : (R : ℝ) * (Real.log n + h₁ + c) ≤
        R * (n * H + Cₛ n R d * H + h_step_hyp_44312 d * H) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      have : (n : ℝ) ≤ n * H := le_mul_of_one_le_right (by linarith) h_step_hyp_32114
      linarith
    have core_arithmetic_le_lem_2850 : ((Cₛ n R d : ℝ) + 1 + R * (n + Cₛ n R d + h_step_hyp_44312 d)) * H ≤ M * H :=
      mul_le_mul_of_nonneg_right h_le_hyp_10588 h_step_hyp_41414
    have core_arithmetic_le_lem_3670 : 1 + Real.log |(discr K : ℝ)| ≤ H := by
      rw [h_mem_hyp_2294]
      linarith
    have core_arithmetic_le_lem_3792 : ((Cₛ n R d : ℝ) + 1 + R * (n + Cₛ n R d + h_step_hyp_44312 d)) * H =
        H + Cₛ n R d * H + R * (n * H + Cₛ n R d * H + h_step_hyp_44312 d * H) := by
      ring
    rw [e, h_eq_hyp_2056]
    linarith
  have h_finrank_le_hyp_52 : (G n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1) : ℝ) *
      (finPlaceDiscrLogDef K h₁ + S₀) ≤ affineHeight x := by
    rw [← hg]
    have core_arithmetic_le_lem_4728 : g * (finPlaceDiscrLogDef K h₁ + S₀) ≤ g * (M * H) :=
      mul_le_mul_of_nonneg_left h_le_hyp_1180 hg0
    have core_arithmetic_le_lem_2850 := h_log_hyp_334 (g * M) h_le_hyp_15442
    have core_arithmetic_le_lem_3670 : g * (M * H) = g * M * H := by ring
    linarith
  have hs₁ : ((n ^ 2 * (t + 1) - 1 : ℕ) : ℝ) + 1 = (n : ℝ) ^ 2 * ((t : ℝ) + 1) := by
    have h1 : 1 ≤ n ^ 2 * (t + 1) := Nat.mul_pos (pow_pos core_arithmetic_le_lem_1142 2) (Nat.succ_pos t)
    rw [Nat.cast_sub h1]
    push_cast
    ring
  have hu₁ : ((2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1 : ℕ) : ℝ) + 1 =
      2 * (R : ℝ) ^ n * (n : ℝ) ^ 2 * ((n : ℝ) + R + 1) * ((t : ℝ) + 1) := by
    have h1 : 1 ≤ 2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos hR n))
        (pow_pos core_arithmetic_le_lem_1142 2)) (by omega)) (Nat.succ_pos t)
    rw [Nat.cast_sub h1]
    push_cast
    ring
  have h_eq_hyp_1548 : (n : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < n).ne'
  have matrix_linear_exists_lem_1318 : (t : ℝ) + 1 ≠ 0 := by positivity
  have h_ne_zero_hyp_202 : (n : ℝ) + R + 1 ≠ 0 := by positivity
  have h_ne_zero_hyp_1234 : (R : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by linarith)
  have hq : (0 : ℝ) < (n : ℝ) ^ 2 * ((t : ℝ) + 1) := mul_pos (pow_pos (by linarith) 2) (by linarith)
  by_cases hE : ∃ k, ∃ hk : k < n, linear_recurrence_eq_lem_476 ≤ k ∧
      Real.log (finPlaceIdealNormIdealDef_4 T) / d + affineHeight x / (((n ^ 2 * (t + 1) - 1 : ℕ) : ℝ) + 1) ≤
        Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩)
  ·
    left
    obtain ⟨k, hk, h_le_hyp_2536, val_fld_2332⟩ := hE
    have schemes_curves_mem_lem_272 : 1 ≤ k := le_trans h_le_hyp_2058 h_le_hyp_2536
    have hω := h_le_hyp_930 n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1)
      hn K hd L' h₁ h_step_hyp_55758 h_le_hyp_14738 T h_eq_hyp_2504 IsArtinGaloisExistsPred252 hF' a b xs lam polynomial_rings_eq_of_mvpoly_poly_lem_560 (affineHeight x) S₀ h_le_hyp_472 h_le_hyp_6578 h_le_hyp_5670 k hk schemes_curves_mem_lem_272 val_fld_2332
      h_finrank_le_hyp_52
    rw [hu₁] at hω
    have e1 : (R : ℝ) ^ n * (((n : ℝ) + R + 1) * affineHeight x /
        (2 * (R : ℝ) ^ n * (n : ℝ) ^ 2 * ((n : ℝ) + R + 1) * ((t : ℝ) + 1))) =
        affineHeight x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) / 2 := by
      field_simp
    have e2 : (R : ℝ) ^ n * affineHeight (finrankSubmoduleMatrixDef (wittSubspaceDef_278 xs k hk.le)) ≤
        affineHeight x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) / 2 := by
      rw [← e1]
      exact mul_le_mul_of_nonneg_left hω h_le_hyp_5574
    have matrix_linear_eq_lem_9940 : (C₇ n R d : ℝ) * finPlaceDiscrLogDef K h₁ < affineHeight x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) / 2 := by
      rw [div_div, lt_div_iff₀ (by positivity)]
      have core_arithmetic_le_lem_4728 : (C₇ n R d : ℝ) * finPlaceDiscrLogDef K h₁ ≤ (C₇ n R d : ℝ) * (((Cₛ n R d : ℝ) + 1) * H) :=
        mul_le_mul_of_nonneg_left hsS h7
      have core_arithmetic_le_lem_2850 := mul_le_mul_of_nonneg_right core_arithmetic_le_lem_4728
        (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2 * ((t : ℝ) + 1) * 2)
      have core_arithmetic_le_lem_3792 := h_log_hyp_334 _ h_step_hyp_60814
      linarith
    rw [hs₁] at val_fld_2332
    have hN1 : 0 ≤ Real.log (finPlaceIdealNormIdealDef_4 T) / d := div_nonneg h_step_hyp_44056 (by linarith)
    have h_step_hyp_19934 := h_step_hyp_57458 n R d K hd L' h₁ h_step_hyp_55758 h_le_hyp_14738 T h_eq_hyp_2504 IsArtinGaloisExistsPred252 hF' a b xs lam polynomial_rings_eq_of_mvpoly_poly_lem_560 k hk schemes_curves_mem_lem_272
      (by linarith)
    refine ⟨complex_analytic_mem_lem xs k, matrix_linear_prop_of_lin_indep_submodule_lem_8 L hli hk schemes_curves_mem_lem_272 ?_, ?_⟩
    · have e := matrix_linear_eq_lem_12480 L h_nat_deg_hyp_70 (finrankSubmoduleMatrixDef (wittSubspaceDef_278 xs k hk.le))
      rw [← hL'] at e
      rw [← e]
      exact h_step_hyp_19934
    · have h1 : x' ∈ complex_analytic_mem_lem xs k := submodule_le_lem_222 xs h_le_hyp_2536 core_arithmetic_exists_lem_758
      have h2 : x = μ⁻¹ • x' := by rw [hx', smul_smul, inv_mul_cancel₀ hμ, one_smul]
      rw [h2]
      exact Submodule.smul_mem _ _ h1
  ·
    right
    push_neg at hE
    obtain ⟨q, hq'⟩ : ∃ q : ℝ, q = affineHeight x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) := ⟨_, rfl⟩
    obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν = Real.log (finPlaceIdealNormIdealDef_4 T) / d := ⟨_, rfl⟩
    have core_arithmetic_exists_lem_828 : (d : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < d).ne'
    have polynomial_rings_eq_lem_1442 : 0 ≤ q := by
      rw [hq']
      exact div_nonneg finrank_card_exists_lem_2 hq.le
    have h_lt_hyp_468 : 0 ≤ ν := by
      rw [hν]
      exact div_nonneg h_step_hyp_44056 (by linarith)
    have h_exp_le_hyp_114 : ∀ k (hk : k < n), linear_recurrence_eq_lem_476 ≤ k →
        Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) < ν + q := by
      intro k hk h_le_hyp_2536
      have := hE k hk h_le_hyp_2536
      rwa [hs₁, ← hq', ← hν] at this
    have hsum := log_le_of_mono_lem lam combinatorics_graph_ne_zero_lem_98 hlm h_le_hyp_2058 h_le_hyp_12928 (fun _ => h_step_hyp_3990)
      (add_nonneg h_lt_hyp_468 polynomial_rings_eq_lem_1442) h_exp_le_hyp_114
    obtain ⟨ε', hε'⟩ : ∃ ε' : ℝ, ε' = affineHeight x / ((t : ℝ) + 1) := ⟨_, rfl⟩
    have hε'0 : 0 ≤ ε' := by
      rw [hε']
      positivity
    have h_eq_hyp_322 : q * ((n : ℝ) * ((n : ℝ) - 1) / 2) ≤ ε' / 2 := by
      have e : ε' / 2 - q * ((n : ℝ) * ((n : ℝ) - 1) / 2) = ε' / (2 * n) := by
        rw [hε', hq']
        field_simp
        ring
      have : 0 ≤ ε' / (2 * n) := by positivity
      linarith
    have h_deg_hyp_16 : (d : ℝ) * ν = Real.log (finPlaceIdealNormIdealDef_4 T) := by
      rw [hν]
      field_simp
    have hch : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := Nat.cast_choose_two ℝ n
    have h_step_hyp_20084 : (d : ℝ) * ∑ j : Fin n, Real.log (lam j) ≤
        (n.choose 2 : ℝ) * Real.log (finPlaceIdealNormIdealDef_4 T) + d * (ε' / 2) := by
      have core_arithmetic_le_lem_4728 := mul_le_mul_of_nonneg_left hsum (by linarith : (0 : ℝ) ≤ d)
      have core_arithmetic_le_lem_2850 := mul_le_mul_of_nonneg_left h_eq_hyp_322 (by linarith : (0 : ℝ) ≤ d)
      have e : (d : ℝ) * ((ν + q) * ((n : ℝ) * ((n : ℝ) - 1) / 2)) =
          (n.choose 2 : ℝ) * (d * ν) + d * (q * ((n : ℝ) * ((n : ℝ) - 1) / 2)) := by
        rw [hch]
        ring
      rw [h_deg_hyp_16] at e
      linarith
    have artin_galois_eq_lem_782 := hMk n R d K hd L' h₁ h_step_hyp_55758 h_le_hyp_14738 T h_eq_hyp_2504 IsArtinGaloisExistsPred252 hF' a b xs lam polynomial_rings_eq_of_mvpoly_poly_lem_560
    rw [Real.log_prod (fun j _ => (combinatorics_graph_ne_zero_lem_98 j).ne')] at artin_galois_eq_lem_782
    have h_le_hyp_5362 := (abs_le.mp artin_galois_eq_lem_782).1
    have hV := witt_subspace_prop_of_inf_place_fin_place_lem_28 L L' m h_step_hyp_11864 (fun r j => (h_step_hyp_55758 r j).1) T h_eq_hyp_2504 IsArtinGaloisExistsPred252 h_log_height_le_hyp_4 h_ne_zero_hyp_1654 hm
      h_log_hyp_350 h_step_hyp_60338 hT''
    rw [← ha, ← hb, hd] at hV
    have hip : 0 < ∏ w : InfinitePlace K, infiniteNorm w x' ^ w.mult :=
      Finset.prod_pos fun w _ => pow_pos (witt_subspace_lt_of_inf_place_lem w h_log_height_le_hyp_4) _
    have hfp : 0 < ∏ᶠ v : FinitePlace K, finiteNorm v x' := lt_of_lt_of_le (Real.exp_pos _) hμf
    have hW : ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w x') ≤ d * affineHeight x + c := by
      have h1 : Real.log (relativeLogHeight x') = ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w x') +
          Real.log (∏ᶠ v : FinitePlace K, finiteNorm v x') := by
        unfold relativeLogHeight
        rw [Real.log_mul hip.ne' hfp.ne',
          Real.log_prod (fun w _ => (pow_pos (witt_subspace_lt_of_inf_place_lem w h_log_height_le_hyp_4) _).ne')]
        simp only [Real.log_pow]
      have h2 : Real.log (relativeLogHeight x') = d * affineHeight x := by
        have e : affineHeight x' = Real.log (relativeLogHeight x') / (Module.finrank ℚ K : ℝ) := rfl
        rw [← hgx', e, hd]
        field_simp
      have h3 : -c ≤ Real.log (∏ᶠ v : FinitePlace K, finiteNorm v x') :=
        (Real.le_log_iff_exp_le hfp).mpr hμf
      linarith
    have h_step_hyp_54628 := mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    have mvpolyPolyDef_950 : (C₃ n R d : ℝ) * finPlaceDiscrLogDef K h₁ ≤
        d * ((C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * H) := by
      have core_arithmetic_le_lem_4728 := mul_le_mul_of_nonneg_left hsS h3
      have core_arithmetic_le_lem_2850 : (C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * H ≤
          d * ((C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * H) :=
        le_mul_of_one_le_left (by positivity) hdR
      linarith
    have core_arithmetic_eq_lem_9840 : (n : ℝ) * c ≤ d * ((n : ℝ) * h_step_hyp_44312 d * H) := by
      have core_arithmetic_le_lem_4728 := mul_le_mul_of_nonneg_left h_step_hyp_61516 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      have core_arithmetic_le_lem_2850 : (n : ℝ) * h_step_hyp_44312 d * H ≤ d * ((n : ℝ) * h_step_hyp_44312 d * H) :=
        le_mul_of_one_le_left (by positivity) hdR
      linarith
    have prop_fld_1064 : (n : ℝ) * d * h₁ ≤ d * ((n : ℝ) * Cₛ n R d * H) := by
      have core_arithmetic_le_lem_4728 := mul_le_mul_of_nonneg_left h_le_hyp_8528 (by positivity : (0 : ℝ) ≤ (n : ℝ) * d)
      linarith
    obtain ⟨Z, IsConvexMeasureExistsPred82⟩ : ∃ Z : ℝ, Z = (n : ℝ) * (h_step_hyp_44312 d + Cₛ n R d + 1) +
        (C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) := ⟨_, rfl⟩
    have val_fld_588 : 2 * ((t : ℝ) + 1) * Z * H ≤ affineHeight x := by
      have := h_log_hyp_334 _ h_mem_hyp_158
      rw [IsConvexMeasureExistsPred82]
      linarith
    have hZ2 : Z * H ≤ ε' / 2 := by
      rw [hε', div_div, le_div_iff₀ (by positivity)]
      linarith
    have h_le_hyp_14548 := mul_le_mul_of_nonneg_left hZ2 (by linarith : (0 : ℝ) ≤ d)
    have h_step_hyp_1252 : (d : ℝ) * ((C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * H) + d * ((n : ℝ) * h_step_hyp_44312 d * H) +
        d * ((n : ℝ) * Cₛ n R d * H) ≤ d * (Z * H) := by
      have : (0 : ℝ) ≤ d * n * H := by positivity
      rw [IsConvexMeasureExistsPred82]
      linarith
    have h_eq_hyp_1326 : -Real.log (lhs L T h_eq_hyp_2504 IsArtinGaloisExistsPred252 x) ≤
        d * (((n : ℝ) + 1 / ((t : ℝ) + 1)) * affineHeight x) + (n.choose 2 : ℝ) * Real.log (finPlaceIdealNormIdealDef_4 T) := by
      have e : (d : ℝ) * (((n : ℝ) + 1 / ((t : ℝ) + 1)) * affineHeight x) = n * (d * affineHeight x) + d * ε' := by
        rw [hε']
        ring
      rw [← h_step_hyp_51908, e]
      linarith
    rw [finrank_log_eq_of_inf_place_fin_place_lem L T h_eq_hyp_2504 IsArtinGaloisExistsPred252 hx hI hT, hd, div_le_iff₀ (by linarith : (0 : ℝ) < d)]
    have e : (n.choose 2 : ℝ) * (Real.log (finPlaceIdealNormIdealDef_4 T) / d) * d = (n.choose 2 : ℝ) * Real.log (finPlaceIdealNormIdealDef_4
        T) := by
      rw [mul_assoc, div_mul_cancel₀ _ core_arithmetic_exists_lem_828]
    rw [add_mul, e]
    linarith

theorem witt_subspace_eq_lem_2522 : IsWittSubspaceEqPred1238 := by
  intro G C₃ C₇ Cₛ h_step_hyp_44312 hMin hMk h_step_hyp_57458 h_step_hyp_3308 h_step_hyp_58122 hSc hSP h_le_hyp_930 n R d t hn K _ _ hd L x hx hno hA T h_eq_hyp_2504 IsArtinGaloisExistsPred252
    hF
  obtain ⟨-, -, -, -, -, h_eq_hyp_1120, h_step_hyp_15914, -⟩ := log_height_eq_lem_8
  obtain ⟨-, -, h_le_hyp_4022, -⟩ := h_step_hyp_15914 K n R L T
  obtain ⟨m, hm, hInt, h_log_le_hyp_546⟩ := hSc n R d K hd L
  have hB : ((wittSubspaceDef_554 n : ℕ) : ℝ) = 4 ^ n * n * ((n : ℝ) + 1) := by
    unfold wittSubspaceDef_554
    push_cast
    ring
  have hc : (0 : ℝ) ≤ 4 ^ n * n := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  rcases witt_subspace_prop_of_finrank_log_lem G C₃ C₇ Cₛ h_step_hyp_44312 hMin hMk h_step_hyp_57458 hSP h_le_hyp_930 hn hd L m hm hInt h_log_le_hyp_546 T h_eq_hyp_2504
    IsArtinGaloisExistsPred252 hF hx hA with ⟨r, hr0, hr⟩ | ⟨U, hU, hxU⟩ | h
  · exfalso
    obtain ⟨h1, h2⟩ := h_eq_hyp_1120 K n R L r hr0
    refine hno (L r) hr0 ?_ hr
    rw [hB]
    have h4 : (1 : ℝ) ≤ 4 ^ n * n * ((n : ℝ) + 1) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        hn1) (by linarith)
    have := le_mul_of_one_le_left (by linarith : (0 : ℝ) ≤ 1 + listHeight L) h4
    linarith
  · exfalso
    obtain ⟨y, hy0, hyU, hyh⟩ := h_step_hyp_58122 n K U hU.2.1
    have h_eq_hyp_4912 := h_step_hyp_3308 n R K L U hU
    refine hno y hy0 ?_ (hyU x hxU)
    rw [hB]
    have key : listHeight L + n ≤ ((n : ℝ) + 1) * (1 + listHeight L) := by nlinarith
    have := mul_le_mul_of_nonneg_left key hc
    linarith
  · exact h

end ExplicitBounds.WittSubspaceNs696
