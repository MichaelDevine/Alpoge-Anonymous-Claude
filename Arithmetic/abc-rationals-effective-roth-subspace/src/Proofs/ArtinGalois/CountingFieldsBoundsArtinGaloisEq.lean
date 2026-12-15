import Proofs.WittSubspace.WittSubspaceNs878MvpolyPolyMvpoly
import Proofs.ArtinGalois.ArtinGaloisNs2364ArtinGaloisEq
import Proofs.CombinatoricsGraph.WittSubspaceNs60PolyExistsFinrank

section

noncomputable section

namespace ExplicitBounds.CountingFieldsBounds
open Arithmetic2 Arithmetic2.V Arithmetic2.V.WittSubspaceNs878
open _root_.NumberField Module Polynomial Finset

theorem artin_galois_eq_lem_6978 : IsDiscrFinrankLogExistsPred12 := by
  intro n K _ _ σ m hK h_integral_hyp_2
  classical
  obtain ⟨θ, f, Δ, co, hT⟩ := WittSubspaceNs612.WittSubspaceNs60.poly_exists_of_finrank_lem_2 K (n + 1) hK
  obtain ⟨e, he⟩ := ArtinGaloisNs1054.ArtinGaloisNs2364.artin_galois_eq_of_finrank_lem_4 σ hK
  subst he
  set D : ℝ := 1 + Real.log |(discr K : ℝ)| with hD
  set B : ℝ := Real.exp (((2 * (n + 1) + MatrixLinearNs2016.wittSubspaceDef_212 (n + 1) : ℕ) : ℝ)
      * D) with hB
  have hα : ∀ π : Fin (n + 1) → Fin (n + 1), ∃ a : K, (a = 0 ∧ ∀ y, y ∉
      ArtinGaloisNs1054.ArtinGaloisNs2364.CoreArithmeticNs1004 e π B) ∨
      (a ∈ ArtinGaloisNs1054.ArtinGaloisNs2364.CoreArithmeticNs1004 e π B ∧ ∀ y ∈ ArtinGaloisNs1054.ArtinGaloisNs2364.CoreArithmeticNs1004 e π B,
          ‖fun b => e b a‖ ≤ ‖fun b => e b y‖) := by
    intro π
    by_cases h : (ArtinGaloisNs1054.ArtinGaloisNs2364.CoreArithmeticNs1004 e π B).Nonempty
    · obtain ⟨a, ha, artin_galois_exists_of_submodule_matrix_lem⟩ := Set.exists_min_image (ArtinGaloisNs1054.ArtinGaloisNs2364.CoreArithmeticNs1004 e π B)
        (fun y => ‖fun b => e b y‖)
        (ArtinGaloisNs1054.ArtinGaloisNs2364.artin_galois_finite_lem_66 e π B) h
      exact ⟨a, Or.inr ⟨ha, artin_galois_exists_of_submodule_matrix_lem⟩⟩
    · exact ⟨0, Or.inl ⟨rfl, fun y hy => h ⟨y, hy⟩⟩⟩
  choose α hα using hα
  refine ⟨α, ?_, fun π => ?_⟩
  · by_contra hK₀
    set K₀ := IntermediateField.adjoin ℚ (Set.range α) with h_step_hyp_34712
    set π := ArtinGaloisNs1054.ArtinGaloisNs2364.zmodZmodDef_242 e K₀
    have h_eq_hyp_2010 : (θ : K) ∉ K₀ :=
        fun h => hK₀ (ArtinGaloisNs1054.ArtinGaloisNs2364.artin_galois_eq_of_finrank_lin_indep_lem hK θ hT.linearIndependent K₀ h)
    set β : K := finrank K₀ K • (θ : K) - algebraMap K₀ K (Algebra.trace K₀ K θ) with hβ
    have h_step_hyp_42024 : Algebra.trace K₀ K β = 0 := by
      rw [hβ, map_sub, map_nsmul, Algebra.trace_algebraMap, sub_self]
    have h_ne_zero_hyp_798 : β ≠ 0 := by
      intro h0
      apply h_eq_hyp_2010
      have h1 : (finrank K₀ K : K) * (θ : K) ∈ K₀ := by
        have h_deriv_hyp_28 : finrank K₀ K • (θ : K) = algebraMap K₀ K (Algebra.trace K₀ K θ) := by
          rw [hβ] at h0
          exact sub_eq_zero.1 h0
        rw [← nsmul_eq_mul, h_deriv_hyp_28]
        exact (Algebra.trace K₀ K θ).2
      have h2 : (finrank K₀ K : K) ≠ 0 := Nat.cast_ne_zero.2 (Module.finrank_pos).ne'
      have h3 := K₀.mul_mem (K₀.inv_mem (K₀.natCast_mem (finrank K₀ K))) h1
      rwa [← mul_assoc, inv_mul_cancel₀ h2, one_mul] at h3
    have h_step_hyp_11984 : IsIntegral ℤ (θ : K) := RingOfIntegers.isIntegral_coe θ
    have h_mem_hyp_3546 : IsIntegral ℤ β :=
      (h_step_hyp_11984.nsmul _).sub ((Algebra.isIntegral_trace h_step_hyp_11984).algebraMap)
    have IsPolyCoeffNatDegLePred6 : finrank K₀ K ≤ n + 1 := by
      have := Module.finrank_mul_finrank ℚ K₀ K
      rw [hK] at this
      have hpos : 0 < finrank ℚ K₀ := Module.finrank_pos
      calc finrank K₀ K ≤ finrank ℚ K₀ * finrank K₀ K := Nat.le_mul_of_pos_left _ hpos
        _ = n + 1 := this
    have hH : ∀ b, ‖e b β‖ ≤ 2 * (n + 1) * house (θ : K) := by
      intro b
      have hs := ArtinGaloisNs1054.ArtinGaloisNs2364.sum_mem_lem_506 e K₀
          (ArtinGaloisNs1054.ArtinGaloisNs2364.core_arithmetic_prop_of_inj_lem e K₀ b) (θ : K)
      have hb : e b (algebraMap K₀ K (Algebra.trace K₀ K θ)) = ArtinGaloisNs1054.ArtinGaloisNs2364.core_arithmetic_prop_of_inj_lem e
          K₀ b
          (Algebra.trace K₀ K θ) := rfl
      rw [hβ, map_sub, map_nsmul, hb, ← hs]
      have hsum : ‖∑ b' ∈ univ.filter
          (fun b' => ArtinGaloisNs1054.ArtinGaloisNs2364.core_arithmetic_prop_of_inj_lem e K₀ b' =
              ArtinGaloisNs1054.ArtinGaloisNs2364.core_arithmetic_prop_of_inj_lem e K₀ b),
          e b' (θ : K)‖ ≤
          (n + 1) * house (θ : K) := by
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_card_nsmul _ _
            (house (θ : K)) fun b' _ => norm_embedding_le_house _ _).trans ?_
        rw [nsmul_eq_mul]
        have hc : ((univ.filter
            (fun b' => ArtinGaloisNs1054.ArtinGaloisNs2364.core_arithmetic_prop_of_inj_lem e K₀ b' =
                ArtinGaloisNs1054.ArtinGaloisNs2364.core_arithmetic_prop_of_inj_lem e K₀ b)).card :
            ℝ) ≤ n + 1 := by
          have := Finset.card_filter_le (univ : Finset (Fin (n + 1)))
            (fun b' => ArtinGaloisNs1054.ArtinGaloisNs2364.core_arithmetic_prop_of_inj_lem e K₀ b' =
                ArtinGaloisNs1054.ArtinGaloisNs2364.core_arithmetic_prop_of_inj_lem e K₀ b)
          rw [Finset.card_univ, Fintype.card_fin] at this
          exact_mod_cast this
        exact mul_le_mul_of_nonneg_right hc (house_nonneg _)
      have h_eq_hyp_6100 : ‖finrank K₀ K • e b (θ : K)‖ ≤ (n + 1) * house (θ : K) := by
        refine norm_nsmul_le.trans ?_
        have : ((finrank K₀ K : ℕ) : ℝ) ≤ n + 1 := by exact_mod_cast IsPolyCoeffNatDegLePred6
        exact mul_le_mul this (norm_embedding_le_house _ _) (norm_nonneg _) (by positivity)
      calc _ ≤ _ := norm_sub_le _ _
        _ ≤ (n + 1) * house (θ : K) + (n + 1) * house (θ : K) := add_le_add h_eq_hyp_6100 hsum
        _ = 2 * (n + 1) * house (θ : K) := by ring
    have hD1 : 1 ≤ D := by
      have h1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by
        have := Int.one_le_abs (NumberField.discr_ne_zero K)
        rw [← Int.cast_abs]
        exact_mod_cast this
      have := Real.log_nonneg h1
      linarith
    have h_step_hyp_7268 : house (θ : K) ≤ Real.exp ((MatrixLinearNs2016.wittSubspaceDef_212 (n + 1) : ℝ) *
        D) := by
      have h1 := hT.witt_subspace_le_of_inf_place_exp_lem_6
      unfold WittSubspaceNs70.discrLogAbsDef_6 at h1
      calc house (θ : K) ≤ max 1 (house (θ : K)) := le_max_right _ _
        _ = Real.exp (Real.log (max 1 (house (θ : K)))) :=
          (Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))).symm
        _ ≤ _ := Real.exp_le_exp.2 (by rw [hD]; exact h1)
    have h_le_hyp_13302 : ‖fun b => e b β‖ ≤ B := by
      refine (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).2 fun b => (hH b).trans ?_
      have hx : (2 * (n + 1) : ℝ) ≤ Real.exp (2 * (n + 1)) := by
        have := Real.add_one_le_exp (2 * (n + 1) : ℝ)
        linarith
      have hx' : Real.exp (2 * (n + 1)) ≤ Real.exp (2 * (n + 1) * D) :=
        Real.exp_le_exp.2 (le_mul_of_one_le_right (by positivity) hD1)
      calc 2 * (n + 1) * house (θ : K) ≤ Real.exp (2 * (n + 1) * D) * Real.exp
            ((MatrixLinearNs2016.wittSubspaceDef_212 (n + 1) : ℝ) * D) :=
            mul_le_mul (hx.trans hx') h_step_hyp_7268 (house_nonneg _) (Real.exp_pos _).le
        _ = B := by
          rw [hB, ← Real.exp_add]
          congr 1
          push_cast
          ring
    have h_eq_hyp_2298 : β ∈ ArtinGaloisNs1054.ArtinGaloisNs2364.CoreArithmeticNs1004 e π B := ⟨h_mem_hyp_3546, h_ne_zero_hyp_798,
        ArtinGaloisNs1054.ArtinGaloisNs2364.artin_galois_eq_lem_1040 e K₀ β h_step_hyp_42024, h_le_hyp_13302⟩
    rcases hα π with ⟨_, hnone⟩ | ⟨hS, _⟩
    · exact hnone β h_eq_hyp_2298
    · have hmem : α π ∈ K₀ := IntermediateField.subset_adjoin ℚ _ ⟨π, rfl⟩
      exact hS.2.1 (ArtinGaloisNs1054.ArtinGaloisNs2364.artin_galois_eq_zero_lem_300 e K₀ (α π) hmem hS.2.2.1)
  · rcases hα π with ⟨h0, _⟩ | ⟨hS, artin_galois_exists_of_submodule_matrix_lem⟩
    · exact Or.inl h0
    · exact Or.inr
        ⟨fun b => e b (α π), ArtinGaloisNs1054.ArtinGaloisNs2364.artin_galois_eq_of_norm_lem_20 e π B h_integral_hyp_2 (α π) hS artin_galois_exists_of_submodule_matrix_lem,
            hS.2.2.2, rfl⟩


end ExplicitBounds.CountingFieldsBounds
