import Proofs.WittSubspace.Subspace2DiscrLogAbs
import Proofs.WittSubspace.Subspace2ExtensionInfPlaceProd
import Proofs.WittSubspace.Subspace2WittSubspaceLePart7
import Proofs.WittSubspace.Subspace2LogHeightSum

namespace Arithmetic2.Roth.Positivity

open Arithmetic2.Roth.Subspace2 Polynomial NumberField

theorem artin_galois_prop_of_finrank_coeff_lem {A : ℕ → ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (hA : IsWittSubspaceLePred78 A) (hC : IsWittSubspaceEqPred1516 C) {K : Type} [Field K] [NumberField K]
    (σ : K →+* ℂ) {k B n t CoreArithmeticNs3388 MatrixLinearNs1998 : ℕ} (α : Fin n → K) (P : Fin n → K[X]) (h2 : 2 ≤ n)
    (hnk : n ≤ k) (h_det_mem_hyp : Module.finrank ℚ K ≤ k.factorial) (hα : IsWittSubspaceNeZeroPred44 α)
    (IsPolyCoeffNatDegLePred6 : ∀ i, (P i).natDegree ≤ k) (h_step_hyp_61214 : ∀ i, IsNormLePred10 ((B : ℝ) + 1) (α i))
    (h_le_hyp_15198 : ∀ i j, IsNormLePred10 ((B : ℝ) + 1) ((P i).coeff j))
    (h_step_hyp_52054 : ∀ n' ≤ k, ∀ d ≤ k.factorial, A n' k d t ≤ CoreArithmeticNs3388)
    (h_eq_hyp_7304 : ∀ N ≤ k * (k + 2), ∀ d ≤ k.factorial, C N d ≤ MatrixLinearNs1998) (m : ℕ)
    (hm : (CoreArithmeticNs3388 : ℝ) * (1 + (k + 1) * ((B : ℝ) + 1) + MatrixLinearNs1998 * ((B : ℝ) + 2)) ≤ m) (i : Fin n)
    (hPi : (P i).eval (m : K) ≠ 0) :
    ‖σ (α i)‖ ^ m * Real.exp (-(1 / ((t : ℝ) + 1)) * m * Real.log ((B : ℝ) + 1)) ≤
      ‖∑ j, σ ((P j).eval (m : K)) * σ (α j) ^ m‖ := by
  classical
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hB1 : (1 : ℝ) ≤ (B : ℝ) + 1 := by linarith
  have h_log_le_hyp_998 : 0 ≤ Real.log ((B : ℝ) + 1) := Real.log_nonneg hB1
  have diff_on_diff_exists_lem_8 : Real.log ((B : ℝ) + 1) ≤ (B : ℝ) + 1 := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (B : ℝ) + 1)
    linarith
  let g : Fin (n + n * (k + 1)) → K := Fin.append α fun p =>
    (P (finProdFinEquiv.symm p).1).coeff (finProdFinEquiv.symm p).2
  set F : IntermediateField ℚ K := IntermediateField.adjoin ℚ (Set.range g) with hF
  have constantH : ∀ p, g p ∈ F := fun p => IntermediateField.subset_adjoin ℚ _ ⟨p, rfl⟩
  have h_mem_hyp_3998 : ∀ i, α i ∈ F := fun i => by
    have := constantH (Fin.castAdd _ i)
    simp only [g, Fin.append_left] at this
    exact this
  have hcF : ∀ i l, (P i).coeff l ∈ F := by
    intro i l
    by_cases hl : l ≤ k
    · have := constantH (Fin.natAdd n (finProdFinEquiv (i, ⟨l, Nat.lt_succ_of_le hl⟩)))
      simp only [g, Fin.append_right, Equiv.symm_apply_apply] at this
      exact this
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((IsPolyCoeffNatDegLePred6 i).trans_lt (not_le.mp hl))]
      exact F.zero_mem
  have hgB : ∀ p, IsNormLePred10 ((B : ℝ) + 1) (g p) := by
    intro p
    induction p using Fin.addCases with
    | left i =>
      simp only [g, Fin.append_left]
      exact h_step_hyp_61214 i
    | right q =>
      simp only [g, Fin.append_right]
      exact h_le_hyp_15198 _ _
  let h_step_hyp_28322 : Fin n → F := fun i => ⟨α i, h_mem_hyp_3998 i⟩
  let MatrixLinearNs1980 : Fin n → F[X] := fun i => ∑ l ∈ Finset.range (k + 1),
    Polynomial.C (⟨(P i).coeff l, hcF i l⟩ : F) * Polynomial.X ^ l
  have h_step_hyp_18692 : ∀ i, (MatrixLinearNs1980 i).map (algebraMap F K) = P i := by
    intro i
    conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow' (P i) (Nat.lt_succ_of_le (IsPolyCoeffNatDegLePred6 i))]
    simp [MatrixLinearNs1980, Polynomial.map_sum]
  have h_nat_deg_hyp_76 : ∀ i, (MatrixLinearNs1980 i).natDegree ≤ k := fun i => by
    rw [← Polynomial.natDegree_map (algebraMap F K), h_step_hyp_18692]
    exact IsPolyCoeffNatDegLePred6 i
  have heval : ∀ j, algebraMap F K ((MatrixLinearNs1980 j).eval (m : F)) = (P j).eval (m : K) := fun j => by
    rw [← h_step_hyp_18692 j, Polynomial.eval_map, Polynomial.eval₂_at_natCast]
  have h_ne_zero_hyp_948 : (MatrixLinearNs1980 i).eval (m : F) ≠ 0 := fun h => hPi (by rw [← heval i, h, map_zero])
  have h_step_hyp_3656 : IsWittSubspaceNeZeroPred44 h_step_hyp_28322 := by
    refine ⟨fun j h0 => hα.1 j (by simpa [h_step_hyp_28322] using congrArg Subtype.val h0),
      fun j j' hjj' p hp h1 => hα.2 j j' hjj' p hp ?_⟩
    have := congrArg (algebraMap F K) h1
    simpa [h_step_hyp_28322] using this
  have h_eq_hyp_4166 : Module.finrank ℚ F ≤ k.factorial :=
    (LinearMap.finrank_le_finrank_of_injective (f := (F.val : F →ₐ[ℚ] K).toLinearMap)
      fun a b h => Subtype.ext h).trans h_det_mem_hyp
  have h_step_hyp_60438 : ∀ {N : ℕ} (v : Fin N → F), affineHeight (fun j => algebraMap F K (v j)) = affineHeight v :=
    fun v => witt_subspace_eq_lem_3334 F K (algebraMap F K) _ v
  have h_step_hyp_59570 : ∀ {N : ℕ} (v : Fin N → F), formHeight (fun j => algebraMap F K (v j)) = formHeight v := by
    intro N v
    unfold formHeight
    rw [← h_step_hyp_60438]
    congr 1
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp
  have h_log_le_hyp_992 : formHeight h_step_hyp_28322 ≤ Real.log ((B : ℝ) + 1) := by
    rw [← h_step_hyp_59570]
    exact witt_subspace_eq_lem_1016 K n _ α hB1 h_step_hyp_61214
  have h_step_hyp_22086 : ∀ j, formHeight (fun l : Fin (k + 1) => (MatrixLinearNs1980 j).coeff l) ≤ Real.log ((B : ℝ) + 1) := by
    intro j
    rw [← h_step_hyp_59570]
    have hc : (fun l : Fin (k + 1) => algebraMap F K ((MatrixLinearNs1980 j).coeff l)) =
        fun l : Fin (k + 1) => (P j).coeff l := by
      funext l
      rw [← Polynomial.coeff_map, h_step_hyp_18692]
    rw [hc]
    exact witt_subspace_eq_lem_1016 K (k + 1) _ _ hB1 fun l => h_le_hyp_15198 j l
  have h_le_hyp_13676 : coeffSumPolyDef k h_step_hyp_28322 MatrixLinearNs1980 ≤ (k + 1) * ((B : ℝ) + 1) := by
    unfold coeffSumPolyDef
    have hsum : ∑ j, formHeight (fun l : Fin (k + 1) => (MatrixLinearNs1980 j).coeff l) ≤
        n * Real.log ((B : ℝ) + 1) := by
      calc _ ≤ ∑ _j : Fin n, Real.log ((B : ℝ) + 1) := Finset.sum_le_sum fun j _ => h_step_hyp_22086 j
        _ = n * Real.log ((B : ℝ) + 1) := by simp
    have h_le_hyp_2898 : (n : ℝ) ≤ k := by exact_mod_cast hnk
    nlinarith
  let diffOnDiffProdDef : Fin (n + n * (k + 1)) → F := fun p => ⟨g p, constantH p⟩
  have htop : IntermediateField.adjoin ℚ (Set.range diffOnDiffProdDef) = ⊤ := by
    apply IntermediateField.map_injective F.val
    rw [IntermediateField.adjoin_map]
    have h_step_hyp_6472 : (F.val : F → K) '' Set.range diffOnDiffProdDef = Set.range g := by
      rw [← Set.range_comp]
      rfl
    rw [h_step_hyp_6472]
    apply SetLike.coe_injective
    rw [IntermediateField.coe_map, IntermediateField.coe_top, Set.image_univ]
    ext x
    constructor
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact y.2
  have hdisc := hC (n + n * (k + 1)) (Module.finrank ℚ F) F rfl diffOnDiffProdDef htop
  have h_log_le_hyp_726 : formHeight diffOnDiffProdDef ≤ Real.log ((B : ℝ) + 1) := by
    rw [← h_step_hyp_59570]
    exact witt_subspace_eq_lem_1016 K _ _ g hB1 hgB
  have h_le_hyp_9172 : (C (n + n * (k + 1)) (Module.finrank ℚ F) : ℝ) ≤ MatrixLinearNs1998 := by
    have : n + n * (k + 1) ≤ k * (k + 2) := by nlinarith
    exact_mod_cast h_eq_hyp_7304 _ this _ h_eq_hyp_4166
  have h_le_hyp_5180 : Real.log |(discr F : ℝ)| ≤ MatrixLinearNs1998 * ((B : ℝ) + 2) := by
    refine hdisc.trans ?_
    calc (C (n + n * (k + 1)) (Module.finrank ℚ F) : ℝ) * (1 + formHeight diffOnDiffProdDef)
        ≤ (C (n + n * (k + 1)) (Module.finrank ℚ F) : ℝ) * ((B : ℝ) + 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ ≤ MatrixLinearNs1998 * ((B : ℝ) + 2) := mul_le_mul_of_nonneg_right h_le_hyp_9172 (by linarith)
  have h_finrank_le_hyp_52 : (A n k (Module.finrank ℚ F) t : ℝ) *
      (1 + coeffSumPolyDef k h_step_hyp_28322 MatrixLinearNs1980 + Real.log |(discr F : ℝ)|) ≤ m := by
    have h_eq_hyp_76 : (A n k (Module.finrank ℚ F) t : ℝ) ≤ CoreArithmeticNs3388 := by exact_mod_cast h_step_hyp_52054 n hnk _ h_eq_hyp_4166
    have hY : 0 ≤ 1 + (k + 1) * ((B : ℝ) + 1) + MatrixLinearNs1998 * ((B : ℝ) + 2) := by positivity
    calc (A n k (Module.finrank ℚ F) t : ℝ) * (1 + coeffSumPolyDef k h_step_hyp_28322 MatrixLinearNs1980 + Real.log |(discr F : ℝ)|)
        ≤ (A n k (Module.finrank ℚ F) t : ℝ) *
            (1 + (k + 1) * ((B : ℝ) + 1) + MatrixLinearNs1998 * ((B : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ ≤ CoreArithmeticNs3388 * (1 + (k + 1) * ((B : ℝ) + 1) + MatrixLinearNs1998 * ((B : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_right h_eq_hyp_76 hY
      _ ≤ m := hm
  have h_mem_hyp_3442 := hA n k (Module.finrank ℚ F) t h2 F rfl h_step_hyp_28322 MatrixLinearNs1980 h_step_hyp_3656 h_nat_deg_hyp_76 m h_finrank_le_hyp_52
    (InfinitePlace.mk (σ.comp (algebraMap F K))) i h_ne_zero_hyp_948
  have hw : ∀ x : F, InfinitePlace.mk (σ.comp (algebraMap F K)) x = ‖σ (algebraMap F K x)‖ :=
    fun x => InfinitePlace.apply _ x
  rw [hw, hw, map_sum] at h_mem_hyp_3442
  have hsum : ∑ j, algebraMap F K ((MatrixLinearNs1980 j).eval (m : F) * h_step_hyp_28322 j ^ m) =
      ∑ j, (P j).eval (m : K) * α j ^ m :=
    Finset.sum_congr rfl fun j _ => by rw [map_mul, map_pow, heval]; rfl
  rw [hsum, map_sum] at h_mem_hyp_3442
  simp only [map_mul, map_pow] at h_mem_hyp_3442
  have h_log_le_hyp_1072 : affineHeight h_step_hyp_28322 ≤ Real.log ((B : ℝ) + 1) :=
    ((log_height_abs_eq_lem F n h_step_hyp_28322).2).trans h_log_le_hyp_992
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)) h_mem_hyp_3442
  have hc : 0 ≤ 1 / ((t : ℝ) + 1) * m := by positivity
  nlinarith

end Arithmetic2.Roth.Positivity
