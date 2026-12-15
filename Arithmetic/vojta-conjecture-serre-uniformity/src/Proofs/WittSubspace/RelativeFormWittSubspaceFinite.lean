import Proofs.WittSubspace.RelativeFormCoreArithmeticModel

noncomputable section
namespace Arithmetic2.RelativeForm
open NumberField Module Arithmetic2.One Arithmetic2.AllDegreesForm
open AbcStatement (ht logarithmicRadical)

namespace WittSubspaceNs700

theorem witt_subspace_finite_lem_4 {A B : Type} (below : A → B) (h_step_hyp_26934 : ∀ v, ∃ t : Finset A, ∀ W, W ∈ t ↔ below W = v)
    {T : Set B} (hT : T.Finite) : (below ⁻¹' T).Finite := by
  refine hT.preimage' fun v _ => ?_
  obtain ⟨t, ht⟩ := h_step_hyp_26934 v
  exact t.finite_toSet.subset fun W hW => (ht W).2 (Set.mem_singleton_iff.1 hW)

theorem log_sum_le_of_fin_place_exp_lem {F : Type} [Field F] [NumberField F] {s : ℕ} (x₀ : F) (hx0 : x₀ ≠ 0) (hx1 : x₀ ≠ 1)
    (IsLogPrimeEqPred : FinitePlace F → ℝ) (P : Fin s → FinitePlace F) (m : Fin s → ℕ) {y : ℝ} (hy : 0 < y)
    (h : y ≤ ∏ a, (Real.exp (IsLogPrimeEqPred (P a)) * min (P a x₀) (P a (1 - x₀))) ^ m a) :
    Real.log y ≤ ∑ a, (m a : ℝ) * (IsLogPrimeEqPred (P a) + Real.log (min (P a x₀) (P a (1 - x₀)))) := by
  have artin_galois_exists_of_submodule_matrix_lem : ∀ a, 0 < min (P a x₀) (P a (1 - x₀)) := fun a =>
    lt_min (FinitePlace.pos_iff.2 hx0) (FinitePlace.pos_iff.2 (sub_ne_zero.2 hx1.symm))
  refine (Real.log_le_log hy h).trans_eq ?_
  rw [Real.log_prod fun a _ => (pow_pos (mul_pos (Real.exp_pos _) (artin_galois_exists_of_submodule_matrix_lem a)) _).ne']
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' (artin_galois_exists_of_submodule_matrix_lem a).ne', Real.log_exp]

theorem log_sum_le_of_inf_place_prod_lem_2 {L : Type} [Field L] (W : InfinitePlace L) {s : ℕ} (c : ℝ) (z : Fin s → L)
    (h_step_hyp_21172 : ∀ a, z a ≠ 0) (matrix_linear_eq_lem_13028 : ∀ a, z a ≠ 1) {y : ℝ} (hy : 0 < y)
    (h : y ≤ c * ∏ a, min (W (z a)) (W (1 - z a))) :
    Real.log y ≤ Real.log c + ∑ a, Real.log (min (W (z a)) (W (1 - z a))) := by
  have artin_galois_exists_of_submodule_matrix_lem : ∀ a, 0 < min (W (z a)) (W (1 - z a)) := fun a =>
    lt_min (InfinitePlace.pos_iff.2 (h_step_hyp_21172 a)) (InfinitePlace.pos_iff.2 (sub_ne_zero.2 (matrix_linear_eq_lem_13028 a).symm))
  have mvpoly_poly_tot_deg_le_lem_206 : 0 < ∏ a, min (W (z a)) (W (1 - z a)) := Finset.prod_pos fun a _ => artin_galois_exists_of_submodule_matrix_lem a
  have hc : c ≠ 0 := by
    rintro rfl
    rw [zero_mul] at h
    linarith
  rw [← Real.log_prod fun a _ => (artin_galois_exists_of_submodule_matrix_lem a).ne', ← Real.log_mul hc mvpoly_poly_tot_deg_le_lem_206.ne']
  exact Real.log_le_log hy h

theorem log_eq_lem_100 (d s : ℕ) : Real.log (s.factorial * (4 * d * 4 ^ d : ℝ) ^ (d * s)) =
    Real.log s.factorial + (d * s : ℝ) * Real.log (4 * d * 4 ^ d) := by
  have deriv_coeff_nat_deg_le_lem_6 : (4 * d * 4 ^ d : ℝ) ^ (d * s) ≠ 0 := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · positivity
  rw [Real.log_mul (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero s)) deriv_coeff_nat_deg_le_lem_6, Real.log_pow]
  push_cast
  ring

end WittSubspaceNs700

theorem witt_subspace_eq_lem_1608 : WittSubspaceNs700 := by
  intro h_step_hyp_55644 h_step_hyp_61058 h_step_hyp_24002 cardDef_78 h_step_hyp_6240 h_step_hyp_9402 h_step_hyp_24030 h_step_hyp_42394 k F ι _ _ _ _ _ d s e x₀ v x V hd hx0 hx1 matrixLinearDef_1242 h_mem_hyp_3662 hsym
  have hyp : IsMatrixPropPred36 k d s e x₀ v x V := ⟨hd, hx0, hx1, matrixLinearDef_1242, h_mem_hyp_3662, hsym⟩
  have h_step_hyp_44144 : ∀ b, ∃ γ, IsMvpolyPolyCoeffEqZeroPred2 (coeffDef_90 k d x₀) (v b) γ := fun b => by
    obtain ⟨γ, hγ⟩ := h_mem_hyp_3662 (Pi.single b 1)
    refine ⟨γ, ?_⟩
    convert hγ using 1
    ext l
    simp [Pi.single_apply]
  have artin_galois_eq_lem_3870 : s ≤ d := by simpa using matrixLinearDef_1242.fintype_card_le_finrank
  obtain ⟨L, _, _, _, ψ, hM, hC⟩ := h_step_hyp_55644 k F d s x₀ v hd matrixLinearDef_1242 h_step_hyp_44144
  have h_step_hyp_39844 : ∀ C : Matrix (Fin s) (Fin s) k,
      matrixDef_786 x₀ ψ (C * v) = algebraMap k L C.det * matrixDef_786 x₀ ψ v := hC
  obtain ⟨S, IsLogPrimeEqPred, hS, hsum, h_step_hyp_15466⟩ := h_step_hyp_24002 k F d x₀ hd hx0 hx1
  have artin_galois_le_lem_3434 : IsFinPlacePropPred8 k d x₀ IsLogPrimeEqPred := h_step_hyp_15466
  choose below m artin_galois_exists_lem_376 h_step_hyp_26934 using fun a : Fin s => (h_step_hyp_61058 F L (ψ a).toRingHom).1
  have h_lt_hyp_1526 : ∀ a W, 0 < m a W ∧ ∀ z, W (ψ a z) = below a W z ^ m a W := artin_galois_exists_lem_376
  obtain ⟨β, hβ⟩ : ∃ β : FinitePlace L → ℝ, ∀ W, β W =
      -∑ a, (m a W : ℝ) * (IsLogPrimeEqPred (below a W) + Real.log (min (below a W x₀) (below a W (1 - x₀)))) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨β', hβ'⟩ : ∃ β' : InfinitePlace L → ℝ, ∀ W, β' W =
      -Real.log (s.factorial * (4 * d * 4 ^ d : ℝ) ^ (d * s)) -
        ∑ a, Real.log (min (W (ψ a x₀)) (W (1 - ψ a x₀))) := ⟨_, fun _ => rfl⟩
  have hfin : (Function.support β).Finite := by
    have hT : ((S : Set (FinitePlace F)) ∪ Function.mulSupport (fun P : FinitePlace F => P x₀) ∪
        Function.mulSupport (fun P : FinitePlace F => P (1 - x₀))).Finite :=
      (S.finite_toSet.union (FinitePlace.hasFiniteMulSupport hx0)).union
        (FinitePlace.hasFiniteMulSupport (sub_ne_zero.2 hx1.symm))
    refine (Set.finite_iUnion fun a => WittSubspaceNs700.witt_subspace_finite_lem_4 (below a)
      (fun w => (h_step_hyp_26934 a w).imp fun _ h => h.1) hT).subset ?_
    intro W hW
    rw [Function.mem_support] at hW
    simp only [Set.mem_iUnion, Set.mem_preimage]
    by_contra hno
    push Not at hno
    refine hW ?_
    rw [hβ, neg_eq_zero]
    refine Finset.sum_eq_zero fun a _ => ?_
    have h := hno a
    simp only [Set.mem_union, Finset.mem_coe, Function.mem_mulSupport, not_or, not_not] at h
    obtain ⟨⟨h_sum_hyp_320, h0⟩, h1⟩ := h
    rw [hS _ h_sum_hyp_320, h0, h1, min_self, Real.log_one]
    simp
  refine h_step_hyp_9402 k L (Fin s) ι x V (matrixDef_786 x₀ ψ v) β β' _ hM hfin (fun C h_step_hyp_13536 => ?_) ?_
  · have coeff_ne_zero_of_val_lem : algebraMap k L C.det * matrixDef_786 x₀ ψ v ≠ 0 := mul_ne_zero ((map_ne_zero _).2 h_step_hyp_13536) hM
    refine ⟨fun w W hW h_step_hyp_7594 => ?_, fun W h_step_hyp_7594 => ?_⟩
    · have h := cardDef_78 k F L ι d s e x₀ v x V ψ IsLogPrimeEqPred W w (fun a => below a W) (fun a => m a W) C hyp artin_galois_le_lem_3434 hW
        (fun a z => (h_lt_hyp_1526 a W).2 z) h_step_hyp_7594
      rw [h_step_hyp_39844] at h
      rw [hβ]
      exact neg_le_neg (WittSubspaceNs700.log_sum_le_of_fin_place_exp_lem x₀ hx0 hx1 IsLogPrimeEqPred _ _ (FinitePlace.pos_iff.2 coeff_ne_zero_of_val_lem) h)
    · have h := h_step_hyp_6240 k F L ι d s e x₀ v x V ψ W C hyp h_step_hyp_7594
      rw [h_step_hyp_39844] at h
      have h' := WittSubspaceNs700.log_sum_le_of_inf_place_prod_lem_2 W _ (fun a => ψ a x₀) (fun a => (map_ne_zero _).2 hx0)
        (fun a h1 => hx1 ((ψ a).toRingHom.injective (by simpa using h1))) (InfinitePlace.pos_iff.2 coeff_ne_zero_of_val_lem) h
      rw [hβ']
      linarith
  · have h_le_hyp_7034 := h_step_hyp_24030 k F L s x₀ ψ IsLogPrimeEqPred S _ below m hx0 hx1 hS hsum h_lt_hyp_1526 h_step_hyp_26934
    have matrix_eq_lem_1888 : ∑ᶠ W, β W = -∑ᶠ W, ∑ a, (m a W : ℝ) *
        (IsLogPrimeEqPred (below a W) + Real.log (min (below a W x₀) (below a W (1 - x₀)))) := by
      simp_rw [hβ]
      exact finsum_neg_distrib _
    have h_step_hyp_6248 : (∑ W : InfinitePlace L, (W.mult : ℝ)) = finrank ℚ L := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    have hinf : ∑ W : InfinitePlace L, (W.mult : ℝ) * β' W =
        -(finrank ℚ L * Real.log (s.factorial * (4 * d * 4 ^ d : ℝ) ^ (d * s))) -
          ∑ W : InfinitePlace L, (W.mult : ℝ) * ∑ a, Real.log (min (W (ψ a x₀)) (W (1 - ψ a x₀))) := by
      simp only [hβ', mul_sub, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib, ← Finset.sum_mul, h_step_hyp_6248]
    have hF : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
    have hL : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 Module.finrank_pos
    have hB : finrank ℚ F * (logarithmicRadical x₀ + discrFinrankLogDef_4 F + 10 * (d + 1) ^ 3) / (finrank ℚ F : ℝ) =
        logarithmicRadical x₀ + discrFinrankLogDef_4 F + 10 * (d + 1) ^ 3 := mul_div_cancel_left₀ _ hF.ne'
    have hc := h_step_hyp_42394 d s artin_galois_eq_lem_3870
    have key : (s * matrixLinearDef_792 x₀ - wittSubspaceDef_38 d : ℝ) ≤
        -(s * (logarithmicRadical x₀ + discrFinrankLogDef_4 F + 10 * (d + 1) ^ 3 + 2 - ht x₀)) -
          Real.log (s.factorial * (4 * d * 4 ^ d : ℝ) ^ (d * s)) := by
      rw [WittSubspaceNs700.log_eq_lem_100, matrixLinearDef_792]
      nlinarith
    rw [hB] at h_le_hyp_7034
    rw [matrix_eq_lem_1888, hinf]
    nlinarith [mul_le_mul_of_nonneg_left key hL.le]

end Arithmetic2.RelativeForm
