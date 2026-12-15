import Proofs.WittSubspace.RelativeFormCoreArithmeticModelPart2

noncomputable section
namespace Arithmetic2.RelativeForm
open NumberField Module Arithmetic2.One Arithmetic2.AllDegreesForm
open AbcStatement (ht logarithmicRadical)

namespace WittSubspaceNs700

theorem witt_subspace_finite_lem_4 {A B : Type} (below : A → B)
    (h_step_hyp_26934 : ∀ v, ∃ t : Finset A, ∀ W, W ∈ t ↔ below W = v)
    {T : Set B} (hT : T.Finite) : (below ⁻¹' T).Finite := by
  refine hT.preimage' fun v _ => ?_
  obtain ⟨t, ht⟩ := h_step_hyp_26934 v
  exact t.finite_toSet.subset fun W hW => (ht W).2 (Set.mem_singleton_iff.1 hW)

theorem log_sum_le_of_fin_place_exp_lem {F : Type} [Field F] [NumberField F] {s : ℕ} (x₀ : F) (hx0 : x₀ ≠ 0)
    (hx1 : x₀ ≠ 1)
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
  intro h_step_hyp_55644 h_step_hyp_61058 h_step_hyp_24002 cardDef_78 h_step_hyp_6240 h_step_hyp_9402 h_step_hyp_24030 h_step_hyp_42394 k F ι _ _ _ _ _ d s e x₀ v x V hd hx0 hx1
      matrixLinearDef_1242 h_mem_hyp_3662 hsym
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
  · have coeff_ne_zero_of_val_lem : algebraMap k L C.det * matrixDef_786 x₀ ψ v ≠ 0 :=
        mul_ne_zero ((map_ne_zero _).2 h_step_hyp_13536) hM
    refine ⟨fun w W hW h_step_hyp_7594 => ?_, fun W h_step_hyp_7594 => ?_⟩
    · have h := cardDef_78 k F L ι d s e x₀ v x V ψ IsLogPrimeEqPred W w (fun a => below a W)
          (fun a => m a W) C hyp artin_galois_le_lem_3434 hW
        (fun a z => (h_lt_hyp_1526 a W).2 z) h_step_hyp_7594
      rw [h_step_hyp_39844] at h
      rw [hβ]
      exact neg_le_neg (WittSubspaceNs700.log_sum_le_of_fin_place_exp_lem x₀ hx0 hx1 IsLogPrimeEqPred _ _ (FinitePlace.pos_iff.2 coeff_ne_zero_of_val_lem) h)
    · have h := h_step_hyp_6240 k F L ι d s e x₀ v x V ψ W C hyp h_step_hyp_7594
      rw [h_step_hyp_39844] at h
      have h' := WittSubspaceNs700.log_sum_le_of_inf_place_prod_lem_2 W _ (fun a => ψ a x₀) (fun a => (map_ne_zero _).2 hx0)
        (fun a h1 => hx1 ((ψ a).toRingHom.injective (by simpa using h1)))
            (InfinitePlace.pos_iff.2 coeff_ne_zero_of_val_lem) h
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
          ∑ W : InfinitePlace L, (W.mult : ℝ) * ∑ a,
              Real.log (min (W (ψ a x₀)) (W (1 - ψ a x₀))) := by
      simp only [hβ', mul_sub, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib,
          ← Finset.sum_mul, h_step_hyp_6248]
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

end

noncomputable section
namespace Arithmetic2.RelativeForm
open Arithmetic2.One

namespace CoreArithmeticNs3678

theorem log_le_lem_1024 {d : ℕ} (hd : 1 ≤ d) : Real.log (4 * d * 4 ^ d) ≤ 5 * d := by
  have h4 : Real.log 4 ≤ 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [this]
    linarith [Real.log_two_lt_d9]
  have core_arithmetic_exists_lem_828 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]
  have := Real.log_le_self (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have h_eq_hyp_1048 : (d : ℝ) * Real.log 4 ≤ d * 2 := mul_le_mul_of_nonneg_left h4 core_arithmetic_exists_lem_828.le
  linarith

theorem log_le_lem_1568 {d : ℕ} (hd : 1 ≤ d) : 0 ≤ Real.log (4 * d * 4 ^ d) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have : (1 : ℝ) ≤ 4 ^ d := one_le_pow₀ (by norm_num)
  exact Real.log_nonneg (by nlinarith)

theorem abelian_heights_le_lem_600 {d : ℕ} : d * (2 + 10 * (d + 1) ^ 3 + 5 * d ^ 2) + d.factorial ≤
    (d + 3).factorial ^ 6 := by
  have h_le_hyp_14256 : 6 ≤ (d + 3).factorial := by
    have := Nat.factorial_le (show 3 ≤ d + 3 by omega)
    rwa [show Nat.factorial 3 = 6 by rfl] at this
  have h_le_hyp_7720 : d + 1 ≤ (d + 3).factorial := (by omega : d + 1 ≤ d + 3).trans (Nat.self_le_factorial _)
  have hfN : d.factorial ≤ (d + 3).factorial := Nat.factorial_le (by omega)
  generalize (d + 3).factorial = N at h_le_hyp_14256 h_le_hyp_7720 hfN ⊢
  have witt_subspace_eq_lem_336 : (d + 1) ^ 3 ≤ N ^ 3 := Nat.pow_le_pow_left h_le_hyp_7720 3
  have core_arithmetic_exists_lem_182 : d ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have matrix_linear_ne_zero_lem_334 : 2 + 10 * (d + 1) ^ 3 + 5 * d ^ 2 ≤ 17 * N ^ 3 := by
    have : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ (by omega)
    have : N ^ 2 ≤ N ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have core_arithmetic_exists_lem_1208 : d * (2 + 10 * (d + 1) ^ 3 + 5 * d ^ 2) ≤ N * (17 * N ^ 3) :=
    Nat.mul_le_mul (by omega) matrix_linear_ne_zero_lem_334
  have polynomial_rings_eq_lem_2634 : N ≤ N ^ 4 := Nat.le_self_pow (by norm_num) N
  have core_arithmetic_eq_lem_8902 : 18 * N ^ 4 ≤ N ^ 6 := by
    calc 18 * N ^ 4 ≤ (N * N) * N ^ 4 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = N ^ 6 := by ring
  have e : N * (17 * N ^ 3) = 17 * N ^ 4 := by ring
  omega

end CoreArithmeticNs3678

open CoreArithmeticNs3678 in
theorem abs_eq_zero_lem_330 : CoreArithmeticNs3678 := by
  intro d s hs
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain rfl : s = 0 := by omega
    simp [wittSubspaceDef_38]
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs' : (s : ℝ) ≤ d := by exact_mod_cast hs
  have hK := log_le_lem_1024 hd
  have hK0 := log_le_lem_1568 hd
  have hA : 2 + 10 * ((d : ℝ) + 1) ^ 3 + d * Real.log (4 * d * 4 ^ d) ≤
      2 + 10 * ((d : ℝ) + 1) ^ 3 + 5 * d ^ 2 := by
    have := mul_le_mul_of_nonneg_left hK (by linarith : (0 : ℝ) ≤ d)
    nlinarith
  have h_ne_zero_hyp_1368 : 0 ≤ 2 + 10 * ((d : ℝ) + 1) ^ 3 + d * Real.log (4 * d * 4 ^ d) :=
    add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg d) hK0)
  have a1 := mul_le_mul hs' hA h_ne_zero_hyp_1368 (by linarith)
  have hfac : Real.log s.factorial ≤ d.factorial := by
    refine (Real.log_le_self (Nat.cast_nonneg _)).trans ?_
    exact_mod_cast Nat.factorial_le hs
  have key : ((d * (2 + 10 * (d + 1) ^ 3 + 5 * d ^ 2) + d.factorial : ℕ) : ℝ) ≤
      (wittSubspaceDef_38 d : ℝ) := by
    unfold wittSubspaceDef_38
    exact_mod_cast abelian_heights_le_lem_600
  push_cast at key
  linarith

end Arithmetic2.RelativeForm

end

noncomputable section
namespace Arithmetic2.RelativeForm
open NumberField Module IsDedekindDomain
open AbcStatement (logarithmicRadical)

variable {F : Type} [Field F] [NumberField F]

private theorem ideal_val_iff_of_fin_place_lem_20 (P : FinitePlace F) (x : F) :
    P x = 1 ↔ P.maximalIdeal.valuation F x = 1 := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding,
      NumberField.HeightOneSpectrum.adicAbv_def, NNReal.coe_eq_one]
  exact WithZeroMulInt.toNNReal_eq_one_iff _ (NumberField.HeightOneSpectrum.absNorm_ne_zero _)
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _).ne'

private theorem ideal_val_iff_of_fin_place_lem_4 (P : FinitePlace F) (x₀ : F) :
    ¬ (P x₀ = 1 ∧ P (1 - x₀) = 1) ↔
      (P.maximalIdeal.valuation F x₀ ≠ 1 ∨ P.maximalIdeal.valuation F (x₀ - 1) ≠ 1) := by
  rw [ideal_val_iff_of_fin_place_lem_20, ideal_val_iff_of_fin_place_lem_20, Valuation.map_sub_swap]
  tauto

private theorem prime_spectrum_val_abs_ne_lem_4 {x₀ : F} (hx0 : x₀ ≠ 0) (hx1 : x₀ ≠ 1) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F x₀ ≠ 1 ∨ v.valuation F (x₀ - 1) ≠ 1}.Finite := by
  have h1 : (1 - x₀) ≠ 0 := sub_ne_zero.2 (Ne.symm hx1)
  have hfin := (FinitePlace.hasFiniteMulSupport hx0).union (FinitePlace.hasFiniteMulSupport h1)
  refine (hfin.preimage (fun a _ b _ h => FinitePlace.mk_eq_iff.1 h)).subset fun v core_arithmetic_eq_lem_15176 => ?_
  have := (ideal_val_iff_of_fin_place_lem_4 (FinitePlace.mk v) x₀).2 (by rwa [FinitePlace.maximalIdeal_mk])
  simp only [Set.mem_preimage, Set.mem_union, Function.mem_mulSupport]
  tauto

private theorem ideal_norm_ideal_le_of_fin_place_lem_12 {x₀ : F} (hx0 : x₀ ≠ 0) (hx1 : x₀ ≠ 1) (T : Finset (FinitePlace F)) :
    ∑ P ∈ T.filter (fun P => ¬ (P x₀ = 1 ∧ P (1 - x₀) = 1)),
      Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) ≤ finrank ℚ F * logarithmicRadical x₀ := by
  classical
  have hS := prime_spectrum_val_abs_ne_lem_4 hx0 hx1
  have hd : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast (finrank_pos (R := ℚ) (M := F)).ne'
  have e : (finrank ℚ F : ℝ) * logarithmicRadical x₀ = ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) |
      v.valuation F x₀ ≠ 1 ∨ v.valuation F (x₀ - 1) ≠ 1}, Real.log (Ideal.absNorm v.asIdeal) := by
    rw [AbcStatement.logarithmicRadical, mul_div_cancel₀ _ hd]
    rfl
  rw [e, finsum_mem_eq_finite_toFinset_sum _ hS]
  calc _ = ∑ v ∈ (T.filter fun P => ¬ (P x₀ = 1 ∧ P (1 - x₀) = 1)).image FinitePlace.maximalIdeal,
        Real.log (Ideal.absNorm v.asIdeal) :=
        (Finset.sum_image fun a _ b _ h => FinitePlace.maximalIdeal_injective h).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun v core_arithmetic_eq_lem_15176 => ?_) fun v _ _ =>
        Real.log_natCast_nonneg _
  obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 core_arithmetic_eq_lem_15176
  rw [Set.Finite.mem_toFinset]
  exact (ideal_val_iff_of_fin_place_lem_4 P x₀).1 (Finset.mem_filter.1 hP).2

theorem witt_subspace_eq_lem_2830 : IsWittSubspaceEqPred122 := by
  intro hR k F _ _ _ _ _ d x₀ e s hx0 hx1 he
  classical
  set T := s.filter (fun P => P (d.factorial : F) = 1)
  have hT : ∀ P ∈ T, P (d.factorial : F) = 1 := fun P hP => (Finset.mem_filter.1 hP).2
  clear_value T
  have h1 := hR k F T e fun P _ => he P
  have h2 := ideal_norm_ideal_le_of_fin_place_lem_12 hx0 hx1 T
  have h3 : ∑ P ∈ T, idealNormIdealLogDef_4 d x₀ e P = ∑ P ∈ T,
      ((e P : ℝ) - 1) * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) +
      ∑ P ∈ T.filter (fun P => ¬ (P x₀ = 1 ∧ P (1 - x₀) = 1)),
        Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) := by
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun P hP => ?_
    unfold idealNormIdealLogDef_4
    split_ifs with hd hc <;> first | exact absurd (hT P hP) hd | ring
  rw [h3]
  linarith

end Arithmetic2.RelativeForm

end
