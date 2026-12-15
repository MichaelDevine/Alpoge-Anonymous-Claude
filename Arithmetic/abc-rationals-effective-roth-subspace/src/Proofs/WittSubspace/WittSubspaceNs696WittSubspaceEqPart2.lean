import Proofs.MatrixLinear.WittSubspaceNs696ZmodMatrixAbs
import Proofs.CombinatoricsGraph.WittSubspaceNs696CardMem48
import Proofs.WittSubspace.WittSubspaceNs696InfPlaceFinPart3
import Proofs.WittSubspace.WittSubspaceNs696IdealNormIdeal
section
noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2 _root_.NumberField Matrix

set_option maxHeartbeats 1600000 in
theorem witt_subspace_eq_lem_3196 : IsWittSubspaceEqPred1560 := by
  intro IsArtinGaloisEqPred2136 C₃ h_step_hyp_4840 hH hM hE hCB h_step_hyp_44440 h_step_hyp_40914 h_log_height_hyp_58 n R d s u hn K _ _ hd L h₁ hL hh₁ T h_eq_hyp_2504 IsArtinGaloisExistsPred252 h_step_hyp_39358 a b x lam
    artin_galois_exists_of_submodule_matrix_lem h S₀ h_eq_hyp_2056 hb hV k hk schemes_curves_mem_lem_272 val_fld_2332 hG
  classical
  set X := finPlaceDiscrLogDef K h₁ + S₀ with hX
  set PolynomialRingsNs712 : ℝ := (kappa37 IsArtinGaloisEqPred2136 C₃ h_step_hyp_4840 n R d s u : ℝ) with h_mem_hyp_3442
  set h_step_hyp_6260 := IsArtinGaloisEqPred2136 (n.choose k) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u with h_step_hyp_29286
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ d := by
    rw [← hd]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr Module.finrank_pos.ne'
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := by linarith
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := by
    apply Real.log_nonneg
    have : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (discr_ne_zero K)
    rw [← Int.cast_abs]
    exact_mod_cast this
  have val_fld_2864 : 0 ≤ Real.log (finPlaceIdealNormIdealDef_4 T) := by
    apply Real.log_nonneg
    unfold finPlaceIdealNormIdealDef_4
    calc (1 : ℝ) = ∏ v ∈ T, (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun v _ => by
        have : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 0 := by
          rw [Ne, Ideal.absNorm_eq_zero_iff]
          exact v.maximalIdeal.ne_bot
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  have h_eq_zero_hyp_76 : 1 ≤ finPlaceDiscrLogDef K h₁ := by simp only [finPlaceDiscrLogDef]; linarith
  have h_le_hyp_2910 : h₁ ≤ X := by simp only [hX, finPlaceDiscrLogDef]; linarith
  have h_le_hyp_466 : finPlaceDiscrLogDef K h₁ ≤ X := by simp only [hX]; linarith
  have h_le_hyp_5916 : S₀ ≤ X := by simp only [hX]; linarith
  have hX1 : 1 ≤ X := by linarith
  have h_lt_hyp_1176 : (0 : ℝ) ≤ C₃ n R d := Nat.cast_nonneg _
  have h_le_hyp_1614 : (0 : ℝ) ≤ h_step_hyp_4840 n R d := Nat.cast_nonneg _
  have h_le_hyp_10532 : (0 : ℝ) ≤ h_step_hyp_6260 := Nat.cast_nonneg _
  have h_step_hyp_42144 : (1 : ℝ) ≤ n.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h_step_hyp_14068 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have h_step_hyp_54106 : ((C₃ n R d : ℝ) + h_step_hyp_4840 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
      ((n.factorial : ℝ) + 1) * ((s : ℝ) + 1) * (1 + h_step_hyp_6260) ≤ PolynomialRingsNs712 := by
    have hsum : (h_step_hyp_6260 : ℝ) ≤ ∑ j ∈ Finset.range n,
        (IsArtinGaloisEqPred2136 (n.choose j) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ) :=
      Finset.single_le_sum
        (f := fun j => (IsArtinGaloisEqPred2136 (n.choose j) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ))
        (fun _ _ => Nat.cast_nonneg _) (Finset.mem_range.mpr hk)
    have e1 : ((n : ℝ) + 2) ^ 2 ≤ ((n : ℝ) + R + 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc ((C₃ n R d : ℝ) + h_step_hyp_4840 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1) * ((s : ℝ) + 1) * (1 + h_step_hyp_6260)
        ≤ ((C₃ n R d : ℝ) + h_step_hyp_4840 n R d + 1) * ((n : ℝ) + R + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1) * ((s : ℝ) + 1) * (1 + ∑ j ∈ Finset.range n,
            (IsArtinGaloisEqPred2136 (n.choose j) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ)) := by
          gcongr
      _ = PolynomialRingsNs712 := by
          simp only [h_mem_hyp_3442, kappa37]
          push_cast
          ring
  have h_le_hyp_2904 : (1 : ℝ) ≤ (C₃ n R d : ℝ) + h_step_hyp_4840 n R d + 1 := by linarith
  have hP1 : 1 ≤ ((C₃ n R d : ℝ) + h_step_hyp_4840 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) := by
    have h2 : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := one_le_pow₀ (by linarith)
    have h3 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h_le_hyp_2904 h2) h3
  have hs1 : (1 : ℝ) ≤ (s : ℝ) + 1 := by linarith
  have hP2 : 1 ≤ ((C₃ n R d : ℝ) + h_step_hyp_4840 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
      ((n.factorial : ℝ) + 1) := one_le_mul_of_one_le_of_one_le hP1 (by linarith)
  have h_le_hyp_2312 : ((n.factorial : ℝ) + 1) * h_step_hyp_6260 ≤ PolynomialRingsNs712 := by
    refine le_trans ?_ h_step_hyp_54106
    have e2 : 1 ≤ ((C₃ n R d : ℝ) + h_step_hyp_4840 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
        ((s : ℝ) + 1) := one_le_mul_of_one_le_of_one_le hP1 hs1
    calc ((n.factorial : ℝ) + 1) * h_step_hyp_6260 ≤ ((n.factorial : ℝ) + 1) * (1 + h_step_hyp_6260) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (((C₃ n R d : ℝ) + h_step_hyp_4840 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) * ((s : ℝ) + 1)) *
          (((n.factorial : ℝ) + 1) * (1 + h_step_hyp_6260)) := le_mul_of_one_le_left (by positivity) e2
      _ = _ := by ring
  have h_step_hyp_21820 : ((C₃ n R d : ℝ) + h_step_hyp_4840 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
      ((n.factorial : ℝ) + 1) ≤ PolynomialRingsNs712 := by
    refine le_trans ?_ h_step_hyp_54106
    have e2 : 1 ≤ ((s : ℝ) + 1) * (1 + h_step_hyp_6260) := one_le_mul_of_one_le_of_one_le hs1 (by linarith)
    calc ((C₃ n R d : ℝ) + h_step_hyp_4840 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1)
        ≤ (((C₃ n R d : ℝ) + h_step_hyp_4840 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1)) * (((s : ℝ) + 1) * (1 + h_step_hyp_6260)) :=
          le_mul_of_one_le_right (by linarith) e2
      _ = _ := by ring
  have h_step_hyp_48864 : 2 * ((s : ℝ) + 1) * n.factorial * ((C₃ n R d : ℝ) + h_step_hyp_4840 n R d + 1) ≤ PolynomialRingsNs712 := by
    refine le_trans ?_ h_step_hyp_54106
    have t1 : 2 * (n.factorial : ℝ) ≤ ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) * ((n.factorial : ℝ) + 1) *
        (1 + h_step_hyp_6260) := by
      have a1 : (2 : ℝ) ≤ (d : ℝ) + 1 := by linarith
      have a2 : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := one_le_pow₀ (by linarith)
      have a3 : (n.factorial : ℝ) ≤ n.factorial + 1 := by linarith
      have polynomial_rings_le_lem_1128 : (1 : ℝ) ≤ 1 + h_step_hyp_6260 := by linarith
      calc 2 * (n.factorial : ℝ) = 1 * 2 * n.factorial * 1 := by ring
        _ ≤ _ := by gcongr
    calc 2 * ((s : ℝ) + 1) * n.factorial * ((C₃ n R d : ℝ) + h_step_hyp_4840 n R d + 1)
        = (((C₃ n R d : ℝ) + h_step_hyp_4840 n R d + 1) * ((s : ℝ) + 1)) * (2 * n.factorial) := by ring
      _ ≤ (((C₃ n R d : ℝ) + h_step_hyp_4840 n R d + 1) * ((s : ℝ) + 1)) * (((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1) * (1 + h_step_hyp_6260)) := mul_le_mul_of_nonneg_left t1 (by positivity)
      _ = _ := by ring
  have val_fld_2938 : 1 ≤ PolynomialRingsNs712 := le_trans hP2 h_step_hyp_21820
  have hGX : PolynomialRingsNs712 * X ≤ h := hG
  have h_step_hyp_25070 : X ≤ h := le_trans (le_mul_of_one_le_left (by linarith) val_fld_2938) hGX
  have infPlaceFinPlaceDiscrDef : 0 < h := by linarith
  have core_arithmetic_le_lem_1142 : 0 < n := by omega
  have hmono : Monotone lam := artin_galois_exists_of_submodule_matrix_lem.abelian_heights_eq_lem_22
  have hx0 := (artin_galois_exists_of_submodule_matrix_lem.2 ⟨0, core_arithmetic_le_lem_1142⟩).1
  have h_le_hyp_11608 := exp_prop_of_inf_place_fin_place_lem h_step_hyp_44440 hL hh₁ T h_eq_hyp_2504 IsArtinGaloisExistsPred252 h_step_hyp_39358.1 b (h + S₀) hb (x ⟨0, core_arithmetic_le_lem_1142⟩) hx0.1
    (artin_galois_exists_of_submodule_matrix_lem.1.ne_zero _)
  rw [← (artin_galois_exists_of_submodule_matrix_lem.2 ⟨0, core_arithmetic_le_lem_1142⟩).2.1, hd] at h_le_hyp_11608
  have h_exp_lt_hyp_4 : 0 < Real.exp (-(h + S₀)) *
      (((n.factorial : ℝ) * Real.exp (n * h₁)) ^ (d + 1))⁻¹ := by positivity
  have h_lt_hyp_1146 : 0 < lam ⟨0, core_arithmetic_le_lem_1142⟩ := lt_of_lt_of_le h_exp_lt_hyp_4 h_le_hyp_11608
  have h_lt_hyp_1044 : ∀ i, 0 < lam i := fun i =>
    lt_of_lt_of_le h_lt_hyp_1146 (hmono (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)))
  have h_log_le_hyp_378 : 0 ≤ Real.log n.factorial := Real.log_nonneg h_step_hyp_42144
  have h_step_hyp_614 : -(h + S₀) - ((d : ℝ) + 1) * (Real.log n.factorial + n * h₁) ≤
      Real.log (lam ⟨0, core_arithmetic_le_lem_1142⟩) := by
    have := Real.log_le_log h_exp_lt_hyp_4 h_le_hyp_11608
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_inv, Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_exp] at this
    push_cast at this
    linarith
  have h_log_hyp_332 : ∀ i, Real.log (lam ⟨0, core_arithmetic_le_lem_1142⟩) ≤ Real.log (lam i) := fun i =>
    Real.log_le_log h_lt_hyp_1146 (hmono (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)))
  set h_log_sum_eq_hyp := ∑ i, Real.log (lam i) with h_eq_hyp_1042
  have hMk := hM n R d K hd L h₁ hL hh₁ T h_eq_hyp_2504 IsArtinGaloisExistsPred252 h_step_hyp_39358 a b x lam artin_galois_exists_of_submodule_matrix_lem
  rw [Real.log_prod (s := Finset.univ) (f := lam) (fun i _ => (h_lt_hyp_1044 i).ne')] at hMk
  have h_subset_hyp_122 : (d : ℝ) * h_log_sum_eq_hyp + infPlaceSubmoduleLogDef (WittSubspaceNs1120.infPlaceFinPlaceDef_6 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252) a b ≤ C₃ n R d * finPlaceDiscrLogDef K h₁ :=
    (abs_le.mp hMk).2
  have h_le_hyp_7488 : h_log_sum_eq_hyp ≤ R * h + S₀ + C₃ n R d * finPlaceDiscrLogDef K h₁ := by
    have h2 : (C₃ n R d : ℝ) * finPlaceDiscrLogDef K h₁ ≤ d * (C₃ n R d * finPlaceDiscrLogDef K h₁) :=
      le_mul_of_one_le_left (mul_nonneg h_lt_hyp_1176 (by linarith)) core_arithmetic_eq_lem_3242
    have : (d : ℝ) * h_log_sum_eq_hyp ≤ d * (R * h + S₀ + C₃ n R d * finPlaceDiscrLogDef K h₁) := by linarith
    exact le_of_mul_le_mul_left this (by linarith)
  have h_lt_hyp_2130 : k - 1 < n := by omega
  set abelian_heights_eq_lem_3072 := Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, h_lt_hyp_2130⟩) with h_step_hyp_57752
  have h_log_hyp_132 : Real.log (finPlaceIdealNormIdealDef_4 T) / d + h / ((s : ℝ) + 1) ≤ abelian_heights_eq_lem_3072 := val_fld_2332
  have h_step_hyp_27264 : h / ((s : ℝ) + 1) ≤ abelian_heights_eq_lem_3072 := by linarith [div_nonneg val_fld_2864 core_arithmetic_exists_lem_828]
  have h_le_hyp_7016 : 0 ≤ abelian_heights_eq_lem_3072 := le_trans (div_nonneg infPlaceFinPlaceDiscrDef.le (by positivity)) h_step_hyp_27264
  obtain ⟨g, π, h_mem_hyp_3196, h_step_hyp_53890, h_norm_hyp_158⟩ := hE n R d K hd L h₁ hL hh₁ T h_eq_hyp_2504 IsArtinGaloisExistsPred252 h_step_hyp_39358 a b x lam artin_galois_exists_of_submodule_matrix_lem
  have h_exists_hyp_362 : ∀ j, ∃ t : Fin n → K, (∀ i, j ≤ i → t i = 0) ∧ g j = x j + ∑ i, t i • x i :=
    fun j => by
      obtain ⟨t, -, matrix_linear_exists_lem_1318, h_ne_zero_hyp_298⟩ := h_step_hyp_53890 j
      exact ⟨t, matrix_linear_exists_lem_1318, h_ne_zero_hyp_298⟩
  have h_eq_hyp_7372 := matrix_linear_eq_of_sum_lem_64 h_exists_hyp_362 k hk.le
  obtain ⟨ξ, y, h_ne_zero_hyp_416, h_step_hyp_21378, h_step_hyp_44750, h_step_hyp_50086, h_step_hyp_6362⟩ :=
    h_log_height_hyp_58 K n k hk g (lin_indep_prop_lem_14 artin_galois_exists_of_submodule_matrix_lem.1 h_exists_hyp_362)
  have hp1 : 1 ≤ n - k := by omega
  have hkp : k + (n - k) = n := by omega
  have hgint : ∀ j i, IsIntegral ℤ (g j i) := fun j i => (h_mem_hyp_3196 j).1 i
  have h_step_hyp_7018 : ∀ c i, IsIntegral ℤ (y c i) := fun c i => by
    obtain ⟨J, matrix_eq_zero_lem_168, -, hyc⟩ := h_step_hyp_6362 c
    rw [hyc]
    exact det_prop_of_matrix_lem_24 _ fun _ _ => hgint _ _
  let y' : Fin (n.choose (n - k) - 1) → Fin (n.choose (n - k)) → 𝓞 K :=
    fun c i => ⟨y c i, h_step_hyp_7018 c i⟩
  have h_step_hyp_20352 : ∀ r j, IsIntegral ℤ (L r j) := fun r j => (hL r j).1
  have h_eq_hyp_626 : ∀ w, (zmodMatrixAbsDef L (h_eq_hyp_2504 w)).det ≠ 0 := fun w => det_ne_zero_of_lin_indep_matrix_lem_4 (h_step_hyp_39358.1 w)
  have h_step_hyp_52292 : ∀ v ∈ T, (zmodMatrixAbsDef L (IsArtinGaloisExistsPred252 v)).det ≠ 0 :=
    fun v core_arithmetic_eq_lem_15176 => det_ne_zero_of_lin_indep_matrix_lem_4 (h_step_hyp_39358.2 v core_arithmetic_eq_lem_15176)
  let matrixLinearDef_1086 : Finset (Fin n) :=
    Finset.univ.image fun a : Fin (n - k) => (⟨k + a.val, by have := a.isLt; omega⟩ : Fin n)
  let cond : InfinitePlace K → Fin (n.choose (n - k)) → Prop := fun w I =>
    Finset.univ.image (fun a => (π w).symm (matrixDef_912 n (n - k) I a)) = matrixLinearDef_1086
  let rat : ℝ := lam ⟨k - 1, h_lt_hyp_2130⟩ / lam ⟨k, hk⟩
  let F : InfinitePlace K → Fin (n.choose (n - k)) → ℝ := fun w I => if cond w I then rat else 1
  let IsMvpolyPolyCardExistsPred10 : InfinitePlace K → Fin (n.choose (n - k)) → ℝ := fun w I =>
    (n - k).factorial * Real.exp (h_step_hyp_4840 n R d * finPlaceDiscrLogDef K h₁) ^ (n - k) *
      (∏ j, Real.exp (b w (matrixDef_912 n (n - k) I j))) *
      ((∏ j, lam ((π w).symm (matrixDef_912 n (n - k) I j))) * F w I)
  have h_lt_hyp_1316 : 0 < rat := div_pos (h_lt_hyp_1044 _) (h_lt_hyp_1044 _)
  have h_le_hyp_12472 : rat ≤ 1 := (div_le_one (h_lt_hyp_1044 _)).mpr (hmono (Fin.mk_le_mk.mpr (Nat.sub_le k 1)))
  have hF0 : ∀ w I, 0 < F w I := fun w I => by
    simp only [F]
    split_ifs
    · exact h_lt_hyp_1316
    · exact one_pos
  have h_step_hyp_45490 : ∀ w I, 0 < IsMvpolyPolyCardExistsPred10 w I := fun w I => by
    have hP : 0 < ∏ j, lam ((π w).symm (matrixDef_912 n (n - k) I j)) :=
      Finset.prod_pos fun _ _ => h_lt_hyp_1044 _
    exact mul_pos (mul_pos (by positivity) (Finset.prod_pos fun _ _ => Real.exp_pos _))
      (mul_pos hP (hF0 w I))
  have hinj : ∀ (w : InfinitePlace K) (I : Fin (n.choose (n - k))),
      Function.Injective fun a => (π w).symm (matrixDef_912 n (n - k) I a) :=
    fun w I => (π w).symm.injective.comp (inj_le_lem_46 n (n - k) I)
  have hwy : ∀ w I c, w ((matrixMatrixDef_300 (n - k) (zmodMatrixAbsDef L (h_eq_hyp_2504 w)) *ᵥ y c) I) ≤ IsMvpolyPolyCardExistsPred10 w I := by
    intro w I c
    obtain ⟨J, matrix_eq_zero_lem_168, h_step_hyp_35970, hyc⟩ := h_step_hyp_6362 c
    rw [hyc, ← (hCB K n (n - k) (zmodMatrixAbsDef L (h_eq_hyp_2504 w)) (zmodMatrixAbsDef L (h_eq_hyp_2504 w))).2.2]
    have diff_det_eq_of_matrix_lem_6 := h_step_hyp_44440 K w.1 (n - k)
      (Matrix.of fun a b' => (zmodMatrixAbsDef L (h_eq_hyp_2504 w) *ᵥ g (J.orderEmbOfFin matrix_eq_zero_lem_168 b')) (matrixDef_912 n (n - k) I
          a))
      (fun a => Real.exp (b w (matrixDef_912 n (n - k) I a)))
      (fun a => lam ((π w).symm (matrixDef_912 n (n - k) I a))) (fun b' => lam (J.orderEmbOfFin matrix_eq_zero_lem_168 b'))
      (Real.exp (h_step_hyp_4840 n R d * finPlaceDiscrLogDef K h₁))
      (Real.exp_pos _).le (fun _ => (Real.exp_pos _).le) (fun _ => (h_lt_hyp_1044 _).le)
      (fun _ => (h_lt_hyp_1044 _).le) (fun a b' => by
        have h1 := h_norm_hyp_158 w ((π w).symm (matrixDef_912 n (n - k) I a)) (J.orderEmbOfFin matrix_eq_zero_lem_168 b')
        rw [Equiv.apply_symm_apply, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h1
        refine le_of_le_of_eq h1 ?_
        ring)
    have h_step_hyp_62944 : min (∏ a, lam ((π w).symm (matrixDef_912 n (n - k) I a)))
        (∏ b', lam (J.orderEmbOfFin matrix_eq_zero_lem_168 b')) ≤
        (∏ a, lam ((π w).symm (matrixDef_912 n (n - k) I a))) * F w I := by
      by_cases hc : cond w I
      · simp only [F, rat, hc, ↓reduceIte]
        have e1 : ∏ i ∈ Finset.univ.image (fun a => (π w).symm (matrixDef_912 n (n - k) I a)), lam i =
            ∏ a, lam ((π w).symm (matrixDef_912 n (n - k) I a)) :=
          Finset.prod_image fun a _ b' _ hab => hinj w I hab
        have e2 : ∏ i ∈ matrixLinearDef_1086, lam i = ∏ a : Fin (n - k), lam ⟨k + a.val, by have := a.isLt; omega⟩ :=
          Finset.prod_image fun a _ b' _ hab => Fin.ext (by simpa using hab)
        have hc' : Finset.univ.image (fun a => (π w).symm (matrixDef_912 n (n - k) I a)) = matrixLinearDef_1086 := hc
        have key := combinatorics_graph_prop_of_mono_card_lem hkp schemes_curves_mem_lem_272 hp1 lam (fun i => (h_lt_hyp_1044 i).le) hmono J matrix_eq_zero_lem_168
          h_step_hyp_35970
        refine (min_le_right _ _).trans ?_
        rw [← e1, hc', e2, mul_div_assoc', le_div_iff₀ (h_lt_hyp_1044 _)]
        exact le_of_le_of_eq key (mul_comm _ _)
      · simp only [F, hc, ↓reduceIte, mul_one]
        exact min_le_left _ _
    calc w (finrankSubmoduleMatrixDef (fun b' => zmodMatrixAbsDef L (h_eq_hyp_2504 w) *ᵥ g (J.orderEmbOfFin matrix_eq_zero_lem_168 b')) I)
        = w.1 (Matrix.of fun a b' =>
            (zmodMatrixAbsDef L (h_eq_hyp_2504 w) *ᵥ g (J.orderEmbOfFin matrix_eq_zero_lem_168 b')) (matrixDef_912 n (n - k) I a)).det := rfl
      _ ≤ _ := diff_det_eq_of_matrix_lem_6
      _ ≤ IsMvpolyPolyCardExistsPred10 w I := by
        simp only [IsMvpolyPolyCardExistsPred10]
        gcongr
  have h_log_hyp_168 : ∀ w I, Real.log (F w I) ≤ 0 := fun w I => by
    simp only [F]
    split_ifs
    · exact Real.log_nonpos h_lt_hyp_1316.le h_le_hyp_12472
    · simp
  have h_log_hyp_432 : ∀ w I, Real.log (IsMvpolyPolyCardExistsPred10 w I) = Real.log ((n - k).factorial) +
      ((n - k : ℕ) : ℝ) * (h_step_hyp_4840 n R d * finPlaceDiscrLogDef K h₁) + ∑ j, b w (matrixDef_912 n (n - k) I j) +
      ∑ j, Real.log (lam ((π w).symm (matrixDef_912 n (n - k) I j))) + Real.log (F w I) := fun w I => by
    have hf : ((n - k).factorial : ℝ) ≠ 0 := by positivity
    have h_exp_le_hyp_114 : Real.exp (h_step_hyp_4840 n R d * finPlaceDiscrLogDef K h₁) ^ (n - k) ≠ 0 := by positivity
    have hP1 : ∏ j, Real.exp (b w (matrixDef_912 n (n - k) I j)) ≠ 0 :=
      (Finset.prod_pos fun _ _ => Real.exp_pos _).ne'
    have hP2 : ∏ j, lam ((π w).symm (matrixDef_912 n (n - k) I j)) ≠ 0 :=
      (Finset.prod_pos fun _ _ => h_lt_hyp_1044 _).ne'
    simp only [IsMvpolyPolyCardExistsPred10]
    rw [Real.log_mul (mul_ne_zero (mul_ne_zero hf h_exp_le_hyp_114) hP1) (mul_ne_zero hP2 (hF0 w I).ne'),
      Real.log_mul (mul_ne_zero hf h_exp_le_hyp_114) hP1, Real.log_mul hf h_exp_le_hyp_114, Real.log_mul hP2 (hF0 w I).ne',
      Real.log_pow, Real.log_exp,
      Real.log_prod (s := Finset.univ) (f := fun j => Real.exp (b w (matrixDef_912 n (n - k) I j)))
        (fun j _ => (Real.exp_pos _).ne'),
      Real.log_prod (s := Finset.univ) (f := fun j => lam ((π w).symm (matrixDef_912 n (n - k) I j)))
        (fun j _ => (h_lt_hyp_1044 _).ne')]
    simp only [Real.log_exp]
    ring
  have h_sum_hyp_110 : ∀ w, ∑ I, Real.log (F w I) ≤ -abelian_heights_eq_lem_3072 := fun w => by
    let S : Finset (Fin n) := matrixLinearDef_1086.map (π w).toEmbedding
    have h_card_hyp_102 : matrixLinearDef_1086.card = n - k := by
      rw [Finset.card_image_of_injective _ (fun a b' hab => Fin.ext (by simpa using hab))]
      simp
    have hS : S.card = n - k := by simp only [S, Finset.card_map, h_card_hyp_102]
    have hr : matrixDef_912 n (n - k) (cardDef_70 n (n - k) ⟨S, hS⟩) = S.orderEmbOfFin hS := by
      simp [matrixDef_912]
    have hc : cond w (cardDef_70 n (n - k) ⟨S, hS⟩) := by
      show Finset.univ.image
        (fun a => (π w).symm (matrixDef_912 n (n - k) (cardDef_70 n (n - k) ⟨S, hS⟩) a)) = matrixLinearDef_1086
      have e1 : (Finset.univ.image (S.orderEmbOfFin hS)).image (π w).symm =
          Finset.univ.image (fun a => (π w).symm (S.orderEmbOfFin hS a)) := by
        rw [Finset.image_image]
        rfl
      rw [hr, ← e1, Finset.image_orderEmbOfFin_univ]
      simp only [S]
      rw [Finset.map_eq_image, Finset.image_image]
      simp
    obtain ⟨I₀, hI₀⟩ : ∃ I₀, cond w I₀ := ⟨_, hc⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ I₀)]
    have h1 : ∑ I ∈ Finset.univ.erase I₀, Real.log (F w I) ≤ 0 :=
      Finset.sum_nonpos fun I _ => h_log_hyp_168 w I
    have h2 : Real.log (F w I₀) = -abelian_heights_eq_lem_3072 := by
      simp only [F, hI₀, ↓reduceIte, rat, h_step_hyp_57752]
      rw [← inv_div, Real.log_inv]
    linarith
  have h_log_hyp_372 : ∀ w I, ∑ j, Real.log (lam ((π w).symm (matrixDef_912 n (n - k) I j))) ≤
      h_log_sum_eq_hyp - k * Real.log (lam ⟨0, core_arithmetic_le_lem_1142⟩) := fun w I => by
    let S' := Finset.univ.image fun j => (π w).symm (matrixDef_912 n (n - k) I j)
    have h1 : ∑ j, Real.log (lam ((π w).symm (matrixDef_912 n (n - k) I j))) =
        ∑ i ∈ S', Real.log (lam i) :=
      (Finset.sum_image (s := Finset.univ) (f := fun i => Real.log (lam i))
        fun a _ b' _ hab => hinj w I hab).symm
    have hcard : S'.card = n - k := by
      have := Finset.card_image_of_injective (Finset.univ : Finset (Fin (n - k))) (hinj w I)
      simpa using this
    have h2 : ∑ i ∈ S', Real.log (lam i) + ∑ i ∈ S'ᶜ, Real.log (lam i) = h_log_sum_eq_hyp :=
      Finset.sum_add_sum_compl _ _
    have hc : S'ᶜ.card = k := by rw [Finset.card_compl, hcard, Fintype.card_fin]; omega
    have h3 : (k : ℝ) * Real.log (lam ⟨0, core_arithmetic_le_lem_1142⟩) ≤ ∑ i ∈ S'ᶜ, Real.log (lam i) := by
      calc (k : ℝ) * Real.log (lam ⟨0, core_arithmetic_le_lem_1142⟩) = ∑ i ∈ S'ᶜ, Real.log (lam ⟨0, core_arithmetic_le_lem_1142⟩) := by
            rw [Finset.sum_const, hc, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ => h_log_hyp_332 i
    linarith
  have hcast : ((n - k : ℕ) : ℝ) = n - k := by rw [Nat.cast_sub hk.le]
  have h_sum_hyp_50 : ∀ w I, ∑ j, b w (matrixDef_912 n (n - k) I j) ≤ ((n : ℝ) - k) * (h + S₀) := fun w I => by
    calc ∑ j, b w (matrixDef_912 n (n - k) I j) ≤ ∑ j : Fin (n - k), (h + S₀) :=
          Finset.sum_le_sum fun j _ => hb w _
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcast]
  have artin_galois_eq_lem_5610 : Real.log n.factorial ≤ n.factorial := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n.factorial)
    linarith
  have h_log_hyp_314 : Real.log ((n - k).factorial) ≤ Real.log n.factorial :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.sub_le n k))
  have matrix_linear_eq_lem_14132 : (k : ℝ) ≤ n := by exact_mod_cast hk.le
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hCs : (0 : ℝ) ≤ h_step_hyp_4840 n R d * finPlaceDiscrLogDef K h₁ := mul_nonneg h_le_hyp_1614 (by linarith)
  have h_le_hyp_3444 : (0 : ℝ) ≤ C₃ n R d * finPlaceDiscrLogDef K h₁ := mul_nonneg h_lt_hyp_1176 (by linarith)
  have h_log_hyp_24 : ((n : ℝ) + 1) * S₀ + Real.log n.factorial + n * (h_step_hyp_4840 n R d * finPlaceDiscrLogDef K h₁) +
      C₃ n R d * finPlaceDiscrLogDef K h₁ + k * ((d : ℝ) + 1) * (Real.log n.factorial + n * h₁) ≤ h := by
    have r1 : (n : ℝ) * h₁ ≤ n * X := mul_le_mul_of_nonneg_left h_le_hyp_2910 (Nat.cast_nonneg _)
    have core_arithmetic_eq_lem_8902 : (n.factorial : ℝ) ≤ n.factorial * X := le_mul_of_one_le_right (by positivity) hX1
    have witt_subspace_eq_lem_336 : Real.log n.factorial + n * h₁ ≤ (n.factorial + n) * X := by linarith
    have hA : 0 ≤ Real.log n.factorial + n * h₁ := by
      have := mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hh₁
      linarith
    have h_le_hyp_8992 : (k : ℝ) * ((d : ℝ) + 1) ≤ n * ((d : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right matrix_linear_eq_lem_14132 (by linarith)
    have core_arithmetic_exists_lem_182 : (k : ℝ) * ((d : ℝ) + 1) * (Real.log n.factorial + n * h₁) ≤
        n * ((d : ℝ) + 1) * ((n.factorial + n) * X) :=
      le_trans (mul_le_mul_of_nonneg_right h_le_hyp_8992 hA) (mul_le_mul_of_nonneg_left witt_subspace_eq_lem_336 (by positivity))
    have IsConvexMeasureExistsPred82 := combinatorics_graph_le_lem_1928 n d (C₃ n R d) (h_step_hyp_4840 n R d) (by omega)
    have matrix_linear_ne_zero_lem_334 : (n : ℝ) * (h_step_hyp_4840 n R d * finPlaceDiscrLogDef K h₁) ≤ n * (h_step_hyp_4840 n R d * X) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_le_hyp_466 h_le_hyp_1614) (Nat.cast_nonneg _)
    have core_arithmetic_exists_lem_1208 : (C₃ n R d : ℝ) * finPlaceDiscrLogDef K h₁ ≤ C₃ n R d * X := mul_le_mul_of_nonneg_left h_le_hyp_466 h_lt_hyp_1176
    have polynomial_rings_eq_lem_2634 : ((n : ℝ) + 1) * S₀ ≤ ((n : ℝ) + 1) * X := mul_le_mul_of_nonneg_left h_le_hyp_5916 (by
        positivity)
    have h_eq_hyp_4346 : (((n : ℝ) + 1) + n.factorial + n * h_step_hyp_4840 n R d + C₃ n R d +
        n * ((d : ℝ) + 1) * (n.factorial + n)) * X ≤ PolynomialRingsNs712 * X :=
      mul_le_mul_of_nonneg_right (IsConvexMeasureExistsPred82.trans h_step_hyp_21820) (by linarith)
    linarith
  have h_lt_hyp_600 : 0 < ((n : ℝ) + R + 1) * h := mul_pos (by positivity) infPlaceFinPlaceDiscrDef
  have h_log_hyp_214 : ∀ w I, Real.log (IsMvpolyPolyCardExistsPred10 w I) ≤ ((n : ℝ) + R + 1) * h := fun w I => by
    rw [h_log_hyp_432]
    have e2 : ((n - k : ℕ) : ℝ) * (h_step_hyp_4840 n R d * finPlaceDiscrLogDef K h₁) ≤ n * (h_step_hyp_4840 n R d * finPlaceDiscrLogDef K h₁) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n k) hCs
    have core_arithmetic_eq_lem_18972 : (k : ℝ) * (-(Real.log (lam ⟨0, core_arithmetic_le_lem_1142⟩))) ≤
        k * ((h + S₀) + ((d : ℝ) + 1) * (Real.log n.factorial + n * h₁)) :=
      mul_le_mul_of_nonneg_left (by linarith) core_arithmetic_exists_lem_758
    linarith [h_sum_hyp_50 w I, h_log_hyp_372 w I, h_log_hyp_168 w I]
  set J : ℝ := ((n : ℝ) + R + 1) * h with matrix_eq_zero_lem_168
  have h_ideal_ne_zero_hyp : J ≠ 0 := h_lt_hyp_600.ne'
  let c : InfinitePlace K → Fin (n.choose (n - k)) → ℝ := fun w I => Real.log (IsMvpolyPolyCardExistsPred10 w I) / J
  have matrix_linear_eq_lem_5150 : ∀ w I, Real.exp (c w I * J) = IsMvpolyPolyCardExistsPred10 w I := fun w I => by
    simp only [c]
    rw [div_mul_cancel₀ _ h_ideal_ne_zero_hyp, Real.exp_log (h_step_hyp_45490 w I)]
  have hc1 : ∀ w I, c w I ≤ 1 := fun w I => (div_le_one h_lt_hyp_600).mpr (h_log_hyp_214 w I)
  have hper : ∀ w, ∑ I, Real.log (IsMvpolyPolyCardExistsPred10 w I) ≤
      (n.choose (n - k) : ℝ) * (Real.log ((n - k).factorial) +
        ((n - k : ℕ) : ℝ) * (h_step_hyp_4840 n R d * finPlaceDiscrLogDef K h₁)) +
      ((n - 1).choose (n - k - 1) : ℝ) * ∑ r, b w r +
      ((n - 1).choose (n - k - 1) : ℝ) * h_log_sum_eq_hyp - abelian_heights_eq_lem_3072 := fun w => by
    rw [Finset.sum_congr rfl fun I _ => h_log_hyp_432 w I]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have s1 := sum_eq_lem_234 hp1 (b w)
    have matrix_linear_eq_lem_9940 : ∑ r, Real.log (lam ((π w).symm r)) = h_log_sum_eq_hyp :=
      Equiv.sum_comp (π w).symm fun i => Real.log (lam i)
    have s2 : ∑ I : Fin (n.choose (n - k)), ∑ j, Real.log (lam ((π w).symm (matrixDef_912 n (n - k) I
        j))) =
        ((n - 1).choose (n - k - 1) : ℝ) * h_log_sum_eq_hyp := by
      rw [← matrix_linear_eq_lem_9940]
      exact sum_eq_lem_234 hp1 fun r => Real.log (lam ((π w).symm r))
    have := h_sum_hyp_110 w
    linarith
  have h_step_hyp_6248 : ∑ w : InfinitePlace K, (w.mult : ℝ) = d := by
    rw [← hd]
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hm0 : (0 : ℝ) ≤ ((n - 1).choose (n - k - 1) : ℝ) := Nat.cast_nonneg _
  let a' : FinitePlace K → Fin (n.choose (n - k)) → ℕ := fun v I => ∑ j, a v (matrixDef_912 n (n - k) I j)
  have h_sum_hyp_158 : ∑ v ∈ T, ∑ I, (a' v I : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) =
      ((n - 1).choose (n - k - 1) : ℝ) * ∑ v ∈ T, ∑ i, (a v i : ℝ) * Real.log (finPlaceIdealNormIdealDef v) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hs : ∑ I : Fin (n.choose (n - k)), ∑ j, (a v (matrixDef_912 n (n - k) I j) : ℝ) =
        ((n - 1).choose (n - k - 1) : ℝ) * ∑ i, (a v i : ℝ) :=
      sum_eq_lem_234 hp1 fun r => (a v r : ℝ)
    simp only [a', Nat.cast_sum, ← Finset.sum_mul, finPlaceIdealNormIdealDef]
    rw [hs]
    ring
  have h_sum_hyp_260 : (∑ w, ∑ I, (w.mult : ℝ) * c w I) * J =
      ∑ w, (w.mult : ℝ) * ∑ I, Real.log (IsMvpolyPolyCardExistsPred10 w I) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    simp only [c]
    rw [mul_assoc, div_mul_cancel₀ _ h_ideal_ne_zero_hyp]
  have h_sum_hyp_88 : ∑ w, (w.mult : ℝ) * ∑ I, Real.log (IsMvpolyPolyCardExistsPred10 w I) ≤
      (d : ℝ) * ((n.choose (n - k) : ℝ) * (Real.log ((n - k).factorial) +
        ((n - k : ℕ) : ℝ) * (h_step_hyp_4840 n R d * finPlaceDiscrLogDef K h₁)) + ((n - 1).choose (n - k - 1) :
            ℝ) * h_log_sum_eq_hyp - abelian_heights_eq_lem_3072) +
      ((n - 1).choose (n - k - 1) : ℝ) * ∑ w, (w.mult : ℝ) * ∑ r, b w r := by
    have hC : ∀ w : InfinitePlace K, (w.mult : ℝ) * ∑ I, Real.log (IsMvpolyPolyCardExistsPred10 w I) ≤
        (w.mult : ℝ) * ((n.choose (n - k) : ℝ) * (Real.log ((n - k).factorial) +
        ((n - k : ℕ) : ℝ) * (h_step_hyp_4840 n R d * finPlaceDiscrLogDef K h₁)) + ((n - 1).choose (n - k - 1) :
            ℝ) * h_log_sum_eq_hyp - abelian_heights_eq_lem_3072) +
        ((n - 1).choose (n - k - 1) : ℝ) * ((w.mult : ℝ) * ∑ r, b w r) := fun w => by
      have := mul_le_mul_of_nonneg_left (hper w) (Nat.cast_nonneg w.mult : (0 : ℝ) ≤ w.mult)
      linarith
    have hsum := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => hC w
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, h_step_hyp_6248] at hsum
    linarith [hsum]
  have h_eq_hyp_4676 : infPlaceSubmoduleLogDef (WittSubspaceNs1120.infPlaceFinPlaceDef_6 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252) a b = (∑ w, (w.mult : ℝ) * ∑ r, b w r) -
      ∑ v ∈ T, ∑ i, (a v i : ℝ) * Real.log (finPlaceIdealNormIdealDef v) := rfl
  have h_le_hyp_3310 : (n.choose (n - k) : ℝ) * (Real.log ((n - k).factorial) +
      ((n - k : ℕ) : ℝ) * (h_step_hyp_4840 n R d * finPlaceDiscrLogDef K h₁)) ≤ n.factorial * (1 + h_step_hyp_4840 n R d * finPlaceDiscrLogDef K h₁) := by
    have e1 : (n.choose (n - k) * (n - k).factorial : ℝ) ≤ n.factorial := by
      exact_mod_cast combinatorics_graph_le_lem_380 (Nat.sub_le n k)
    have e2 : Real.log ((n - k).factorial) ≤ (n - k).factorial := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n - k).factorial)
      linarith
    have matrix_linear_eq_lem_9940 : ((n - k : ℕ) : ℝ) ≤ (n - k).factorial := by exact_mod_cast Nat.self_le_factorial _
    have val_fld_4070 : (0 : ℝ) ≤ (n.choose (n - k) : ℝ) := Nat.cast_nonneg _
    have matrix_linear_eq_lem_662 : (n.choose (n - k) : ℝ) * Real.log ((n - k).factorial) ≤ n.factorial :=
      le_trans (mul_le_mul_of_nonneg_left e2 val_fld_4070) e1
    have matrix_linear_eq_lem_8308 : (n.choose (n - k) : ℝ) * ((n - k : ℕ) : ℝ) ≤ n.factorial :=
      le_trans (mul_le_mul_of_nonneg_left matrix_linear_eq_lem_9940 val_fld_4070) e1
    have core_arithmetic_eq_lem_18972 : (n.choose (n - k) : ℝ) * ((n - k : ℕ) : ℝ) * (h_step_hyp_4840 n R d * finPlaceDiscrLogDef K h₁) ≤
        n.factorial * (h_step_hyp_4840 n R d * finPlaceDiscrLogDef K h₁) := mul_le_mul_of_nonneg_right matrix_linear_eq_lem_8308 hCs
    linarith
  have h_step_hyp_34698 : ((n - 1).choose (n - k - 1) : ℝ) ≤ n.factorial := by
    have e1 : (n - 1).choose (n - k - 1) * (n - k - 1).factorial ≤ (n - 1).factorial :=
      combinatorics_graph_le_lem_380 (by omega)
    have e2 : (n - 1).choose (n - k - 1) ≤ (n - 1).factorial :=
      le_trans (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)) e1
    have matrix_linear_eq_lem_9940 : (n - 1).factorial ≤ n.factorial := Nat.factorial_le (Nat.sub_le n 1)
    exact_mod_cast e2.trans matrix_linear_eq_lem_9940
  have hW : 2 * ((s : ℝ) + 1) * ((d : ℝ) * ((n.choose (n - k) : ℝ) *
      (Real.log ((n - k).factorial) + ((n - k : ℕ) : ℝ) * (h_step_hyp_4840 n R d * finPlaceDiscrLogDef K h₁))) +
      ((n - 1).choose (n - k - 1) : ℝ) * (C₃ n R d * finPlaceDiscrLogDef K h₁)) ≤ d * h := by
    have e1 : (d : ℝ) * ((n.choose (n - k) : ℝ) *
        (Real.log ((n - k).factorial) + ((n - k : ℕ) : ℝ) * (h_step_hyp_4840 n R d * finPlaceDiscrLogDef K h₁))) +
        ((n - 1).choose (n - k - 1) : ℝ) * (C₃ n R d * finPlaceDiscrLogDef K h₁) ≤
        d * (n.factorial * (((C₃ n R d : ℝ) + h_step_hyp_4840 n R d + 1) * X)) := by
      have f1 := mul_le_mul_of_nonneg_left h_le_hyp_3310 core_arithmetic_exists_lem_828
      have f2 : ((n - 1).choose (n - k - 1) : ℝ) * (C₃ n R d * finPlaceDiscrLogDef K h₁) ≤
          n.factorial * (C₃ n R d * finPlaceDiscrLogDef K h₁) := mul_le_mul_of_nonneg_right h_step_hyp_34698 h_le_hyp_3444
      have linear_recurrence_eq_lem_228 : (n.factorial : ℝ) * (C₃ n R d * finPlaceDiscrLogDef K h₁) ≤
          d * (n.factorial * (C₃ n R d * finPlaceDiscrLogDef K h₁)) :=
        le_mul_of_one_le_left (mul_nonneg (by positivity) h_le_hyp_3444) core_arithmetic_eq_lem_3242
      have linear_recurrence_eq_lem_836 : 1 + h_step_hyp_4840 n R d * finPlaceDiscrLogDef K h₁ + C₃ n R d * finPlaceDiscrLogDef K h₁ ≤
          ((C₃ n R d : ℝ) + h_step_hyp_4840 n R d + 1) * X := by
        linarith [mul_le_mul_of_nonneg_left h_le_hyp_466 h_le_hyp_1614, mul_le_mul_of_nonneg_left h_le_hyp_466 h_lt_hyp_1176]
      have linear_recurrence_eq_lem_360 : (d : ℝ) * (n.factorial * (1 + h_step_hyp_4840 n R d * finPlaceDiscrLogDef K h₁ + C₃ n R d * finPlaceDiscrLogDef K h₁)) ≤
          d * (n.factorial * (((C₃ n R d : ℝ) + h_step_hyp_4840 n R d + 1) * X)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left linear_recurrence_eq_lem_836 (by positivity)) core_arithmetic_exists_lem_828
      linarith
    have e2 : 2 * ((s : ℝ) + 1) * (d * (n.factorial * (((C₃ n R d : ℝ) + h_step_hyp_4840 n R d + 1) * X))) ≤
        d * (PolynomialRingsNs712 * X) := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_step_hyp_48864 (by
          linarith : (0 : ℝ) ≤ X))
        core_arithmetic_exists_lem_828
      linarith
    have matrix_linear_eq_lem_9940 : (d : ℝ) * (PolynomialRingsNs712 * X) ≤ d * h := mul_le_mul_of_nonneg_left hGX core_arithmetic_exists_lem_828
    have e0 : 0 ≤ 2 * ((s : ℝ) + 1) := by positivity
    linarith [mul_le_mul_of_nonneg_left e1 e0]
  have h_eq_hyp_1460 : ((2 * (n + R + 1) * (s + 1) - 1 : ℕ) : ℝ) + 1 =
      2 * ((n : ℝ) + R + 1) * ((s : ℝ) + 1) := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (by positivity))]
    push_cast
    ring
  have h_step_hyp_2206 : (∑ w, ∑ I, (w.mult : ℝ) * c w I) * J -
      ∑ v ∈ T, ∑ I, (a' v I : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) +
        Real.log (finPlaceIdealNormIdealDef_4 T) ≤
      -((d : ℝ) * J / (((2 * (n + R + 1) * (s + 1) - 1 : ℕ) : ℝ) + 1)) := by
    rw [h_sum_hyp_260, h_sum_hyp_158, h_eq_hyp_1460]
    have hJt : (d : ℝ) * J / (2 * ((n : ℝ) + R + 1) * ((s : ℝ) + 1)) =
        d * h / (2 * ((s : ℝ) + 1)) := by
      rw [matrix_eq_zero_lem_168]
      have : ((n : ℝ) + R + 1) ≠ 0 := by positivity
      field_simp
    rw [hJt]
    have h_ne_zero_hyp_1960 : (0 : ℝ) < 2 * ((s : ℝ) + 1) := by positivity
    have g1 : (d : ℝ) * ((n.choose (n - k) : ℝ) *
        (Real.log ((n - k).factorial) + ((n - k : ℕ) : ℝ) * (h_step_hyp_4840 n R d * finPlaceDiscrLogDef K h₁))) +
        ((n - 1).choose (n - k - 1) : ℝ) * (C₃ n R d * finPlaceDiscrLogDef K h₁) ≤
        d * h / (2 * ((s : ℝ) + 1)) := by
      rw [le_div_iff₀ h_ne_zero_hyp_1960]
      linarith
    have g2 : (d : ℝ) * h / ((s : ℝ) + 1) + Real.log (finPlaceIdealNormIdealDef_4 T) ≤ d * abelian_heights_eq_lem_3072 := by
      have e1 := mul_le_mul_of_nonneg_left h_log_hyp_132 core_arithmetic_exists_lem_828
      have e2 : (d : ℝ) * (Real.log (finPlaceIdealNormIdealDef_4 T) / d) = Real.log (finPlaceIdealNormIdealDef_4 T) := by
        field_simp
      rw [mul_add, e2, ← mul_div_assoc] at e1
      linarith
    have coreArithmeticDef_2204 : (d : ℝ) * h / (2 * ((s : ℝ) + 1)) = (d : ℝ) * h / ((s : ℝ) + 1) / 2 := by
      field_simp
    have artin_galois_eq_lem_10278 := mul_le_mul_of_nonneg_left h_subset_hyp_122 hm0
    rw [h_eq_hyp_4676] at artin_galois_eq_lem_10278
    linarith [h_sum_hyp_88, g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278]
  have hvol : (∑ w, ∑ I, (w.mult : ℝ) * c w I) * J - finPlaceIdealNormIdealDef_10 T a' ≤
      -((d : ℝ) * J / (((2 * (n + R + 1) * (s + 1) - 1 : ℕ) : ℝ) + 1)) := by
    have := ideal_norm_ideal_le_of_fin_place_lem_46 T a'
    linarith
  have hfin : ∀ v ∈ T, ∀ (I : Fin (n.choose (n - k))) (c' : Fin (n.choose (n - k) - 1)),
      v (finPlaceMatrixSumDef (matrixDef_608 L h_step_hyp_20352 (n - k)) (finFunctionFinEquiv (IsArtinGaloisExistsPred252 v)) I
        fun j => ((y' c' j : 𝓞 K) : K)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a' v I)⁻¹ := by
    intro v core_arithmetic_eq_lem_15176 I c'
    rw [matrix_linear_eq_of_det_lem_4 hCB L h_step_hyp_20352 (n - k) (IsArtinGaloisExistsPred252 v) (h_step_hyp_52292 v core_arithmetic_eq_lem_15176)]
    obtain ⟨J, matrix_eq_zero_lem_168, -, hyc⟩ := h_step_hyp_6362 c'
    change v ((matrixMatrixDef_300 (n - k) (zmodMatrixAbsDef L (IsArtinGaloisExistsPred252 v)) *ᵥ y c') I) ≤ _
    rw [hyc, ← (hCB K n (n - k) (zmodMatrixAbsDef L (IsArtinGaloisExistsPred252 v)) (zmodMatrixAbsDef L (IsArtinGaloisExistsPred252 v))).2.2]
    have diff_det_eq_of_matrix_lem_6 := h_step_hyp_40914 K v.1 (fun p q => FinitePlace.add_le v p q) (n - k)
      (Matrix.of fun i b' => (zmodMatrixAbsDef L (IsArtinGaloisExistsPred252 v) *ᵥ g (J.orderEmbOfFin matrix_eq_zero_lem_168 b')) (matrixDef_912 n (n - k) I
          i))
      (fun i => finPlaceIdealNormIdealDef v ^ (-(a v (matrixDef_912 n (n - k) I i) : ℤ)))
      (fun i b' => (h_mem_hyp_3196 (J.orderEmbOfFin matrix_eq_zero_lem_168 b')).2 v core_arithmetic_eq_lem_15176 _)
    calc v (finrankSubmoduleMatrixDef (fun b' => zmodMatrixAbsDef L (IsArtinGaloisExistsPred252 v) *ᵥ g (J.orderEmbOfFin matrix_eq_zero_lem_168 b')) I)
        = v.1 (Matrix.of fun i b' =>
            (zmodMatrixAbsDef L (IsArtinGaloisExistsPred252 v) *ᵥ g (J.orderEmbOfFin matrix_eq_zero_lem_168 b')) (matrixDef_912 n (n - k) I i)).det := rfl
      _ ≤ _ := diff_det_eq_of_matrix_lem_6
      _ = ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a' v I)⁻¹ := by
        simp only [finPlaceIdealNormIdealDef, _root_.zpow_neg, _root_.zpow_natCast, a']
        rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
  have h_finrank_le_hyp_52 : (IsArtinGaloisEqPred2136 (n.choose (n - k)) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ) *
      finPlaceDiscrLogDef_2 (matrixDef_608 L h_step_hyp_20352 (n - k)) ≤ J := by
    have h_step_hyp_45044 : (IsArtinGaloisEqPred2136 (n.choose (n - k)) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ) = h_step_hyp_6260 := by
      rw [Nat.choose_symm hk.le]
    rw [h_step_hyp_45044]
    have hB : matrixMatrixDef_218 (matrixDef_608 L h_step_hyp_20352 (n - k)) ≤ (n - k).factorial * Real.exp ((n - k : ℕ) *
        h₁) :=
      exp_le_lem_86 hL hh₁ (n - k)
    have hB1 : 1 ≤ matrixMatrixDef_218 (matrixDef_608 L h_step_hyp_20352 (n - k)) := le_max_left _ _
    have h_log_le_hyp_1030 : Real.log (matrixMatrixDef_218 (matrixDef_608 L h_step_hyp_20352 (n - k))) ≤
        Real.log ((n - k).factorial) + ((n - k : ℕ) : ℝ) * h₁ := by
      have := Real.log_le_log (by linarith) hB
      rw [Real.log_mul (by positivity) (by positivity), Real.log_exp] at this
      exact this
    have hpn : ((n - k : ℕ) : ℝ) * h₁ ≤ n * X :=
      mul_le_mul (by exact_mod_cast Nat.sub_le n k) h_le_hyp_2910 hh₁ (Nat.cast_nonneg _)
    have submodule_le_lem_172 : (n : ℝ) ≤ n.factorial := by exact_mod_cast Nat.self_le_factorial n
    have h_step_hyp_32114 : finPlaceDiscrLogDef_2 (matrixDef_608 L h_step_hyp_20352 (n - k)) ≤ 2 * ((n.factorial : ℝ) + 1) * X := by
      unfold finPlaceDiscrLogDef_2
      have core_arithmetic_eq_lem_8902 : (n.factorial : ℝ) ≤ n.factorial * X := le_mul_of_one_le_right (by positivity) hX1
      have h_le_hyp_9824 : (n : ℝ) * X ≤ n.factorial * X := mul_le_mul_of_nonneg_right submodule_le_lem_172 (by linarith)
      have core_arithmetic_exists_lem_160 : 1 + Real.log |(discr K : ℝ)| ≤ X := by
        simp only [hX, finPlaceDiscrLogDef]
        linarith
      linarith
    calc (h_step_hyp_6260 : ℝ) * finPlaceDiscrLogDef_2 (matrixDef_608 L h_step_hyp_20352 (n - k)) ≤ h_step_hyp_6260 * (2 * ((n.factorial : ℝ) + 1) * X) :=
          mul_le_mul_of_nonneg_left h_step_hyp_32114 h_le_hyp_10532
      _ = 2 * (((n.factorial : ℝ) + 1) * h_step_hyp_6260) * X := by ring
      _ ≤ 2 * PolynomialRingsNs712 * X := by
          have := mul_le_mul_of_nonneg_right h_le_hyp_2312 (show (0 : ℝ) ≤ X by linarith)
          linarith
      _ ≤ 2 * h := by linarith
      _ ≤ J := by
          rw [matrix_eq_zero_lem_168]
          have : (2 : ℝ) ≤ (n : ℝ) + R + 1 := by
            have : (2 : ℝ) ≤ n := by exact_mod_cast hn
            linarith
          exact mul_le_mul_of_nonneg_right this infPlaceFinPlaceDiscrDef.le
  have hres := hH (n.choose (n - k)) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u (combinatorics_graph_exists_lem_496 hk
      schemes_curves_mem_lem_272)
    K hd (matrixDef_608 L h_step_hyp_20352 (n - k)) (det_ne_zero_lem_26 L h_step_hyp_20352 (n - k)) T
    (fun w => finFunctionFinEquiv (h_eq_hyp_2504 w)) (fun v => finFunctionFinEquiv (IsArtinGaloisExistsPred252 v)) y' h_step_hyp_44750 c a' J hc1
    (fun w I c' => by
      rw [matrix_linear_eq_lem_5150, matrix_linear_eq_of_det_lem_4 hCB L h_step_hyp_20352 (n - k) (h_eq_hyp_2504 w) (h_eq_hyp_626 w)]
      exact hwy w I c')
    hfin hvol h_finrank_le_hyp_52 ξ h_ne_zero_hyp_416 h_step_hyp_50086
  rw [h_step_hyp_21378, h_eq_hyp_7372] at hres
  exact hres
end ExplicitBounds.WittSubspaceNs696
