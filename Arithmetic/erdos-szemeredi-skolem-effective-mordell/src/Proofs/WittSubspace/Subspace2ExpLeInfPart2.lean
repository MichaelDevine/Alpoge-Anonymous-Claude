module
public import Proofs.WittSubspace.WittSubspaceNs172AbsSumExists
public import Proofs.CoreArithmetic.Subspace2Kappa32

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField Matrix WittSubspaceNs172

namespace WittSubspaceNs172

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem exp_le_of_inf_place_lem_12 (A : WittSubspaceNs1120 K n) (b : InfinitePlace K → Fin n → ℝ) (z : Fin n → K)
    (w : InfinitePlace K) (i : Fin n) :
    Real.exp (-b w i) * w ((A.inf w *ᵥ z) i) ≤ infPlaceFinPlaceExpDef A b z :=
  le_ciSup_of_le (Finite.bddAbove_range _) w
    (le_ciSup (f := fun i => Real.exp (-b w i) * w ((A.inf w *ᵥ z) i)) (Finite.bddAbove_range _) i)

theorem witt_subspace_le_of_inf_place_lem_2 (A : WittSubspaceNs1120 K n) (b : InfinitePlace K → Fin n → ℝ) (z : Fin n → K) :
    0 ≤ infPlaceFinPlaceExpDef A b z :=
  Real.iSup_nonneg fun w => Real.iSup_nonneg fun i =>
    mul_nonneg (Real.exp_pos _).le (by rw [← InfinitePlace.norm_embedding_eq]; exact norm_nonneg _)

theorem witt_subspace_le_of_inf_place_fin_place_lem_2 {A : WittSubspaceNs1120 K n} {a : FinitePlace K → Fin n → ℕ}
    {b : InfinitePlace K → Fin n → ℝ} {x : Fin n → Fin n → K} {lam : Fin n → ℝ}
    (hx : WittSubspaceNs322 A a b x lam) {l l' : Fin n} (h : l ≤ l') : lam l ≤ lam l' := by
  rcases h.lt_or_eq with h | rfl
  · have hnot : x l' ∉ complex_analytic_mem_lem x l.val :=
      hx.1.notMem_span_image (s := {i | i.val < l.val}) fun (h' : l'.val < l.val) => by
        have : l.val < l'.val := h
        omega
    rw [(hx.2 l').2.1]
    exact (hx.2 l).2.2 (x l') (hx.2 l').1 hnot
  · exact le_rfl

theorem witt_subspace_prop_of_inf_place_fin_place_lem_10 (A : WittSubspaceNs1120 K n) (a : FinitePlace K → Fin n → ℕ)
    (b : InfinitePlace K → Fin n → ℝ) (x : Fin n → Fin n → K) (lam : Fin n → ℝ)
    (hx : WittSubspaceNs322 A a b x lam) (π : InfinitePlace K → Equiv.Perm (Fin n))
    (hπ : ∀ w, WittSubspaceNs966 (matrixDef_350 A b w) (fun l => infPlaceExpNormDef w (x l)) (π w))
    (hA : ∀ w, IsUnit (A.inf w)) (E : ℝ) (hE : 0 ≤ E)
    (hcov : ∀ ξ : InfinitePlace K → ℂ, (∀ w, w.IsReal → (ξ w).im = 0) →
      ∃ c : K, IsIntegral ℤ c ∧ ∀ w, ‖ξ w - w.embedding c‖ ≤ E) :
    ∃ g : Fin n → Fin n → K, ∀ l, g l ∈ polynomial_rings_ne_zero_of_matrix_abs_lem A a ∧ g l - x l ∈ IsAbsSumExistsPred14 x l.val ∧
      ∀ w i, ‖(matrixDef_350 A b w *ᵥ infPlaceExpNormDef w (g l)) (π w i)‖ ≤
        (1 + 2 ^ n * n) * (n * E + 1) ^ n * min (lam i) (lam l) := by
  classical
  have h_le_hyp_11608 : ∀ l, 0 ≤ lam l := fun l => by rw [(hx.2 l).2.1]; exact witt_subspace_le_of_inf_place_lem_2 A b _
  have artin_galois_le_lem_3434 : ∀ w r l, ‖(matrixDef_350 A b w *ᵥ infPlaceExpNormDef w (x l)) r‖ ≤ lam l := fun w r l => by
    rw [exp_norm_eq_of_inf_place_lem, (hx.2 l).2.1]; exact exp_le_of_inf_place_lem_12 A b _ w r
  have hc0 : (0 : ℝ) ≤ 1 + 2 ^ n * n := by positivity
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ n * E + 1 := by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hE
    linarith
  have main : ∀ j, j ≤ n → ∃ G : Fin n → Fin n → K, ∀ l : Fin n, l.val < j →
      G l ∈ polynomial_rings_ne_zero_of_matrix_abs_lem A a ∧ G l - x l ∈ IsAbsSumExistsPred14 x l.val ∧
      ∀ w i, ‖(matrixDef_350 A b w *ᵥ infPlaceExpNormDef w (G l)) (π w i)‖ ≤
        (1 + 2 ^ n * n) * (n * E + 1) ^ j * min (lam i) (lam l) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨x, fun l hl => absurd hl (Nat.not_lt_zero _)⟩
    | succ j ih =>
      intro hj1
      obtain ⟨G, hG⟩ := ih (by omega)
      set J : Fin n := ⟨j, by omega⟩
      have h_exists_hyp_20 : ∀ w, ∃ τ : Fin n → ℂ, (∀ l : Fin n, j ≤ l.val → τ l = 0) ∧
          (∀ i : Fin n, i.val < j → (matrixDef_350 A b w *ᵥ
            (infPlaceExpNormDef w (x J) + ∑ l, τ l • infPlaceExpNormDef w (G l))) (π w i) = 0) ∧
          ∀ i, ‖(matrixDef_350 A b w *ᵥ (infPlaceExpNormDef w (x J) + ∑ l, τ l • infPlaceExpNormDef w (G l))) (π w i)‖ ≤
            (1 + 2 ^ n * n) * lam J := by
        intro w
        obtain ⟨u, hu, polynomial_rings_le_of_mvpoly_poly_lem_152, supp_coeff_le_of_mvpoly_poly_lem_80⟩ := sum_eq_lem_276 (witt_subspace_prop_of_inf_place_lem_6 A b w (hA w))
          (lin_indep_eq_of_inf_place_lem hx.1 w) (hπ w) J (h_le_hyp_11608 J) (fun r => artin_galois_le_lem_3434 w r J)
        obtain ⟨Y, hY⟩ : ∃ Y : Fin n → Fin n → ℂ, ∀ l,
            Y l = if l.val < j then infPlaceExpNormDef w (G l) else infPlaceExpNormDef w (x l) := ⟨_, fun _ => rfl⟩
        have h_eq_hyp_6180 : ∀ l : Fin n,
            Y l - infPlaceExpNormDef w (x l) ∈ IsSubmoduleAbsLePred18 (fun l => infPlaceExpNormDef w (x l)) l.val := by
          intro l
          by_cases hl : l.val < j
          · rw [hY l, if_pos hl]
            obtain ⟨t, -, matrix_linear_exists_lem_1318, ht⟩ := (hG l hl).2.1
            rw [← witt_subspace_eq_of_inf_place_lem_14, ht, sum_eq_of_inf_place_lem]
            exact sum_mem_lem_448 _ _ fun i hi => by rw [matrix_linear_exists_lem_1318 i hi, map_zero]
          · rw [hY l, if_neg hl, sub_self]; exact Submodule.zero_mem _
        obtain ⟨τ, h_le_hyp_8702, hτ⟩ :=
          sum_eq_zero_lem_150 (witt_subspace_le_lem_188 _ Y h_eq_hyp_6180 j hu)
        have h_step_hyp_7322 : ∑ l, τ l • Y l = ∑ l, τ l • infPlaceExpNormDef w (G l) :=
          Finset.sum_congr rfl fun l _ => by
            by_cases hl : l.val < j
            · rw [hY l, if_pos hl]
            · rw [h_le_hyp_8702 l (not_lt.mp hl), zero_smul, zero_smul]
        refine ⟨τ, h_le_hyp_8702, ?_, ?_⟩
        · rw [← h_step_hyp_7322, ← hτ]; exact polynomial_rings_le_of_mvpoly_poly_lem_152
        · rw [← h_step_hyp_7322, ← hτ]; exact supp_coeff_le_of_mvpoly_poly_lem_80
      choose τ h_le_hyp_8702 h_step_hyp_57880 h_step_hyp_25322 using h_exists_hyp_20
      obtain ⟨ξ, hξ⟩ : ∃ ξ : Fin n → InfinitePlace K → ℂ, ∀ l w,
          ξ l w = if w.IsReal then ((τ w l).re : ℂ) else τ w l := ⟨_, fun _ _ => rfl⟩
      have h_step_hyp_2562 : ∀ l w, w.IsReal → (ξ l w).im = 0 := fun l w hw => by
        rw [hξ, if_pos hw, Complex.ofReal_im]
      choose s hsint h_step_hyp_43572 using fun l => hcov (ξ l) (h_step_hyp_2562 l)
      obtain ⟨s', hs'⟩ : ∃ s' : Fin n → K, ∀ l, s' l = if l.val < j then s l else 0 :=
        ⟨_, fun _ => rfl⟩
      have h_step_hyp_44402 : ∀ l, IsIntegral ℤ (s' l) := fun l => by
        rw [hs' l]; split_ifs
        · exact hsint l
        · exact isIntegral_zero
      have h_mvpoly_poly_ne_zero_hyp_22 : ∀ l : Fin n, j ≤ l.val → s' l = 0 := fun l hl => by
        rw [hs' l, if_neg (not_lt.mpr hl)]
      have h_eq_hyp_3334 : ∀ l w, ‖w.embedding (s' l) - ξ l w‖ ≤ E := fun l w => by
        by_cases hl : l.val < j
        · rw [hs' l, if_pos hl, norm_sub_rev]; exact h_step_hyp_43572 l w
        · have h_ne_zero_hyp_416 : ξ l w = 0 := by
            rw [hξ, h_le_hyp_8702 w l (not_lt.mp hl)]; simp
          rw [h_mvpoly_poly_ne_zero_hyp_22 l (not_lt.mp hl), h_ne_zero_hyp_416, map_zero, sub_zero, norm_zero]; exact hE
      have h_sum_le_hyp_66 : ∀ l : Fin n, l.val < j → G l ∈ IsAbsSumExistsPred14 x j := fun l hl => by
        have h1 := witt_subspace_subset_lem_6 (show l.val + 1 ≤ j by omega) (witt_subspace_ne_lem_44 x l)
        have h2 := witt_subspace_subset_lem_6 (show l.val ≤ j by omega) (hG l hl).2.1
        simpa using witt_subspace_mem_lem_244 h1 h2
      set g := x J + ∑ l, s' l • G l with hg
      have h_mem_hyp_3196 : g ∈ polynomial_rings_ne_zero_of_matrix_abs_lem A a := by
        refine witt_subspace_mem_of_fin_place_lem (hx.2 J).1 (sum_mem_of_fin_place_lem_6 _ _ fun l _ => ?_)
        by_cases hl : l.val < j
        · exact matrix_linear_mem_lem_158 (h_step_hyp_44402 l) (hG l hl).1
        · rw [h_mvpoly_poly_ne_zero_hyp_22 l (not_lt.mp hl), zero_smul]; exact fin_place_mem_lem_4 A a
      have h_mem_hyp_3420 : g - x J ∈ IsAbsSumExistsPred14 x j := by
        rw [hg, add_sub_cancel_left]
        refine sum_mem_lem_1890 _ _ fun l _ => ?_
        by_cases hl : l.val < j
        · exact witt_subspace_mem_lem_380 (h_step_hyp_44402 l) (h_sum_le_hyp_66 l hl)
        · rw [h_mvpoly_poly_ne_zero_hyp_22 l (not_lt.mp hl), zero_smul]; exact witt_subspace_mem_lem_312 x j
      have h_norm_hyp_158 : ∀ w i, ‖(matrixDef_350 A b w *ᵥ infPlaceExpNormDef w g) (π w i)‖ ≤
          (1 + 2 ^ n * n) * (n * E + 1) ^ (j + 1) * min (lam i) (lam J) := by
        intro w i
        set M := matrixDef_350 A b w
        set m := min (lam i) (lam J)
        have hm0 : 0 ≤ m := le_min (h_le_hyp_11608 i) (h_le_hyp_11608 J)
        obtain ⟨B, h_step_hyp_21066⟩ : ∃ B : ℝ, B = (1 + 2 ^ n * n) * (n * E + 1) ^ j := ⟨_, rfl⟩
        have hB0 : 0 ≤ B := by rw [h_step_hyp_21066]; positivity
        have hy : ‖(M *ᵥ (infPlaceExpNormDef w (x J) + ∑ l, ξ l w • infPlaceExpNormDef w (G l))) (π w i)‖ ≤
            (1 + 2 ^ n * n) * m := by
          have hle : ‖(M *ᵥ (infPlaceExpNormDef w (x J) + ∑ l, ξ l w • infPlaceExpNormDef w (G l))) (π w i)‖ ≤
              ‖(M *ᵥ (infPlaceExpNormDef w (x J) + ∑ l, τ w l • infPlaceExpNormDef w (G l))) (π w i)‖ := by
            by_cases hw : w.IsReal
            · simp only [hξ, if_pos hw]
              have core_arithmetic_eq_of_has_deriv_lem_2 := sum_eq_of_matrix_lem_294 (M := M) (Y := infPlaceExpNormDef w (x J))
                (V := fun l => infPlaceExpNormDef w (G l)) (τ w) (witt_subspace_eq_zero_of_inf_place_lem_8 A b hw)
                (fun k => witt_subspace_eq_zero_of_inf_place_lem_12 hw _) (fun l k => witt_subspace_eq_zero_of_inf_place_lem_12 hw _) (π w i)
              beta_reduce at core_arithmetic_eq_of_has_deriv_lem_2
              rw [core_arithmetic_eq_of_has_deriv_lem_2, Complex.norm_real, Real.norm_eq_abs]
              exact Complex.abs_re_le_norm _
            · simp only [hξ, if_neg hw, le_refl]
          refine hle.trans ?_
          by_cases hi : i.val < j
          · rw [h_step_hyp_57880 w i hi, norm_zero]; exact mul_nonneg hc0 hm0
          · have hJi : lam J ≤ lam i :=
              witt_subspace_le_of_inf_place_fin_place_lem_2 hx (Fin.le_def.mpr (not_lt.mp hi : j ≤ i.val))
            rw [show m = lam J from min_eq_right hJi]
            exact h_step_hyp_25322 w i
        have hsplit : infPlaceExpNormDef w g = (infPlaceExpNormDef w (x J) + ∑ l, ξ l w • infPlaceExpNormDef w (G l)) +
            ∑ l, (w.embedding (s' l) - ξ l w) • infPlaceExpNormDef w (G l) := by
          rw [hg, witt_subspace_eq_of_inf_place_lem_28, sum_eq_of_inf_place_lem]
          simp only [sub_smul, Finset.sum_sub_distrib]
          abel
        have h_sum_hyp_8 : ∀ l, ‖(w.embedding (s' l) - ξ l w) * (M *ᵥ infPlaceExpNormDef w (G l)) (π w i)‖ ≤
            E * (B * m) := by
          intro l
          rw [norm_mul]
          by_cases hl : l.val < j
          · refine mul_le_mul (h_eq_hyp_3334 l w) ((hG l hl).2.2 w i |>.trans ?_) (norm_nonneg _) hE
            rw [← h_step_hyp_21066]
            exact mul_le_mul_of_nonneg_left (min_le_min_left _
              (witt_subspace_le_of_inf_place_fin_place_lem_2 hx (Fin.le_def.mpr (le_of_lt hl : l.val ≤ j)))) hB0
          · rw [h_mvpoly_poly_ne_zero_hyp_22 l (not_lt.mp hl), map_zero, zero_sub, hξ, h_le_hyp_8702 w l (not_lt.mp hl)]
            simp only [Complex.zero_re, Complex.ofReal_zero, ite_self, neg_zero, norm_zero,
              zero_mul]
            exact mul_nonneg hE (mul_nonneg hB0 hm0)
        rw [hsplit, mulVec_add, Pi.add_apply, mulVec_sum, Finset.sum_apply]
        simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul]
        calc _ ≤ ‖(M *ᵥ (infPlaceExpNormDef w (x J) + ∑ l, ξ l w • infPlaceExpNormDef w (G l))) (π w i)‖ +
              ∑ l, ‖(w.embedding (s' l) - ξ l w) * (M *ᵥ infPlaceExpNormDef w (G l)) (π w i)‖ :=
            (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
          _ ≤ (1 + 2 ^ n * n) * m + ∑ _l : Fin n, E * (B * m) :=
            add_le_add hy (Finset.sum_le_sum fun l _ => h_sum_hyp_8 l)
          _ = (1 + 2 ^ n * n) * m + n * E * (B * m) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          _ ≤ B * m + n * E * (B * m) := by
            have : (1 + 2 ^ n * n) * m ≤ B * m := mul_le_mul_of_nonneg_right
              (by rw [h_step_hyp_21066]; exact le_mul_of_one_le_right hc0 (one_le_pow₀ polynomial_rings_eq_lem_774)) hm0
            linarith
          _ = (1 + 2 ^ n * n) * (n * E + 1) ^ (j + 1) * m := by rw [h_step_hyp_21066, pow_succ]; ring
      refine ⟨Function.update G J g, fun l hl => ?_⟩
      by_cases h_le_hyp_4776 : l = J
      · subst h_le_hyp_4776
        rw [Function.update_self]
        exact ⟨h_mem_hyp_3196, h_mem_hyp_3420, h_norm_hyp_158⟩
      · have hl' : l.val < j := by
          have : l.val ≠ j := fun h => h_le_hyp_4776 (Fin.ext h)
          omega
        rw [Function.update_of_ne h_le_hyp_4776]
        refine ⟨(hG l hl').1, (hG l hl').2.1, fun w i => ((hG l hl').2.2 w i).trans ?_⟩
        refine mul_le_mul_of_nonneg_right ?_ (le_min (h_le_hyp_11608 i) (h_le_hyp_11608 l))
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ polynomial_rings_eq_lem_774 (Nat.le_succ j)) hc0
  obtain ⟨G, hG⟩ := main n le_rfl
  exact ⟨G, fun l => hG l l.isLt⟩

end WittSubspaceNs172

namespace WittSubspaceNs172

theorem discr_abs_le_lem_36 (K : Type) [Field K] [NumberField K] : (1 : ℝ) ≤ |(discr K : ℝ)| := by
  have h := Int.one_le_abs (NumberField.discr_ne_zero K)
  exact_mod_cast h

theorem discr_log_exp_le_lem (C : ℕ → ℕ) (n R d : ℕ) (K : Type) [Field K] [NumberField K]
    (h₁ : ℝ) (hh₁ : 0 ≤ h₁) :
    (1 + 2 ^ n * n : ℝ) * (n * Real.exp (C d * (1 + Real.log |(discr K : ℝ)|)) + 1) ^ n ≤
      Real.exp (kappa33 C n R d * finPlaceDiscrLogDef K h₁) := by
  have hD : 0 ≤ Real.log |(discr K : ℝ)| := Real.log_nonneg (discr_abs_le_lem_36 K)
  have hs1 : 1 ≤ finPlaceDiscrLogDef K h₁ := by unfold finPlaceDiscrLogDef; linarith
  have det_eq_lem_132 : 1 + Real.log |(discr K : ℝ)| ≤ finPlaceDiscrLogDef K h₁ := by unfold finPlaceDiscrLogDef; linarith
  obtain ⟨D, h_step_hyp_8568⟩ : ∃ D, D = Real.log |(discr K : ℝ)| := ⟨_, rfl⟩
  rw [← h_step_hyp_8568] at hD det_eq_lem_132 ⊢
  obtain ⟨E, h_step_hyp_46612⟩ : ∃ E, E = Real.exp (C d * (1 + D)) := ⟨_, rfl⟩
  rw [← h_step_hyp_46612]
  have val_fld_2826 : 1 ≤ E := by rw [h_step_hyp_46612]; exact Real.one_le_exp (by positivity)
  have h1 : (1 + 2 ^ n * n : ℝ) ≤ Real.exp (2 ^ n * n) := by
    have := Real.add_one_le_exp ((2 : ℝ) ^ n * n); linarith
  have h2 : (n * E + 1 : ℝ) ≤ Real.exp (n + C d * (1 + D)) := by
    rw [Real.exp_add, ← h_step_hyp_46612]
    have hn : (n : ℝ) + 1 ≤ Real.exp n := Real.add_one_le_exp _
    calc (n * E + 1 : ℝ) ≤ (n + 1) * E := by nlinarith
      _ ≤ Real.exp n * E := mul_le_mul_of_nonneg_right hn (by linarith)
  have h3 : (n * E + 1 : ℝ) ^ n ≤ Real.exp (n * (n + C d * (1 + D))) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) h2 n
  calc _ ≤ Real.exp (2 ^ n * n) * Real.exp (n * (n + C d * (1 + D))) :=
        mul_le_mul h1 h3 (by positivity) (Real.exp_pos _).le
    _ = Real.exp (2 ^ n * n + n * (n + C d * (1 + D))) := (Real.exp_add _ _).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      simp only [kappa33]
      push_cast
      have a1 : ((2 : ℝ) ^ n * n + n ^ 2) ≤ (2 ^ n * n + n ^ 2) * finPlaceDiscrLogDef K h₁ :=
        le_mul_of_one_le_right (by positivity) hs1
      have a2 : (n * C d : ℝ) * (1 + D) ≤ (n * C d) * finPlaceDiscrLogDef K h₁ :=
        mul_le_mul_of_nonneg_left det_eq_lem_132 (by positivity)
      nlinarith [a1, a2]

end WittSubspaceNs172

theorem witt_subspace_prop_lem_440 {C : ℕ → ℕ} (hP : IsMatrixNormSumExistsPred2) (hC : IsInfPlaceDiscrFinrankExistsPred2 C) :
    IsInfPlaceFinPlaceFinrankLePred8 (kappa33 C) := by
  intro n R d K _ _ hd L h₁ _ hh₁ T h_eq_hyp_2504 IsArtinGaloisExistsPred252 hF a b x lam hx
  have hA : ∀ w, IsUnit ((WittSubspaceNs1120.infPlaceFinPlaceDef_6 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252).inf w) := fun w =>
    Matrix.linearIndependent_rows_iff_isUnit.mp (hF.1 w)
  choose π hπ using fun w =>
    hP n (matrixDef_350 (WittSubspaceNs1120.infPlaceFinPlaceDef_6 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252) b w) (fun l => infPlaceExpNormDef w (x l))
  obtain ⟨g, hg⟩ := witt_subspace_prop_of_inf_place_fin_place_lem_10 (WittSubspaceNs1120.infPlaceFinPlaceDef_6 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252) a b x lam hx π hπ hA _
    (Real.exp_pos _).le (hC d K hd)
  refine ⟨g, π, fun j => (hg j).1, fun j => ?_, fun w i j => ?_⟩
  · obtain ⟨t, ht, matrix_linear_exists_lem_1318, h_step_hyp_8640⟩ := (hg j).2.1
    exact ⟨t, ht, fun i hi => matrix_linear_exists_lem_1318 i (Fin.le_def.mp hi), by rw [← h_step_hyp_8640]; abel⟩
  · rw [← exp_norm_eq_of_inf_place_lem]
    refine ((hg j).2.2 w i).trans (mul_le_mul_of_nonneg_right ?_ (le_min ?_ ?_))
    · exact discr_log_exp_le_lem C n R d K h₁ hh₁
    · rw [(hx.2 i).2.1]; exact witt_subspace_le_of_inf_place_lem_2 _ _ _
    · rw [(hx.2 j).2.1]; exact witt_subspace_le_of_inf_place_lem_2 _ _ _

end Arithmetic2.Roth.Subspace2
