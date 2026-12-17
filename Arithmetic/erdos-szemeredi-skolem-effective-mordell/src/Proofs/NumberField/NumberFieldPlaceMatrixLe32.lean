module
public import Proofs.NumberField.NumberFieldPlaceMatrix32
public import Proofs.General.AuxLemmas515

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField Matrix AuxNs1148

namespace AuxNs1148

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem exp_le_of_place_lem_6 (A : aux_sym_10109 K n) (b : InfinitePlace K → Fin n → ℝ) (z : Fin n → K)
    (w : InfinitePlace K) (i : Fin n) :
    Real.exp (-b w i) * w ((A.inf w *ᵥ z) i) ≤ placeExpISupDef A b z :=
  le_ciSup_of_le (Finite.bddAbove_range _) w
    (le_ciSup (f := fun i => Real.exp (-b w i) * w ((A.inf w *ᵥ z) i)) (Finite.bddAbove_range _) i)

theorem le_of_place_lem_10 (A : aux_sym_10109 K n) (b : InfinitePlace K → Fin n → ℝ) (z : Fin n → K) :
    0 ≤ placeExpISupDef A b z :=
  Real.iSup_nonneg fun w => Real.iSup_nonneg fun i =>
    mul_nonneg (Real.exp_pos _).le (by rw [← InfinitePlace.norm_embedding_eq]; exact norm_nonneg _)

theorem le_of_place_lem_40 {A : aux_sym_10109 K n} {a : FinitePlace K → Fin n → ℕ}
    {b : InfinitePlace K → Fin n → ℝ} {x : Fin n → Fin n → K} {lam : Fin n → ℝ}
    (hx : AuxNs1993 A a b x lam) {l l' : Fin n} (h : l ≤ l') : lam l ≤ lam l' := by
  rcases h.lt_or_eq with h | rfl
  · have hnot : x l' ∉ aux_sym_140 x l.val :=
      hx.1.notMem_span_image (s := {i | i.val < l.val}) fun (h' : l'.val < l.val) => by
        have : l.val < l'.val := h
        omega
    rw [(hx.2 l').2.1]
    exact (hx.2 l).2.2 (x l') (hx.2 l').1 hnot
  · exact le_rfl

theorem norm_le_of_place_complex_lem (A : aux_sym_10109 K n) (a : FinitePlace K → Fin n → ℕ)
    (b : InfinitePlace K → Fin n → ℝ) (x : Fin n → Fin n → K) (lam : Fin n → ℝ)
    (hx : AuxNs1993 A a b x lam) (π : InfinitePlace K → Equiv.Perm (Fin n))
    (hπ : ∀ w, AuxNs5519 (matrixDef_128 A b w) (fun l => placeComplexDef_4 w (x l)) (π w))
    (hA : ∀ w, IsUnit (A.inf w)) (E : ℝ) (hE : 0 ≤ E)
    (hcov : ∀ ξ : InfinitePlace K → ℂ, (∀ w, w.IsReal → (ξ w).im = 0) →
      ∃ c : K, IsIntegral ℤ c ∧ ∀ w, ‖ξ w - w.embedding c‖ ≤ E) :
    ∃ g : Fin n → Fin n → K, ∀ l, g l ∈ aux_sym_5846 A a ∧ g l - x l ∈ sumDef_119 x l.val ∧
      ∀ w i, ‖(matrixDef_128 A b w *ᵥ placeComplexDef_4 w (g l)) (π w i)‖ ≤
        (1 + 2 ^ n * n) * (n * E + 1) ^ n * min (lam i) (lam l) := by
  classical
  have h_step_41741 : ∀ l, 0 ≤ lam l := fun l => by rw [(hx.2 l).2.1]; exact le_of_place_lem_10 A b _
  have aux_sym_10077 : ∀ w r l, ‖(matrixDef_128 A b w *ᵥ placeComplexDef_4 w (x l)) r‖ ≤ lam l := fun w r l => by
    rw [norm_exp_of_place_lem, (hx.2 l).2.1]; exact exp_le_of_place_lem_6 A b _ w r
  have hc0 : (0 : ℝ) ≤ 1 + 2 ^ n * n := by positivity
  have aux_sym_1386 : (1 : ℝ) ≤ n * E + 1 := by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hE
    linarith
  have main : ∀ j, j ≤ n → ∃ G : Fin n → Fin n → K, ∀ l : Fin n, l.val < j →
      G l ∈ aux_sym_5846 A a ∧ G l - x l ∈ sumDef_119 x l.val ∧
      ∀ w i, ‖(matrixDef_128 A b w *ᵥ placeComplexDef_4 w (G l)) (π w i)‖ ≤
        (1 + 2 ^ n * n) * (n * E + 1) ^ j * min (lam i) (lam l) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨x, fun l hl => absurd hl (Nat.not_lt_zero _)⟩
    | succ j ih =>
      intro hj1
      obtain ⟨G, hG⟩ := ih (by omega)
      set J : Fin n := ⟨j, by omega⟩
      have h_step_2799 : ∀ w, ∃ τ : Fin n → ℂ, (∀ l : Fin n, j ≤ l.val → τ l = 0) ∧
          (∀ i : Fin n, i.val < j → (matrixDef_128 A b w *ᵥ
            (placeComplexDef_4 w (x J) + ∑ l, τ l • placeComplexDef_4 w (G l))) (π w i) = 0) ∧
          ∀ i, ‖(matrixDef_128 A b w *ᵥ (placeComplexDef_4 w (x J) + ∑ l, τ l • placeComplexDef_4 w (G l))) (π w i)‖ ≤
            (1 + 2 ^ n * n) * lam J := by
        intro w
        obtain ⟨u, hu, aux_sym_8976, aux_sym_7917⟩ := aux_lem_3257 (of_place_lem_23 A b w (hA w))
          (lin_indep_complex_of_place_lem hx.1 w) (hπ w) J (h_step_41741 J) (fun r => aux_sym_10077 w r J)
        obtain ⟨Y, hY⟩ : ∃ Y : Fin n → Fin n → ℂ, ∀ l,
            Y l = if l.val < j then placeComplexDef_4 w (G l) else placeComplexDef_4 w (x l) := ⟨_, fun _ => rfl⟩
        have h_step_35581 : ∀ l : Fin n,
            Y l - placeComplexDef_4 w (x l) ∈ submoduleComplexDef_33 (fun l => placeComplexDef_4 w (x l)) l.val := by
          intro l
          by_cases hl : l.val < j
          · rw [hY l, if_pos hl]
            obtain ⟨t, -, aux_sym_9449, ht⟩ := (hG l hl).2.1
            rw [← eq_of_place_lem_36, ht, sum_eq_of_place_lem]
            exact sum_mem_of_complex_lem_4 _ _ fun i hi => by rw [aux_sym_9449 i hi, map_zero]
          · rw [hY l, if_neg hl, sub_self]; exact Submodule.zero_mem _
        obtain ⟨τ, h_step_31128, hτ⟩ :=
          complex_sum_eq_zero_lem_2 (le_of_complex_lem_23 _ Y h_step_35581 j hu)
        have h_step_6416 : ∑ l, τ l • Y l = ∑ l, τ l • placeComplexDef_4 w (G l) :=
          Finset.sum_congr rfl fun l _ => by
            by_cases hl : l.val < j
            · rw [hY l, if_pos hl]
            · rw [h_step_31128 l (not_lt.mp hl), zero_smul, zero_smul]
        refine ⟨τ, h_step_31128, ?_, ?_⟩
        · rw [← h_step_6416, ← hτ]; exact aux_sym_8976
        · rw [← h_step_6416, ← hτ]; exact aux_sym_7917
      choose τ h_step_31128 h_step_51224 h_step_22400 using h_step_2799
      obtain ⟨ξ, hξ⟩ : ∃ ξ : Fin n → InfinitePlace K → ℂ, ∀ l w,
          ξ l w = if w.IsReal then ((τ w l).re : ℂ) else τ w l := ⟨_, fun _ _ => rfl⟩
      have h_step_2213 : ∀ l w, w.IsReal → (ξ l w).im = 0 := fun l w hw => by
        rw [hξ, if_pos hw, Complex.ofReal_im]
      choose s hsint h_step_38472 using fun l => hcov (ξ l) (h_step_2213 l)
      obtain ⟨s', hs'⟩ : ∃ s' : Fin n → K, ∀ l, s' l = if l.val < j then s l else 0 :=
        ⟨_, fun _ => rfl⟩
      have h_step_39221 : ∀ l, IsIntegral ℤ (s' l) := fun l => by
        rw [hs' l]; split_ifs
        · exact hsint l
        · exact isIntegral_zero
      have h_step_44136 : ∀ l : Fin n, j ≤ l.val → s' l = 0 := fun l hl => by
        rw [hs' l, if_neg (not_lt.mpr hl)]
      have h_step_18966 : ∀ l w, ‖w.embedding (s' l) - ξ l w‖ ≤ E := fun l w => by
        by_cases hl : l.val < j
        · rw [hs' l, if_pos hl, norm_sub_rev]; exact h_step_38472 l w
        · have h_step_12211 : ξ l w = 0 := by
            rw [hξ, h_step_31128 w l (not_lt.mp hl)]; simp
          rw [h_step_44136 l (not_lt.mp hl), h_step_12211, map_zero, sub_zero, norm_zero]; exact hE
      have h_step_26091 : ∀ l : Fin n, l.val < j → G l ∈ sumDef_119 x j := fun l hl => by
        have h1 := aux_subset_lem_158 (show l.val + 1 ≤ j by omega) (aux_mem_lem_2249 x l)
        have h2 := aux_subset_lem_158 (show l.val ≤ j by omega) (hG l hl).2.1
        simpa using aux_mem_lem_1062 h1 h2
      set g := x J + ∑ l, s' l • G l with hg
      have h_step_41396 : g ∈ aux_sym_5846 A a := by
        refine mem_of_place_lem_3 (hx.2 J).1 (sum_mem_of_place_finset_lem _ _ fun l _ => ?_)
        by_cases hl : l.val < j
        · exact aux_mem_lem_170 (h_step_39221 l) (hG l hl).1
        · rw [h_step_44136 l (not_lt.mp hl), zero_smul]; exact mem_of_place_lem_7 A a
      have h_step_44463 : g - x J ∈ sumDef_119 x j := by
        rw [hg, add_sub_cancel_left]
        refine sum_mem_of_finset_lem_65 _ _ fun l _ => ?_
        by_cases hl : l.val < j
        · exact aux_mem_lem_1578 (h_step_39221 l) (h_step_26091 l hl)
        · rw [h_step_44136 l (not_lt.mp hl), zero_smul]; exact aux_mem_lem_1354 x j
      have h_step_51058 : ∀ w i, ‖(matrixDef_128 A b w *ᵥ placeComplexDef_4 w g) (π w i)‖ ≤
          (1 + 2 ^ n * n) * (n * E + 1) ^ (j + 1) * min (lam i) (lam J) := by
        intro w i
        set M := matrixDef_128 A b w
        set m := min (lam i) (lam J)
        have hm0 : 0 ≤ m := le_min (h_step_41741 i) (h_step_41741 J)
        obtain ⟨B, h_step_18648⟩ : ∃ B : ℝ, B = (1 + 2 ^ n * n) * (n * E + 1) ^ j := ⟨_, rfl⟩
        have hB0 : 0 ≤ B := by rw [h_step_18648]; positivity
        have hy : ‖(M *ᵥ (placeComplexDef_4 w (x J) + ∑ l, ξ l w • placeComplexDef_4 w (G l))) (π w i)‖ ≤
            (1 + 2 ^ n * n) * m := by
          have hle : ‖(M *ᵥ (placeComplexDef_4 w (x J) + ∑ l, ξ l w • placeComplexDef_4 w (G l))) (π w i)‖ ≤
              ‖(M *ᵥ (placeComplexDef_4 w (x J) + ∑ l, τ w l • placeComplexDef_4 w (G l))) (π w i)‖ := by
            by_cases hw : w.IsReal
            · simp only [hξ, if_pos hw]
              have aux_sym_8919 := complex_sum_of_matrix_lem_14 (M := M) (Y := placeComplexDef_4 w (x J))
                (V := fun l => placeComplexDef_4 w (G l)) (τ w) (eq_zero_of_place_lem_7 A b hw)
                (fun k => eq_zero_of_place_lem_12 hw _) (fun l k => eq_zero_of_place_lem_12 hw _) (π w i)
              beta_reduce at aux_sym_8919
              rw [aux_sym_8919, Complex.norm_real, Real.norm_eq_abs]
              exact Complex.abs_re_le_norm _
            · simp only [hξ, if_neg hw, le_refl]
          refine hle.trans ?_
          by_cases hi : i.val < j
          · rw [h_step_51224 w i hi, norm_zero]; exact mul_nonneg hc0 hm0
          · have hJi : lam J ≤ lam i :=
              le_of_place_lem_40 hx (Fin.le_def.mpr (not_lt.mp hi : j ≤ i.val))
            rw [show m = lam J from min_eq_right hJi]
            exact h_step_22400 w i
        have hsplit : placeComplexDef_4 w g = (placeComplexDef_4 w (x J) + ∑ l, ξ l w • placeComplexDef_4 w (G l)) +
            ∑ l, (w.embedding (s' l) - ξ l w) • placeComplexDef_4 w (G l) := by
          rw [hg, eq_of_place_lem_58, sum_eq_of_place_lem]
          simp only [sub_smul, Finset.sum_sub_distrib]
          abel
        have h_step_1806 : ∀ l, ‖(w.embedding (s' l) - ξ l w) * (M *ᵥ placeComplexDef_4 w (G l)) (π w i)‖ ≤
            E * (B * m) := by
          intro l
          rw [norm_mul]
          by_cases hl : l.val < j
          · refine mul_le_mul (h_step_18966 l w) ((hG l hl).2.2 w i |>.trans ?_) (norm_nonneg _) hE
            rw [← h_step_18648]
            exact mul_le_mul_of_nonneg_left (min_le_min_left _
              (le_of_place_lem_40 hx (Fin.le_def.mpr (le_of_lt hl : l.val ≤ j)))) hB0
          · rw [h_step_44136 l (not_lt.mp hl), map_zero, zero_sub, hξ, h_step_31128 w l (not_lt.mp hl)]
            simp only [Complex.zero_re, Complex.ofReal_zero, ite_self, neg_zero, norm_zero,
              zero_mul]
            exact mul_nonneg hE (mul_nonneg hB0 hm0)
        rw [hsplit, mulVec_add, Pi.add_apply, mulVec_sum, Finset.sum_apply]
        simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul]
        calc _ ≤ ‖(M *ᵥ (placeComplexDef_4 w (x J) + ∑ l, ξ l w • placeComplexDef_4 w (G l))) (π w i)‖ +
              ∑ l, ‖(w.embedding (s' l) - ξ l w) * (M *ᵥ placeComplexDef_4 w (G l)) (π w i)‖ :=
            (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
          _ ≤ (1 + 2 ^ n * n) * m + ∑ _l : Fin n, E * (B * m) :=
            add_le_add hy (Finset.sum_le_sum fun l _ => h_step_1806 l)
          _ = (1 + 2 ^ n * n) * m + n * E * (B * m) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          _ ≤ B * m + n * E * (B * m) := by
            have : (1 + 2 ^ n * n) * m ≤ B * m := mul_le_mul_of_nonneg_right
              (by rw [h_step_18648]; exact le_mul_of_one_le_right hc0 (one_le_pow₀ aux_sym_1386)) hm0
            linarith
          _ = (1 + 2 ^ n * n) * (n * E + 1) ^ (j + 1) * m := by rw [h_step_18648, pow_succ]; ring
      refine ⟨Function.update G J g, fun l hl => ?_⟩
      by_cases h_step_17263 : l = J
      · subst h_step_17263
        rw [Function.update_self]
        exact ⟨h_step_41396, h_step_44463, h_step_51058⟩
      · have hl' : l.val < j := by
          have : l.val ≠ j := fun h => h_step_17263 (Fin.ext h)
          omega
        rw [Function.update_of_ne h_step_17263]
        refine ⟨(hG l hl').1, (hG l hl').2.1, fun w i => ((hG l hl').2.2 w i).trans ?_⟩
        refine mul_le_mul_of_nonneg_right ?_ (le_min (h_step_41741 i) (h_step_41741 l))
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_1386 (Nat.le_succ j)) hc0
  obtain ⟨G, hG⟩ := main n le_rfl
  exact ⟨G, fun l => hG l l.isLt⟩

end AuxNs1148

namespace AuxNs1148

theorem aux_le_lem_7352 (K : Type) [Field K] [NumberField K] : (1 : ℝ) ≤ |(discr K : ℝ)| := by
  have h := Int.one_le_abs (NumberField.discr_ne_zero K)
  exact_mod_cast h

theorem exp_log_le_of_number_field_lem_2 (C : ℕ → ℕ) (n R d : ℕ) (K : Type) [Field K] [NumberField K]
    (h₁ : ℝ) (hh₁ : 0 ≤ h₁) :
    (1 + 2 ^ n * n : ℝ) * (n * Real.exp (C d * (1 + Real.log |(discr K : ℝ)|)) + 1) ^ n ≤
      Real.exp (aux_decl_637 C n R d * numberFieldLogDef_7 K h₁) := by
  have hD : 0 ≤ Real.log |(discr K : ℝ)| := Real.log_nonneg (aux_le_lem_7352 K)
  have hs1 : 1 ≤ numberFieldLogDef_7 K h₁ := by unfold numberFieldLogDef_7; linarith
  have aux_sym_4074 : 1 + Real.log |(discr K : ℝ)| ≤ numberFieldLogDef_7 K h₁ := by unfold numberFieldLogDef_7; linarith
  obtain ⟨D, h_step_7547⟩ : ∃ D, D = Real.log |(discr K : ℝ)| := ⟨_, rfl⟩
  rw [← h_step_7547] at hD aux_sym_4074 ⊢
  obtain ⟨E, h_step_41183⟩ : ∃ E, E = Real.exp (C d * (1 + D)) := ⟨_, rfl⟩
  rw [← h_step_41183]
  have aux_sym_4735 : 1 ≤ E := by rw [h_step_41183]; exact Real.one_le_exp (by positivity)
  have h1 : (1 + 2 ^ n * n : ℝ) ≤ Real.exp (2 ^ n * n) := by
    have := Real.add_one_le_exp ((2 : ℝ) ^ n * n); linarith
  have h2 : (n * E + 1 : ℝ) ≤ Real.exp (n + C d * (1 + D)) := by
    rw [Real.exp_add, ← h_step_41183]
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
      simp only [aux_decl_637]
      push_cast
      have a1 : ((2 : ℝ) ^ n * n + n ^ 2) ≤ (2 ^ n * n + n ^ 2) * numberFieldLogDef_7 K h₁ :=
        le_mul_of_one_le_right (by positivity) hs1
      have a2 : (n * C d : ℝ) * (1 + D) ≤ (n * C d) * numberFieldLogDef_7 K h₁ :=
        mul_le_mul_of_nonneg_left aux_sym_4074 (by positivity)
      nlinarith [a1, a2]

end AuxNs1148

theorem aux_lem_14650 {C : ℕ → ℕ} (hP : matrixComplexNormDef_18) (hC : numberFieldPlaceFinrankDef_84 C) :
    numberFieldPlaceFinrankDef_42 (aux_decl_637 C) := by
  intro n R d K _ _ hd L h₁ _ hh₁ T h_step_14247 aux_sym_5389 hF a b x lam hx
  have hA : ∀ w, IsUnit ((aux_sym_10109.placeMatrixFinsetDef_3 L T h_step_14247 aux_sym_5389).inf w) := fun w =>
    Matrix.linearIndependent_rows_iff_isUnit.mp (hF.1 w)
  choose π hπ using fun w =>
    hP n (matrixDef_128 (aux_sym_10109.placeMatrixFinsetDef_3 L T h_step_14247 aux_sym_5389) b w) (fun l => placeComplexDef_4 w (x l))
  obtain ⟨g, hg⟩ := norm_le_of_place_complex_lem (aux_sym_10109.placeMatrixFinsetDef_3 L T h_step_14247 aux_sym_5389) a b x lam hx π hπ hA _
    (Real.exp_pos _).le (hC d K hd)
  refine ⟨g, π, fun j => (hg j).1, fun j => ?_, fun w i j => ?_⟩
  · obtain ⟨t, ht, aux_sym_9449, h_step_7602⟩ := (hg j).2.1
    exact ⟨t, ht, fun i hi => aux_sym_9449 i (Fin.le_def.mp hi), by rw [← h_step_7602]; abel⟩
  · rw [← norm_exp_of_place_lem]
    refine ((hg j).2.2 w i).trans (mul_le_mul_of_nonneg_right ?_ (le_min ?_ ?_))
    · exact exp_log_le_of_number_field_lem_2 C n R d K h₁ hh₁
    · rw [(hx.2 i).2.1]; exact le_of_place_lem_10 _ _ _
    · rw [(hx.2 j).2.1]; exact le_of_place_lem_10 _ _ _

end aux_sym_5167.AuxNs191.AuxNs380
