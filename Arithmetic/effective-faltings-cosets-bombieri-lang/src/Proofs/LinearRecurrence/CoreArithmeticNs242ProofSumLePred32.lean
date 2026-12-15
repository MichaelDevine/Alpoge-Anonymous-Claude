module
public import Proofs.CoreArithmetic.CoreArithmeticNs242FinPlaceLog
public import Proofs.AbelianHeights.CorollariesPrimeSpectrumAbsPart4
public import Proofs.ArtinGalois.ArtinGaloisHelpersNs6HelpersDiscrAbsLe
public import Proofs.WittSubspace.CorollariesIdealEqPrime
public import Proofs.ArtinGalois.CorollariesHelpersIdealNormIdeal

@[expose] public section

namespace CoreArithmeticNs242

open AbcStatement Corollaries Polynomial

def IsSumLePred32 (c : ℕ → ℕ) (d k : ℕ) : ℕ :=
  (1 + ∑ j ∈ Finset.range (d * k * k * k + 1), c j) *
    (10 + 5 * (k * (k * (k + 2 * d * k * k * (d * k + 2)) +
        2 * (d * k) * k * k * (d * k * k + 2)) +
      2 * (d * k * k) * k * k * (d * k * k * k + 2)) +
      4 * (6 * k * k + 3 * k + 12))

theorem linear_recurrence_le_lem_32 {c c' : ℕ → ℕ} (h : ∀ d, c d ≤ c' d) (d k : ℕ) :
    IsSumLePred32 c d k ≤ IsSumLePred32 c' d k := by
  unfold IsSumLePred32
  gcongr with j
  exact h j

private theorem sum_mem_lem_1504 (c : ℕ → ℕ) (n : ℕ) :
    ∑ j ∈ Finset.range n, c j = Nat.rec (motive := fun _ => ℕ) 0 (fun y s => s + c y) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]

theorem computable_prop_lem_126 {c : ℕ → ℕ} (hc : Computable c) :
    Computable₂ (IsSumLePred32 c) := by
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : Primrec fun p : ℕ × ℕ =>
      10 + 5 * (p.2 * (p.2 * (p.2 + 2 * p.1 * p.2 * p.2 * (p.1 * p.2 + 2)) +
          2 * (p.1 * p.2) * p.2 * p.2 * (p.1 * p.2 * p.2 + 2)) +
        2 * (p.1 * p.2 * p.2) * p.2 * p.2 * (p.1 * p.2 * p.2 * p.2 + 2)) +
        4 * (6 * p.2 * p.2 + 3 * p.2 + 12) := by
    repeat' first
      | exact Primrec.fst
      | exact Primrec.snd
      | exact Primrec.const _
      | refine Primrec.nat_add.comp ?_ ?_
      | refine Primrec.nat_mul.comp ?_ ?_
  have htop : Primrec fun p : ℕ × ℕ => p.1 * p.2 * p.2 * p.2 + 1 := by
    repeat' first
      | exact Primrec.fst
      | exact Primrec.snd
      | exact Primrec.const _
      | refine Primrec.nat_add.comp ?_ ?_
      | refine Primrec.nat_mul.comp ?_ ?_
  have core_arithmetic_exists_lem_630 : Computable₂ fun (_ : ℕ × ℕ) (q : ℕ × ℕ) => q.2 + c q.1 :=
    (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (hc.comp (Computable.fst.comp Computable.snd))).to₂
  have hsum := Computable.nat_rec htop.to_comp (Computable.const 0) core_arithmetic_exists_lem_630
  show Computable fun p : ℕ × ℕ => IsSumLePred32 c p.1 p.2
  refine (Primrec.nat_mul.to_comp.comp
    (Primrec.nat_add.to_comp.comp (Computable.const 1) hsum) matrix_linear_eq_of_mvpoly_poly_lem_444.to_comp).of_eq fun p => ?_
  simp only [IsSumLePred32, sum_mem_lem_1504]

section Proof

open NumberField IsDedekindDomain Module Corollaries.ArtinGaloisHelpersNs6

private theorem sum_mem_lem_1208 (c : ℕ → ℕ) (d k : ℕ) :
    (IsSumLePred32 c d k : ℝ) =
      (1 + ∑ j ∈ Finset.range (d * k * k * k + 1), (c j : ℝ)) *
        (10 + 5 * towerConst d k + 4 * (6 * (k : ℝ) ^ 2 + 3 * k + 12)) := by
  simp only [IsSumLePred32, towerConst]
  push_cast
  ring

theorem linear_recurrence_prop_lem_72 {c : ℕ → ℕ} (hc : IsCoreArithmeticEqPred1710 c) :
    IsCoreArithmeticLePred228 (IsSumLePred32 c) := by
  classical
  intro d k hk F _ _ hd f hfm h_inj_hyp_240 hsq hint S m x y hm hx hy hxy
  rw [Set.mem_singleton_iff] at hm
  subst hm
  set H := coeffNatDegSumDef_6 f with h_step_hyp_47006
  set Q := 1 + H + Real.log |(discr F : ℝ)| + primeSpectrumIdealNormIdealDef_10 S with h_step_hyp_55996
  set h_step_hyp_29656 := ∑ j ∈ Finset.range (d * k * k * k + 1), (c j : ℝ) with h_step_hyp_58806
  set K : ℝ := 10 + 5 * towerConst d k + 4 * (6 * (k : ℝ) ^ 2 + 3 * k + 12) with hK
  have h_ne_zero_hyp_280 : 0 ≤ H := Finset.sum_nonneg fun i _ => log_height_le_lem_88 _
  have h_le_hyp_10234 := discr_abs_le_lem_22 F
  have h_le_hyp_11494 := prime_spectrum_log_le_lem_4 S
  have h_step_hyp_9322 : 1 ≤ Q := by linarith
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 2) two_pos; linarith
  have h_le_hyp_14248 : 0 ≤ h_step_hyp_29656 := Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
  have h_step_hyp_6498 : 0 ≤ towerConst d k := by
    simp only [towerConst]
    positivity
  have hK1 : 10 ≤ K := by
    have : (0 : ℝ) ≤ 4 * (6 * (k : ℝ) ^ 2 + 3 * k + 12) := by positivity
    linarith
  rw [sum_mem_lem_1208]
  change ht x ≤ (1 + h_step_hyp_29656) * K * Q
  have h_ideal_hyp_20 : H + Real.log 2 ≤ Q := by linarith
  by_cases h0 : f.eval x = 0
  · have h1 : ht x ≤ H + Real.log 2 :=
      log_le_lem_1480 (L := F) hfm (by rw [coe_aeval_eq_eval]; exact h0)
    calc ht x ≤ 1 * Q := by linarith
      _ ≤ (1 + h_step_hyp_29656) * K * Q :=
        mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
          (by linarith)
  obtain ⟨L, _, _, _, e₁, e₂, e₃, g, hfac, h_finrank_le_hyp_44, h_step_hyp_54418⟩ :=
    DiscrFinrankLogStruct30 artin_galois_eq_lem_9402 hfm (by omega) h_step_hyp_9322 (by linarith) h_ideal_hyp_20
  rw [hd, h_inj_hyp_240] at h_finrank_le_hyp_44 h_step_hyp_54418
  set p := f.map (algebraMap F L) with h_step_hyp_13888
  have hp : ∀ i, IsIntegral ℤ (p.coeff i) := fun i => by
    rw [coeff_map]; exact (hint i).algebraMap
  have matrix_linear_eq_lem_7668 : p.Monic := hfm.map _
  have hr₁ : p.eval e₁ = 0 := by rw [hfac]; simp
  have hr₂ : p.eval e₂ = 0 := by rw [hfac]; simp
  have hr₃ : p.eval e₃ = 0 := by rw [hfac]; simp
  have hi₁ := witt_subspace_prop_of_sum_lem_24 matrix_linear_eq_lem_7668 hp hr₁
  have hi₂ := witt_subspace_prop_of_sum_lem_24 matrix_linear_eq_lem_7668 hp hr₂
  have hi₃ := witt_subspace_prop_of_sum_lem_24 matrix_linear_eq_lem_7668 hp hr₃
  have hsep : f.Separable := PerfectField.separable_iff_squarefree.2 hsq
  have h_log_hyp_386 : Squarefree p := hsep.map.squarefree
  have n₁₂ : e₁ ≠ e₂ := by
    rintro rfl
    exact not_isUnit_X_sub_C e₁ (h_log_hyp_386 _ ⟨(X - C e₃) * g, by rw [hfac]; ring⟩)
  have n₁₃ : e₁ ≠ e₃ := by
    rintro rfl
    exact not_isUnit_X_sub_C e₁ (h_log_hyp_386 _ ⟨(X - C e₂) * g, by rw [hfac]; ring⟩)
  have n₂₃ : e₂ ≠ e₃ := by
    rintro rfl
    exact not_isUnit_X_sub_C e₂ (h_log_hyp_386 _ ⟨(X - C e₁) * g, by rw [hfac]; ring⟩)
  have h_step_hyp_23690 : ∀ {e : L}, p.eval e = 0 → aeval e f = 0 := fun he => by
    rw [aeval_def, ← eval_map]; exact he
  have hte : ∀ {e : L}, p.eval e = 0 → ht e ≤ Q := fun he =>
    (log_le_lem_1480 hfm (h_step_hyp_23690 he)).trans h_ideal_hyp_20
  have diff_deriv_eq_lem_12 : ∀ {e : L}, p.eval e = 0 → p.derivative.eval e ≠ 0 := fun he => by
    have := hsep.aeval_derivative_ne_zero (h_step_hyp_23690 he)
    rwa [aeval_def, ← eval_map, ← derivative_map] at this
  set δ := p.derivative.eval e₁ * p.derivative.eval e₂ * p.derivative.eval e₃ *
    ((e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃)) with h_step_hyp_59250
  have prop_fld_1244 : δ ≠ 0 := by
    simp only [h_step_hyp_59250, ne_eq, mul_eq_zero, not_or]
    exact ⟨⟨⟨diff_deriv_eq_lem_12 hr₁, diff_deriv_eq_lem_12 hr₂⟩, diff_deriv_eq_lem_12 hr₃⟩, ⟨⟨sub_ne_zero.2 n₁₂, sub_ne_zero.2 n₁₃⟩,
      sub_ne_zero.2 n₂₃⟩⟩
  set T := primeSpectrumPrimeSpectrumDef_6 L S ∪ primeSpectrumFinPlaceValDef δ with h_step_hyp_60652
  have h_mem_hyp_3950 : ∀ v ∉ T, v.valuation L δ = 1 := fun v core_arithmetic_eq_lem_15176 => by
    by_contra coeff_ne_zero_of_val_lem
    exact core_arithmetic_eq_lem_15176 (Finset.mem_union_right _ ((val_iff_of_prime_spectrum_lem_14 prop_fld_1244).2 coeff_ne_zero_of_val_lem))
  set X₀ := algebraMap F L x
  have h_le_hyp_470 : WittSubspaceNs1100 T X₀ :=
    artin_galois_prop_of_prime_spectrum_lem (WittSubspaceNs1100.abelian_heights_prop_of_prime_spectrum_lem hx) Finset.subset_union_left
  have hpX : p.eval X₀ = algebraMap F L (f.eval x) := by rw [h_step_hyp_13888, eval_map, eval₂_at_apply]
  have hpX0 : p.eval X₀ ≠ 0 := by rw [hpX]; exact (_root_.map_ne_zero _).2 h0
  have hY : (algebraMap F L y) ^ 2 = p.eval X₀ := by rw [hpX, ← hxy, map_pow]
  have hPow := artin_galois_prop_of_prime_spectrum_deriv_lem hp hi₁ hi₂ hi₃ hr₁ hr₂ hr₃ h_le_hyp_470 h_mem_hyp_3950 hY hpX0
  set P := (X₀ - e₁) * (X₀ - e₂) * (X₀ - e₃) with h_step_hyp_50862
  have hP0 : P ≠ 0 := by
    intro hP
    apply hpX0
    rw [hfac]
    simp only [eval_mul, eval_sub, eval_X, eval_C]
    rw [h_step_hyp_50862] at hP
    linear_combination (eval X₀ g) * hP
  obtain ⟨a, β, -, hPa, haI, core_arithmetic_prop_lem_2528⟩ := witt_subspace_eq_lem_1264 L T 2 P (by norm_num) hP0 hPow
  have h_step_hyp_50318 : WittSubspaceNs1100 T P := fun v core_arithmetic_eq_lem_15176 => by
    have hle : ∀ {e : L}, IsIntegral ℤ e → v.valuation L (X₀ - e) ≤ 1 := fun he =>
      (Valuation.map_sub _ _ _).trans (max_le (h_le_hyp_470 v core_arithmetic_eq_lem_15176) (val_le_of_prime_spectrum_lem_26 v he))
    rw [h_step_hyp_50862, map_mul, map_mul]
    exact mul_le_one' (mul_le_one' (hle hi₁) (hle hi₂)) (hle hi₃)
  have ha0 : a ≠ 0 := by
    rintro rfl; exact hP0 (by rw [hPa, zero_mul])
  have h_eq_hyp_4784 : WittSubspaceNs1100 T (a * β) := by
    refine WittSubspaceNs1100.abs_eq_lem_22 (n := 2) two_pos fun v core_arithmetic_eq_lem_15176 => ?_
    rw [show (a * β) ^ 2 = a * P by rw [hPa]; ring, map_mul]
    exact mul_le_one' (val_le_of_prime_spectrum_lem_26 v haI) (h_step_hyp_50318 v core_arithmetic_eq_lem_15176)
  have h_step_hyp_7434 := hc (finrank ℚ L) L rfl T a e₁ e₂ e₃ X₀ (a * β) ha0 hi₁ hi₂ hi₃ n₁₂ n₁₃ n₂₃ h_le_hyp_470
    h_eq_hyp_4784 (by rw [← h_step_hyp_50862, hPa]; ring)
  rw [witt_subspace_eq_lem_1570] at h_step_hyp_7434
  have h_ne_zero_hyp_278 : ht a ≤ primeSpectrumIdealNormIdealDef_10 T + 4 * (1 + Real.log |(discr L : ℝ)|) := by
    have h := core_arithmetic_prop_lem_2528
    push_cast at h
    linarith
  set K₁ : ℝ := 6 * (k : ℝ) ^ 2 + 3 * k + 12 with hK₁
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_step_hyp_60712 : ∀ {e : L}, p.eval e = 0 →
      ht (p.derivative.eval e) ≤ (2 * (k : ℝ) ^ 2 + k + 1) * Q := fun he => by
    have h := deriv_le_of_nat_deg_lem h_inj_hyp_240 (by omega) (hte he)
    have h1 : (k : ℝ) ≤ k * Q := le_mul_of_one_le_right core_arithmetic_exists_lem_758 h_step_hyp_9322
    have h2 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 * Q := le_mul_of_one_le_right (sq_nonneg _) h_step_hyp_9322
    have h3 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    linarith only [h, h1, h2, h3, h_ideal_hyp_20]
  have hdiff : ∀ a b : L, p.eval a = 0 → p.eval b = 0 → ht (a - b) ≤ 3 * Q := fun a b ha hb => by
    linarith only [abelian_heights_le_lem_870 a b, hte ha, hte hb, polynomial_rings_mem_of_mvpoly_poly_lem_170, h_step_hyp_9322]
  have h_le_hyp_12518 : ht δ ≤ K₁ * Q := by
    have m₁ := log_height_le_lem_132 (p.derivative.eval e₁ * p.derivative.eval e₂ * p.derivative.eval e₃)
      ((e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃))
    have m₂ := log_height_le_lem_132 (p.derivative.eval e₁ * p.derivative.eval e₂) (p.derivative.eval e₃)
    have m₃ := log_height_le_lem_132 (p.derivative.eval e₁) (p.derivative.eval e₂)
    have m₄ := log_height_le_lem_132 ((e₁ - e₂) * (e₁ - e₃)) (e₂ - e₃)
    have h_eq_hyp_8108 := log_height_le_lem_132 (e₁ - e₂) (e₁ - e₃)
    have d₁ := h_step_hyp_60712 hr₁
    have d₂ := h_step_hyp_60712 hr₂
    have d₃ := h_step_hyp_60712 hr₃
    have s₁ := hdiff _ _ hr₁ hr₂
    have s₂ := hdiff _ _ hr₁ hr₃
    have s₃ := hdiff _ _ hr₂ hr₃
    have h_step_hyp_20572 : K₁ * Q = 3 * ((2 * (k : ℝ) ^ 2 + k + 1) * Q) + 9 * Q := by rw [hK₁]; ring
    linarith only [m₁, m₂, m₃, m₄, h_eq_hyp_8108, d₁, d₂, d₃, s₁, s₂, s₃, h_step_hyp_20572]
  have h_le_hyp_12414 : primeSpectrumIdealNormIdealDef_10 T ≤ primeSpectrumIdealNormIdealDef_10 S + 2 * ht δ :=
    (witt_subspace_le_of_prime_spectrum_lem _ _).trans
      (add_le_add (abelian_heights_le_of_prime_spectrum_lem_12 S) (abs_le_lem_1994 δ))
  have h_eq_hyp_350 := discr_abs_le_lem_22 L
  have val_fld_2864 := prime_spectrum_log_le_lem_4 T
  have hB0 : 0 ≤ 1 + ht a + ht e₁ + ht e₂ + ht e₃ + Real.log |(discr L : ℝ)| + primeSpectrumIdealNormIdealDef_10 T := by
    linarith [log_height_le_lem_88 a, log_height_le_lem_88 e₁, log_height_le_lem_88 e₂, log_height_le_lem_88 e₃]
  have hB : 1 + ht a + ht e₁ + ht e₂ + ht e₃ + Real.log |(discr L : ℝ)| + primeSpectrumIdealNormIdealDef_10 T ≤
      K * Q := by
    have h_step_hyp_35326 : K * Q = 10 * Q + 5 * (towerConst d k * Q) + 4 * (K₁ * Q) := by
      rw [hK, hK₁]; ring
    linarith only [hte hr₁, hte hr₂, hte hr₃, h_ne_zero_hyp_278, h_step_hyp_54418, h_le_hyp_12414, h_le_hyp_12518, h_step_hyp_55996, h_ne_zero_hyp_280, h_le_hyp_10234, h_step_hyp_9322, h_step_hyp_35326]
  have hc' : (c (finrank ℚ L) : ℝ) ≤ h_step_hyp_29656 :=
    Finset.single_le_sum (f := fun j => (c j : ℝ)) (fun j _ => Nat.cast_nonneg _)
      (Finset.mem_range.2 (by omega))
  calc ht x ≤ c (finrank ℚ L) * (1 + ht a + ht e₁ + ht e₂ + ht e₃ + Real.log |(discr L : ℝ)| +
        primeSpectrumIdealNormIdealDef_10 T) := h_step_hyp_7434
    _ ≤ h_step_hyp_29656 * (K * Q) := mul_le_mul hc' hB hB0 h_le_hyp_14248
    _ ≤ (1 + h_step_hyp_29656) * K * Q := by
      have : (1 + h_step_hyp_29656) * K * Q = h_step_hyp_29656 * (K * Q) + K * Q := by ring
      have h_le_hyp_12404 : 0 ≤ K * Q := mul_nonneg (by linarith) (by linarith)
      linarith

end Proof

end CoreArithmeticNs242
