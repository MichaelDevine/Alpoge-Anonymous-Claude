module
public import Proofs.ArtinGalois.WittSubspaceNs620ValPolynomialRingsEq
public import Proofs.PolynomialRings.WittSubspaceNs620MvpolyPolyMem
public import Proofs.WittSubspace.WittSubspaceNs620FinPlaceNe
public import Proofs.AbelianHeights.LogCotangentDiscrLogAbs

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial

namespace WittSubspaceNs620
variable {k : Type} [Field k] {r : ℕ} {h_step_hyp_20042 : Type} {ρ : h_step_hyp_20042 → MvPolynomial (Fin (r + 1)) k}

theorem witt_subspace_exists_of_mvpoly_poly_lem (ω : PolynomialRingsNs1216 ρ) {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)}
    {ξ : Fin (r + 1) → K} {ι' : Type} {σ : ι' → MvPolynomial (Fin (r + 1)) k} (hno : ω.IsMvpolyPolyValExistsPred4 o ξ σ)
    (h_step_hyp_59752 : ξ o = 1) : ∃ i, aeval ξ (σ i) ≠ 0 := by
  obtain ⟨i, w, -, hw⟩ := hno ⊤ o (fun _ => ValuationSubring.mem_top _) (by rw [h_step_hyp_59752]; exact one_ne_zero)
    (fun _ => ValuationSubring.mem_top _)
  refine ⟨i, fun h0 => ?_⟩
  have hx : (fun l => ξ l / ξ o) = ξ := by
    funext l
    rw [h_step_hyp_59752, div_one]
  have h_step_hyp_26984 : ∀ w : List (Derivation k K K), w.foldr (fun D f => D f) (0 : K) = 0 := by
    intro w
    induction w with
    | nil => rfl
    | cons D w ih => simp [List.foldr, ih]
  rw [hx, h0, h_step_hyp_26984, Valuation.map_zero] at hw
  exact absurd hw (not_le.2 zero_lt_one)

end WittSubspaceNs620

open WittSubspaceNs620 in
theorem witt_subspace_eq_lem_696 : WittSubspaceNs620 := by
  intro h_step_hyp_23014 h_step_hyp_5928 hInt h_step_hyp_18370 k _ _ r ι _ ρ hρ ω G mvpoly_poly_submodule_exists_lem_6 polynomial_rings_eq_lem_148 K _ _ o ξ hg ι' _ σ e hσ h_step_hyp_55714 hno ε hε
  classical
  obtain ⟨Φ⟩ := h_step_hyp_23014 k r ι ρ hρ ω G mvpoly_poly_submodule_exists_lem_6 polynomial_rings_eq_lem_148 K o ξ hg
  obtain ⟨N, hPs⟩ := h_step_hyp_5928 k r ι ρ hρ ω K o ξ Φ ι' σ e hσ hno
  let IsNatDegAbsLePred : Finset (Fin (r + 1)) := Finset.univ.filter fun b => ω.Λ b = ∅ ∧ ξ b ≠ 0
  have hIs : ∀ b ∈ IsNatDegAbsLePred, ω.ConvexMeasurePermNs ξ fun F _ _ z t => ∃ T : Finset (FinitePlace F),
      (∀ w ∈ T, ∀ l, w (z.val (ξ l / ξ b)) ≤ 1) ∧
      t = ∑ w ∈ T, -Real.log (⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (σ i)))) := fun b hb => by
    obtain ⟨hb1, hb2⟩ := (Finset.mem_filter.1 hb).2
    exact hInt k r ι ρ hρ ω K o ξ Φ mvpoly_poly_submodule_exists_lem_6 b hb1 hb2 ι' σ (artin_galois_prop_of_mvpoly_poly_lem_34 ω hρ hg.1 Φ h_step_hyp_55714 hb1 hb2)
  obtain ⟨A₀, hA₀⟩ := hPs.add (PolynomialRingsNs1216.ConvexMeasurePermNs.core_arithmetic_prop_lem_8 IsNatDegAbsLePred hIs)
  obtain ⟨𝒢, h𝒢⟩ := hA₀ ε hε
  choose MatrixLinearNs1998 hC using h𝒢
  obtain ⟨i₀, hi₀⟩ := witt_subspace_exists_of_mvpoly_poly_lem ω hno hg.1.2.1
  choose TensorLiouvilleNs94 MatrixLinearNs1610 finrankDef_12 h_step_hyp_19510 h_step_hyp_45778 h_eq_hyp_4996 using fun g : K => core_arithmetic_ne_zero_lem_692 (k := k) hg.2.1 hg.1.2.1 g
  let q : MvPolynomial (Fin (r + 1)) k := X o * (∏ b ∈ IsNatDegAbsLePred, X b) * σ i₀ * ∏ g ∈ 𝒢, TensorLiouvilleNs94 g
  have hqhom : q.IsHomogeneous (1 + ∑ b ∈ IsNatDegAbsLePred, 1 + e + ∑ g ∈ 𝒢, finrankDef_12 g) :=
    (((isHomogeneous_X k o).mul (IsHomogeneous.prod _ _ _ fun b _ => isHomogeneous_X k b)).mul (hσ i₀)).mul
      (IsHomogeneous.prod _ _ _ fun g _ => h_step_hyp_19510 g)
  have h_eq_hyp_4006 : aeval ξ q ≠ 0 := by
    simp only [q, map_mul, map_prod, aeval_X, hg.1.2.1, one_mul]
    exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun b hb => (Finset.mem_filter.1 hb).2.2) hi₀)
      (Finset.prod_ne_zero_iff.2 fun g _ => h_step_hyp_45778 g)
  obtain ⟨MatrixLinearNs2194, MatrixLinearNs2072, hc⟩ := h_step_hyp_18370 k r ι Unit ρ hρ ω G mvpoly_poly_submodule_exists_lem_6 polynomial_rings_eq_lem_148 (fun _ => q) (fun _ => ⟨_, hqhom⟩)
  refine ⟨q, _, |A₀| + N + e * |MatrixLinearNs2194|, fun d => |MatrixLinearNs1998 d| + e * |MatrixLinearNs2072 d|, hqhom, h_eq_hyp_4006, ?_⟩
  intro F E _ _ _ _ _ _ _ _ z P hP
  have hbc := ω.abelian_heights_le_of_mvpoly_poly_lem_22 z
  have hD := PolynomialRingsNs1216.discr_log_abs_le_lem_26 F
  have hh := logHeight_nonneg z
  have h_log_height_eq_hyp := logHeight_nonneg fun i => aeval z (σ i)
  have e0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have h_abs_le_hyp_202 : A₀ * ω.IsPrimeSpectrumIdealNormIdealExistsPred14 z ≤ |A₀| * ω.IsPrimeSpectrumIdealNormIdealExistsPred14 z := mul_le_mul_of_nonneg_right (le_abs_self _) hbc
  have hC' : MatrixLinearNs1998 (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ≤
      |MatrixLinearNs1998 (finrank ℚ F)| * (1 + Real.log |(discr F : ℝ)|) := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have h_le_hyp_15240 : 0 ≤ (e : ℝ) * |MatrixLinearNs2194| * ω.IsPrimeSpectrumIdealNormIdealExistsPred14 z := mul_nonneg (mul_nonneg e0 (abs_nonneg _)) hbc
  have h_le_hyp_12690 : 0 ≤ (e : ℝ) * |MatrixLinearNs2072 (finrank ℚ F)| * (1 + Real.log |(discr F : ℝ)|) :=
    mul_nonneg (mul_nonneg e0 (abs_nonneg _)) (by linarith)
  have h_abs_le_hyp_230 : 0 ≤ |A₀| * ω.IsPrimeSpectrumIdealNormIdealExistsPred14 z := mul_nonneg (abs_nonneg _) hbc
  have val_fld_4070 : 0 ≤ (N : ℝ) * ω.IsPrimeSpectrumIdealNormIdealExistsPred14 z := mul_nonneg (Nat.cast_nonneg _) hbc
  have val_fld_5594 : 0 ≤ |MatrixLinearNs1998 (finrank ℚ F)| * (1 + Real.log |(discr F : ℝ)|) := mul_nonneg (abs_nonneg _) (by linarith)
  have h_matrix_eq_hyp_6 : 0 ≤ ε * logHeight z := mul_nonneg hε.le hh
  by_cases hqz : aeval z q = 0
  · have hon : P.ArtinGaloisNs2186 fun _ : Unit => q := (PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.ideal_iff_lem_104 (fun _ => ⟨_, hqhom⟩) hP).2 fun _ =>
      (aeval_algebraMap_eq_zero_iff_of_injective (B := E) (h := (algebraMap F E).injective)).2 hqz
    rcases hc F E z P hP hon with h | h
    · exact Or.inl h
    · right
      have h1 : MatrixLinearNs2194 * ω.IsPrimeSpectrumIdealNormIdealExistsPred14 z ≤ |MatrixLinearNs2194| * ω.IsPrimeSpectrumIdealNormIdealExistsPred14 z := mul_le_mul_of_nonneg_right (le_abs_self _) hbc
      have h2 : MatrixLinearNs2072 (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ≤
          |MatrixLinearNs2072 (finrank ℚ F)| * (1 + Real.log |(discr F : ℝ)|) := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
      have h3 : (e : ℝ) * logHeight z ≤
          e * (|MatrixLinearNs2194| * ω.IsPrimeSpectrumIdealNormIdealExistsPred14 z + |MatrixLinearNs2072 (finrank ℚ F)| * (1 + Real.log |(discr F : ℝ)|)) :=
        mul_le_mul_of_nonneg_left (by linarith) e0
      nlinarith
  · right
    have h_coeff_ne_hyp : z o ≠ 0 := fun h0 => hqz (by simp only [q, map_mul, aeval_X, h0, zero_mul])
    have hzρ : ∀ i, aeval z (ρ i) = 0 := fun i =>
      (aeval_algebraMap_eq_zero_iff_of_injective (B := E) (h := (algebraMap F E).injective)).1
        (PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.mvpoly_poly_iff_lem_6 hρ hP i)
    obtain ⟨x, hx⟩ : ∃ x : Fin (r + 1) → F, x = fun l => z l / z o := ⟨_, rfl⟩
    have hxs : x = (z o)⁻¹ • z := by
      rw [hx]
      funext l
      simp [div_eq_inv_mul]
    have hxo : x o = 1 := by rw [hx]; exact div_self h_coeff_ne_hyp
    have hspec : ∀ p : MvPolynomial (Fin (r + 1)) k, aeval ξ p = 0 → aeval x p = 0 := by
      rw [hx]
      exact artin_galois_eq_zero_of_mvpoly_poly_lem_42 ω hρ hg z hzρ h_coeff_ne_hyp
    have hxq : aeval x q ≠ 0 := by
      rw [hxs, polynomial_rings_eq_of_mvpoly_poly_lem_662 hqhom]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h_coeff_ne_hyp)) hqz
    obtain ⟨wittSubspaceDef_942, h_mem_hyp_18, h_step_hyp_53576⟩ := mvpoly_poly_mem_lem_112 ξ x hspec q hxq
    have h_mem_hyp_2786 : ∀ l, ξ l ∈ wittSubspaceDef_942.A ∧ wittSubspaceDef_942.val (ξ l) = x l := fun l => by simpa using h_step_hyp_53576 (X l)
    have hk : ∀ c : k, algebraMap k K c ∈ wittSubspaceDef_942.A ∧ wittSubspaceDef_942.val (algebraMap k K c) = algebraMap k F c := fun c => by
      simpa using h_step_hyp_53576 (C c)
    have hA : ∀ p : MvPolynomial (Fin (r + 1)) k, aeval ξ p ∈ wittSubspaceDef_942.A := fun p => (h_step_hyp_53576 p).1
    have hdvd : ∀ a, a ∣ q → (aeval ξ a)⁻¹ ∈ wittSubspaceDef_942.A := fun a ha => artin_galois_mem_of_mvpoly_poly_lem_126 wittSubspaceDef_942 ξ hA h_mem_hyp_18 ha h_eq_hyp_4006
    have h_step_hyp_260 : ∀ b ∈ IsNatDegAbsLePred, ∀ p : MvPolynomial (Fin (r + 1)) k, aeval (fun l => ξ l / ξ b) p ∈ wittSubspaceDef_942.A ∧
        wittSubspaceDef_942.val (aeval (fun l => ξ l / ξ b) p) = aeval (fun l => x l / x b) p := by
      intro b hb p
      have h_mem_hyp_2296 := (Finset.mem_filter.1 hb).2.2
      have hinv : (ξ b)⁻¹ ∈ wittSubspaceDef_942.A := by
        have := hdvd (X b) ((((Finset.dvd_prod_of_mem X hb).mul_left (X o)).mul_right (σ i₀)).mul_right _)
        simpa using this
      have h_step_hyp_42244 : wittSubspaceDef_942.val (ξ b)⁻¹ = (x b)⁻¹ := by rw [abs_ne_zero_lem wittSubspaceDef_942 (h_mem_hyp_2786 b).1 hinv h_mem_hyp_2296, (h_mem_hyp_2786 b).2]
      have hy : ∀ l, ξ l / ξ b ∈ wittSubspaceDef_942.A ∧ wittSubspaceDef_942.val (ξ l / ξ b) = x l / x b := fun l => by
        refine ⟨by rw [div_eq_mul_inv]; exact wittSubspaceDef_942.A.mul_mem (h_mem_hyp_2786 l).1 hinv, ?_⟩
        rw [div_eq_mul_inv, artin_galois_mem_lem_24 wittSubspaceDef_942 (h_mem_hyp_2786 l).1 hinv, (h_mem_hyp_2786 l).2, h_step_hyp_42244, div_eq_mul_inv]
      obtain ⟨h1, h2⟩ := mvpoly_poly_mem_lem_304 wittSubspaceDef_942 hk _ (fun l => (hy l).1) p
      refine ⟨h1, ?_⟩
      rw [h2]
      exact congrArg (fun y => aeval y p) (funext fun l => (hy l).2)
    have h_mem_hyp_260 : ∀ g ∈ 𝒢, g ∈ wittSubspaceDef_942.A := fun g hg' => by
      have hinv := hdvd (TensorLiouvilleNs94 g) ((Finset.dvd_prod_of_mem TensorLiouvilleNs94 hg').mul_left _)
      have : g = aeval ξ (MatrixLinearNs1610 g) * (aeval ξ (TensorLiouvilleNs94 g))⁻¹ := by rw [← h_eq_hyp_4996 g, mul_inv_cancel_right₀ (h_step_hyp_45778 g)]
      rw [this]
      exact wittSubspaceDef_942.A.mul_mem (hA _) hinv
    have h_step_hyp_29082 : aeval x (σ i₀) ≠ 0 := fun h0 => hxq (by simp only [q, map_mul, h0, mul_zero, zero_mul])
    obtain ⟨T₀, S, c, hT₀, hS, hsplit⟩ := coprime_exists_of_sum_lem ω σ hσ x hxo i₀ h_step_hyp_29082
    have h_eq_hyp_5226 : ∀ w ∈ S, c w ∈ IsNatDegAbsLePred := fun w hw => by
      obtain ⟨h1, h2, -⟩ := hS w hw
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, fun h0 => h2 ?_⟩
      simpa using hspec (X (c w)) (by simpa using h0)
    have h_le_hyp_12414 : ∀ b ∈ IsNatDegAbsLePred, ∀ w ∈ S.filter (fun w => c w = b), ∀ l, w (wittSubspaceDef_942.val (ξ l / ξ b)) ≤ 1 := by
      intro b hb w hw l
      obtain ⟨h_step_hyp_60128, h_step_hyp_22396⟩ := Finset.mem_filter.1 hw
      have := (h_step_hyp_260 b hb (X l)).2
      simp only [aeval_X] at this
      rw [this, ← h_step_hyp_22396]
      exact (hS w h_step_hyp_60128).2.2.1 l
    have h_step_hyp_12366 : ∀ l, wittSubspaceDef_942.val (ξ l) = x l := fun l => (h_mem_hyp_2786 l).2
    have h_step_hyp_37382 : ∀ i, wittSubspaceDef_942.val (aeval ξ (σ i)) = aeval x (σ i) := fun i => (h_step_hyp_53576 (σ i)).2
    have ht₁ : (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log ((⨆ l, v (x l)) ^ e / ⨆ i, v (aeval x (σ i))) +
        ∑ w ∈ T₀, Real.log ((⨆ l, w (x l)) ^ e / ⨆ i, w (aeval x (σ i))) -
        N * ∑ w ∈ T₀, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) =
        ∑ v : InfinitePlace F, v.mult * Real.log ((⨆ l, v (wittSubspaceDef_942.val (ξ l))) ^ e / ⨆ i, v (wittSubspaceDef_942.val (aeval ξ (σ i)))) +
          ∑ w ∈ T₀, (Real.log ((⨆ l, w (wittSubspaceDef_942.val (ξ l))) ^ e / ⨆ i, w (wittSubspaceDef_942.val (aeval ξ (σ i)))) -
            N * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) := by
      simp only [h_step_hyp_12366, h_step_hyp_37382, Finset.sum_sub_distrib, Finset.mul_sum]
      ring
    let schemesCurvesDef_832 : Fin (r + 1) → ℝ := fun b =>
      ∑ w ∈ S.filter (fun w => c w = b), -Real.log (⨆ i, w (wittSubspaceDef_942.val (aeval (fun l => ξ l / ξ b) (σ i))))
    have ht₂ : ∑ w ∈ S, -Real.log (⨆ i, w (aeval (fun l => x l / x (c w)) (σ i))) = ∑ b ∈ IsNatDegAbsLePred, schemesCurvesDef_832 b := by
      rw [← Finset.sum_fiberwise_of_maps_to h_eq_hyp_5226]
      refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun w hw => ?_
      have h_step_hyp_22396 := (Finset.mem_filter.1 hw).2
      have hcb := fun p => (h_step_hyp_260 b hb p).2
      rw [h_step_hyp_22396]
      simp only [hcb]
    have h_eq_hyp_1326 := hC (finrank ℚ F) F rfl wittSubspaceDef_942 h_mem_hyp_260 (fun c => (hk c).1) _
      ⟨_, _, ⟨T₀, ht₁⟩, ⟨schemesCurvesDef_832, fun b hb => ⟨_, h_le_hyp_12414 b hb, rfl⟩, ht₂.le⟩, le_rfl⟩
    have h_eq_hyp_5676 : (fun l => wittSubspaceDef_942.val (ξ l)) = x := funext h_step_hyp_12366
    rw [h_eq_hyp_5676] at h_eq_hyp_1326
    have h_cont_hyp_52 : ∑ w ∈ T₀, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ ω.IsPrimeSpectrumIdealNormIdealExistsPred14 x := by
      have h := PolynomialRingsNs1850.fin_place_ideal_norm_le_of_sum_lem ω x o hxo hg.1.1 (· ∈ T₀) hT₀
      have e1 : (∑ᶠ w : FinitePlace F, if w ∈ T₀ then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) =
          ∑ w ∈ T₀, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
        rw [finsum_eq_sum_of_support_subset _ (s := T₀) ?_]
        · exact Finset.sum_congr rfl fun w hw => if_pos hw
        · intro w hw
          by_contra h'
          exact (Function.mem_support.1 hw) (if_neg h')
      exact e1.symm.le.trans (by convert h)
    have hhx : logHeight x = logHeight z := by
      rw [hxs]
      exact logHeight_smul_eq_logHeight z (inv_ne_zero h_coeff_ne_hyp)
    have h_log_height_hyp_24 : logHeight (fun i => aeval x (σ i)) = logHeight (fun i => aeval z (σ i)) := by
      have : (fun i => aeval x (σ i)) = ((z o)⁻¹ ^ e) • fun i => aeval z (σ i) := by
        funext i
        rw [hxs, polynomial_rings_eq_of_mvpoly_poly_lem_662 (hσ i)]
        rfl
      rw [this]
      exact logHeight_smul_eq_logHeight _ (pow_ne_zero _ (inv_ne_zero h_coeff_ne_hyp))
    have h_step_hyp_29728 : ω.IsPrimeSpectrumIdealNormIdealExistsPred14 x = ω.IsPrimeSpectrumIdealNormIdealExistsPred14 z := by
      rw [hxs]
      exact artin_galois_eq_lem_3098 ω z (inv_ne_zero h_coeff_ne_hyp)
    rw [hhx, h_step_hyp_29728] at h_eq_hyp_1326
    rw [hhx, h_log_height_hyp_24] at hsplit
    rw [h_step_hyp_29728] at h_cont_hyp_52
    have h_le_hyp_4398 : (N : ℝ) * ∑ w ∈ T₀, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ N * ω.IsPrimeSpectrumIdealNormIdealExistsPred14 z :=
      mul_le_mul_of_nonneg_left h_cont_hyp_52 (Nat.cast_nonneg _)
    nlinarith

end Corollaries.LogCotangent
