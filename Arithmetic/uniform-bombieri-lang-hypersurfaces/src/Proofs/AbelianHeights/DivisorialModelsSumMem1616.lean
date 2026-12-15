module
public import Proofs.WittSubspace.DivisorialModelsExistsPred56
public import Proofs.AbelianHeights.CoreArithmeticNs3132LogPrimeExists
public import Proofs.CoreArithmetic.CoreArithmeticNs3132AbelianHeights178
public import Proofs.AbelianHeights.AbelianHeightsNs390BoundsWittSubspaceMvpoly
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.DivisorialModels
open AbcStatement NumberField Height MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs768.HeightTransfer
open Arithmetic2.V.SchemeSetting Arithmetic2.CompleteVarieties Arithmetic2.PolynomialRingsNs264 Real

namespace AbelianHeightsNs416

variable {F : Type} [Field F] [NumberField F]

theorem sum_mem_lem_1616 {f : Place F → ℝ} {S : Set (Place F)} (hS : S.Finite)
    (h : ∀ w, w ∉ S → f w = 0) :
    ∑ᶠ w, f w = ∑ w ∈ hS.toFinset, f w :=
  finsum_eq_sum_of_support_subset f fun w hw => by
    rw [Set.Finite.coe_toFinset]
    by_contra hn
    exact hw (h w hn)

theorem log_height_log_eq_of_supp_lem (hPL : WittSubspaceNs188) {ι : Type} [Fintype ι] (y : ι → F) :
    (fun w : Place F => Real.log (⨆ i, w.norm (y i))).support.Finite ∧
      ∑ᶠ w : Place F, Real.log (⨆ i, w.norm (y i)) = logHeight y := by
  obtain ⟨hm, -, hp, -, hH⟩ := hPL F
  by_cases hy : y = 0
  · have h0 : ∀ w : Place F, Real.log (⨆ i, w.norm (y i)) = 0 := fun w => by
      have : ∀ i, w.norm (y i) = 0 := fun i => (hm w (y i) (y i)).2.2.2.1.mpr (by simp [hy])
      simp [this]
    refine ⟨Set.finite_empty.subset fun w hw => (hw (h0 w)).elim, ?_⟩
    rw [finsum_congr h0, finsum_zero, hy, logHeight_zero]
  · refine ⟨?_, (hH ι y hy).symm⟩
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy
    have : Nonempty ι := ⟨i₀⟩
    refine (Set.finite_iUnion fun i : {i // y i ≠ 0} => (hp (y i) i.2).1).subset fun w hw => ?_
    by_contra hn
    have hn' : ∀ i, y i ≠ 0 → w.norm (y i) = 1 := fun i hi => by
      by_contra h
      exact hn (Set.mem_iUnion.mpr ⟨⟨i, hi⟩, h⟩)
    apply hw
    have hle : ∀ i, w.norm (y i) ≤ 1 := fun i => by
      by_cases hi : y i = 0
      · rw [(hm w (y i) (y i)).2.2.2.1.mpr hi]
        exact zero_le_one
      · exact (hn' i hi).le
    have h1 : (⨆ i, w.norm (y i)) = 1 :=
      le_antisymm (ciSup_le hle) (le_ciSup_of_le (Set.finite_range _).bddAbove i₀ (hn' i₀ hi₀).ge)
    simp [h1]

theorem log_supp_eq_lem_10 (hPL : WittSubspaceNs188) (R : ℕ+) :
    (fun w : Place F => Real.log (w.bound R)).support.Finite := by
  obtain ⟨-, -, hp, -⟩ := hPL F
  have hR : ((R : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr R.ne_zero
  exact (hp _ hR).1.subset fun w hw h1 =>
    hw (by simp only [Place.bound, h1, inv_one, max_self, Real.log_one])

theorem finrank_sum_eq_lem_10 (hC : WittSubspaceNs1084.IsFinrankAbsSumExistsPred2) (P : Pair) (y : Fin (P.M + 1) → F) :
    ∑ᶠ w, IsWittSubspaceExistsPred294 P y w = finrank ℚ F * P.IsPrimeSpectrumIdealNormIdealLtPred4 y := by
  classical
  have hsub : (fun w => IsWittSubspaceExistsPred294 P y w).support ⊆ Set.range Sum.inr := fun w hw => by
    by_contra hn
    apply hw
    show IsWittSubspaceExistsPred294 P y w = 0
    unfold IsWittSubspaceExistsPred294
    exact ite_eq_right_of_eq_false _ _ (eq_false fun ⟨v, core_arithmetic_eq_lem_15176, _⟩ => hn ⟨v, core_arithmetic_eq_lem_15176.symm⟩)
  have hd : (finrank ℚ F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  have h_step_hyp_41612 : ∀ s : ℝ, (finrank ℚ F : ℝ) * (s / finrank ℚ F) = s := fun s => by field_simp
  rw [← finsum_mem_univ, finsum_mem_inter_support_eq _ Set.univ (Set.range Sum.inr)
      (by rw [Set.univ_inter]; exact (Set.inter_eq_right.mpr hsub).symm), finsum_mem_range Sum.inr_injective,
    (hC P F y).1, h_step_hyp_41612]
  refine finsum_congr fun v => ?_
  rw [finsum_eq_if]
  by_cases h : WittSubspaceNs1084.IsInfPlaceFinPlaceFinPlaceExistsPred P y v
  · have h' : ∃ v', (Sum.inr v : Place F) = .inr v' ∧ WittSubspaceNs1084.IsInfPlaceFinPlaceFinPlaceExistsPred P y v' := ⟨v, rfl, h⟩
    unfold IsWittSubspaceExistsPred294
    rw [ite_eq_left_of_eq_true _ _ (eq_true h'), ite_eq_left_of_eq_true _ _ (eq_true h)]
    rfl
  · have h' : ¬ ∃ v', (Sum.inr v : Place F) = .inr v' ∧ WittSubspaceNs1084.IsInfPlaceFinPlaceFinPlaceExistsPred P y v' := by
      rintro ⟨v', core_arithmetic_eq_lem_15176, h''⟩
      cases core_arithmetic_eq_lem_15176
      exact h h''
    unfold IsWittSubspaceExistsPred294
    rw [ite_eq_right_of_eq_false _ _ (eq_false h'), ite_eq_right_of_eq_false _ _ (eq_false h)]

theorem supp_eq_lem_52 (hC : WittSubspaceNs1084.IsFinrankAbsSumExistsPred2) (P : Pair) (y : Fin (P.M + 1) → F)
    (h : ∃ j, aeval y (P.g j) ≠ 0) : (fun w => IsWittSubspaceExistsPred294 P y w).support.Finite :=
  (((hC P F y).2.2 h).image Sum.inr).subset fun w hw => by
    classical
    by_contra hn
    apply hw
    show IsWittSubspaceExistsPred294 P y w = 0
    unfold IsWittSubspaceExistsPred294
    exact ite_eq_right_of_eq_false _ _ (eq_false fun ⟨v, core_arithmetic_eq_lem_15176, hm⟩ => hn ⟨v, hm, core_arithmetic_eq_lem_15176.symm⟩)

omit [NumberField F] in
theorem polynomial_rings_exists_lem_4 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hS : PolynomialRingsNs10.CoreArithmeticNs134 G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : IsWittSubspaceLePred70 g P T) {z : CoreArithmeticNs62 P.K F}
    (hz : IsWittSubspaceMemPred14 (G (G g)) (P.x ∘ T) z) : ∃ j, aeval (z.val ∘ P.x) (P.g j) ≠ 0 := by
  obtain ⟨j, hj⟩ := P.proper
  refine ⟨j, ?_⟩
  have hg : g ≤ G (G g) := (hG.core_arithmetic_le_lem_36 g).le.trans (hG.core_arithmetic_le_lem_36 (G g)).le
  have hx : ∀ b, P.x b ∈ z.A := fun b => hz _ (CoreArithmeticNs3132.artin_galois_prop_lem_3028 hg (hP.2.2.1 b))
  have hq : QuotOfSize g P.x (aeval P.x (P.g j)) :=
    ⟨P.g j, 1, hP.2.2.2 j, ⟨by simp, by simp [MvPolynomial.support_one, Nat.one_le_two_pow]⟩, by simp, by simp⟩
  have ha : AlgOfSize (G g) (P.x ∘ T) (aeval P.x (P.g j)) :=
    (hS.2.1 ⟨P.K, Fin P.n, P.x ∘ T, hP.2.1⟩ g (Fin (P.M + 1))).1 P.x _ hP.2.2.1 hq
  have := (CoreArithmeticNs3132.polynomial_rings_ne_zero_lem_4 hG hS hP.2.1 hz ha hj).2.2.2
  rwa [(AbelianHeightsNs390.polynomial_rings_mem_of_mvpoly_poly_lem_264 z P.x hx (P.g j)).2] at this

end AbelianHeightsNs416

namespace AbelianHeightsNs416

theorem prime_exists_lem {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    g ≤ G^[3] g ∧ G (G^[3] g) ≤ G' g ∧ 2 * (g + 1) * G g ≤ G^[3] g ∧ 2 * (g + 1) * g ≤ G' g ∧
      G g ≤ G' g ∧ G (G g) ≤ G' g ∧ 2 * (G (G^[3] g)).factorial + 1 ≤ G' g := by
  have hG := hL.1
  have a1 : 2 ≤ G^[1] g := by
    have := hG.witt_subspace_le_lem_236 g
    simp only [Function.iterate_one]
    omega
  have a2 : g + 1 ≤ G^[1] g := hG.artin_galois_le_lem_3310 1 g
  have a3 : 2 * (g + 1) ≤ G^[2] g := hG.tensor_liouville_le_lem_8 a1 a2
  have polynomial_rings_le_lem_1128 : G g ≤ G^[2] g := hG.up (i := 1) (by simp) (by norm_num)
  have polynomial_rings_le_lem_1056 : g ≤ G^[2] g := hG.core_arithmetic_le_lem_262 2 g
  have mvpoly_poly_eq_lem_1986 : G (G^[3] g) ≤ G^[4] g := (Function.iterate_succ_apply' G 3 g).ge
  have polynomial_rings_eq_lem_4406 : (G (G^[3] g)).factorial ≤ G^[5] g := hG.core_arithmetic_le_lem_62 mvpoly_poly_eq_lem_1986
  have polynomial_rings_eq_lem_3516 : 2 ≤ G^[5] g := hG.up a1 (by norm_num)
  have polynomial_rings_exists_lem_690 : 2 * (G (G^[3] g)).factorial ≤ G^[6] g := hG.tensor_liouville_le_lem_8 polynomial_rings_eq_lem_3516 polynomial_rings_eq_lem_4406
  have core_arithmetic_le_lem_4402 : 1 ≤ G^[6] g := hG.up (le_trans (by norm_num : 1 ≤ 2) a1) (by norm_num)
  exact ⟨hG.core_arithmetic_le_lem_262 3 g, hL.le mvpoly_poly_eq_lem_1986 (by norm_num), hG.tensor_liouville_le_lem_8 a3 polynomial_rings_le_lem_1128, hL.le (hG.tensor_liouville_le_lem_8 a3 polynomial_rings_le_lem_1056) (by norm_num),
    hL.le (i := 1) (by simp) (by norm_num), hL.le (i := 2) (Function.iterate_succ_apply' G 1 g).ge (by norm_num),
    hL.le (hG.log_le_lem_14 polynomial_rings_exists_lem_690 core_arithmetic_le_lem_4402) (by norm_num)⟩

end AbelianHeightsNs416

open AbelianHeightsNs416 in
theorem abelian_heights_eq_lem_1954 : AbelianHeightsNs416 := by
  intro hPL hC G G' hL hS h_step_hyp_36616 h_mem_hyp_3406 e err h_mem_hyp_3848 g P T m k N f h_step_hyp_48964 hD hf core_arithmetic_eq_zero_lem_46 F _ _ z hz
  have hG := hL.1
  obtain ⟨hg1, h_le_hyp_13534, hc1, norm_le_lem_26, h_le_hyp_724, h_step_hyp_44150, hfac⟩ := prime_exists_lem hL g
  generalize G^[3] g = g₁ at hg1 h_le_hyp_13534 hc1 hfac
  obtain ⟨-, hb, -, hN, -⟩ := hPL F
  have h_mem_hyp_1534 : ∀ {l : ℕ}, l ≤ G' g → IsWittSubspaceMemPred14 l (P.x ∘ T) z := fun hl =>
    CoreArithmeticNs3132.core_arithmetic_prop_lem_2374 (hl.trans (Nat.le_add_left _ _)) hz
  have h_step_hyp_60592 : IsWittSubspaceLePred192 g₁ P T m k f :=
    ⟨AbelianHeightsNs390.abelian_heights_prop_lem_648 hg1 h_step_hyp_48964.1, h_step_hyp_48964.2.1.trans hg1, fun i => AbelianHeightsNs390.artin_galois_prop_lem_1126 hg1 (h_step_hyp_48964.2.2 i)⟩
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  set a1 : Place F → ℝ := fun w => Real.log (⨆ i, w.norm (z.val (f i)))
  set a2 : Place F → ℝ := fun w => Real.log (⨆ b, w.norm (z.val (P.x b)))
  set c : Place F → ℝ := fun w =>
    ∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))
  set mt : Place F → ℝ := fun w => IsWittSubspaceExistsPred294 P (z.val ∘ P.x) w
  set B : Place F → ℝ := fun w => Real.log (w.bound (factorial_2 (G g₁)))
  have hloc : ∀ w : Place F, ∃ u, IsFrame (G g₁) P T u ∧ a1 w - k * a2 w ≤
      m * (Real.log (w.norm (z.val (P.matrixDetDef_90 u))) - IsAbelianHeightsExistsPred190 w (z.val ∘ u) + mt w) + B w +
        c w / ((g₁ : ℝ) + 1) := fun w => h_mem_hyp_3406 g₁ P T m k N f h_step_hyp_60592 hD hf core_arithmetic_eq_zero_lem_46 F z w (h_mem_hyp_1534 h_le_hyp_13534)
  obtain ⟨-, h_le_hyp_974⟩ := h_step_hyp_36616 g P T m k N f h_step_hyp_48964 hD
  obtain ⟨hcf, hcs⟩ := h_le_hyp_974 F z (h_mem_hyp_1534 h_le_hyp_724)
  have hcs' : ∑ᶠ w, c w ≤ G g * (finrank ℚ F + logHeight (z.val ∘ P.x)) := hcs
  have polynomial_rings_lt_lem_106 : a1.support.Finite ∧ ∑ᶠ w, a1 w = logHeight (z.val ∘ f) := log_height_log_eq_of_supp_lem hPL (z.val ∘ f)
  have matrix_linear_eq_lem_2406 : a2.support.Finite ∧ ∑ᶠ w, a2 w = logHeight (z.val ∘ P.x) := log_height_log_eq_of_supp_lem hPL (z.val ∘ P.x)
  have h_supp_finite_hyp_6 : mt.support.Finite := supp_eq_lem_52 hC P _ (polynomial_rings_exists_lem_4 hG hS h_step_hyp_48964.1 (h_mem_hyp_1534 h_step_hyp_44150))
  have h_sum_hyp_154 : ∑ᶠ w, mt w = finrank ℚ F * P.IsPrimeSpectrumIdealNormIdealLtPred4 (z.val ∘ P.x) := finrank_sum_eq_lem_10 hC P _
  have hBf : B.support.Finite := log_supp_eq_lem_10 hPL _
  have hX : 0 ≤ logHeight (z.val ∘ P.x) := by
    refine CoreArithmeticNs3132.log_height_le_lem_2 hPL _ 0 ?_
    show z.val (P.x 0) = 1
    rw [P.x_zero, AbelianHeightsNs390.polynomial_rings_eq_lem_4206 z (one_mem _)]
    exact map_one z.φ
  set S := a1.support ∪ a2.support ∪ c.support ∪ mt.support ∪ B.support with hSd
  have h_finite_hyp_88 : S.Finite := (((polynomial_rings_lt_lem_106.1.union matrix_linear_eq_lem_2406.1).union hcf).union h_supp_finite_hyp_6).union hBf
  have h_step_hyp_21172 : ∀ w, w ∉ S → a1 w = 0 ∧ a2 w = 0 ∧ c w = 0 ∧ mt w = 0 ∧ B w = 0 := fun w hw => by
    simp only [hSd, Set.mem_union, Function.mem_support, not_or, not_not] at hw
    tauto
  have e1 : ∑ w ∈ h_finite_hyp_88.toFinset, a1 w = logHeight (z.val ∘ f) := by
    rw [← sum_mem_lem_1616 h_finite_hyp_88 fun w hw => (h_step_hyp_21172 w hw).1]
    exact polynomial_rings_lt_lem_106.2
  have e2 : ∑ w ∈ h_finite_hyp_88.toFinset, a2 w = logHeight (z.val ∘ P.x) := by
    rw [← sum_mem_lem_1616 h_finite_hyp_88 fun w hw => (h_step_hyp_21172 w hw).2.1]
    exact matrix_linear_eq_lem_2406.2
  have matrix_linear_eq_lem_9940 : ∑ w ∈ h_finite_hyp_88.toFinset, c w ≤ G g * (finrank ℚ F + logHeight (z.val ∘ P.x)) := by
    rw [← sum_mem_lem_1616 h_finite_hyp_88 fun w hw => (h_step_hyp_21172 w hw).2.2.1]
    exact hcs'
  have matrix_linear_eq_lem_662 : ∑ w ∈ h_finite_hyp_88.toFinset, mt w = finrank ℚ F * P.IsPrimeSpectrumIdealNormIdealLtPred4 (z.val ∘ P.x) := by
    rw [← sum_mem_lem_1616 h_finite_hyp_88 fun w hw => (h_step_hyp_21172 w hw).2.2.2.1]
    exact h_sum_hyp_154
  have matrix_linear_eq_lem_8308 : ∑ w ∈ h_finite_hyp_88.toFinset, B w = 2 * finrank ℚ F * Real.log ((G g₁).factorial : ℝ) := by
    rw [← sum_mem_lem_1616 h_finite_hyp_88 fun w hw => (h_step_hyp_21172 w hw).2.2.2.2]
    exact hN _
  have hg0 : (0 : ℝ) < g + 1 := by positivity
  have ha : (G g : ℝ) / (g₁ + 1) ≤ 1 / (2 * (g + 1)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : ((2 * (g + 1) * G g : ℕ) : ℝ) ≤ g₁ := by exact_mod_cast hc1
    push_cast at this
    nlinarith
  have ha0 : 0 ≤ (G g : ℝ) / (g₁ + 1) := by positivity
  have hgp : (1 : ℝ) ≤ G' g := by
    have := (hG.core_arithmetic_le_lem_36 g).trans_le h_le_hyp_724
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by omega))
  have h_le_hyp_1738 : 1 / (2 * ((g : ℝ) + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have := (Nat.cast_nonneg g : (0 : ℝ) ≤ g)
    linarith
  set IsDiffOnDiffNormMemPred := logHeight (z.val ∘ f)
  set X := logHeight (z.val ∘ P.x)
  set prod_eq_of_matrix_sum_lem := P.IsPrimeSpectrumIdealNormIdealLtPred4 (z.val ∘ P.x)
  set d : ℝ := (finrank ℚ F : ℝ)
  set E := err (G' g) (finrank ℚ F) (Real.log |(discr F : ℝ)|)
  set a : ℝ := (G g : ℝ) / (g₁ + 1)
  have h_step_hyp_59630 : (∑ w ∈ h_finite_hyp_88.toFinset, c w) / ((g₁ : ℝ) + 1) ≤ a * d + a * X := by
    have : a * ((g₁ : ℝ) + 1) = G g := div_mul_cancel₀ _ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    calc ∑ w ∈ h_finite_hyp_88.toFinset, c w ≤ G g * (d + X) := matrix_linear_eq_lem_9940
      _ = (a * ((g₁ : ℝ) + 1)) * (d + X) := by rw [this]
      _ = (a * d + a * X) * ((g₁ : ℝ) + 1) := by ring
  have h_lt_hyp_2120 : a * X ≤ 1 / (2 * (g + 1)) * X := mul_le_mul_of_nonneg_right ha hX
  have h_mem_hyp_2866 : X / d * d = X := div_mul_cancel₀ X hd.ne'
  rcases Nat.eq_zero_or_pos m with h0 | h_lt_hyp_344
  ·
    right
    have hm0 : (m : ℝ) = 0 := by exact_mod_cast h0
    have hsum : ∑ w ∈ h_finite_hyp_88.toFinset, (a1 w - k * a2 w) ≤
        ∑ w ∈ h_finite_hyp_88.toFinset, (B w + c w / ((g₁ : ℝ) + 1)) :=
      Finset.sum_le_sum fun w _ => by
        obtain ⟨u, -, hw⟩ := hloc w
        rw [hm0, zero_mul, zero_add] at hw
        exact hw
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, e1, e2, matrix_linear_eq_lem_8308] at hsum
    have diff_on_diff_exists_lem_8 : Real.log ((G g₁).factorial : ℝ) ≤ (G g₁).factorial := by
      have := Real.log_le_sub_one_of_pos (x := ((G g₁).factorial : ℝ)) (by positivity)
      linarith
    have h_step_hyp_6606 : 2 * ((G g₁).factorial : ℝ) + 1 ≤ G' g := by exact_mod_cast hfac
    have hdl : d * (2 * Real.log ((G g₁).factorial : ℝ)) ≤ d * (2 * (G g₁).factorial) :=
      mul_le_mul_of_nonneg_left (by linarith) hd.le
    have h_le_hyp_6016 : a * d ≤ 1 * d := mul_le_mul_of_nonneg_right (ha.trans h_le_hyp_1738) hd.le
    have hfd : d * (2 * (G g₁).factorial + 1) ≤ d * G' g := mul_le_mul_of_nonneg_left h_step_hyp_6606 hd.le
    have hX2 : 1 / (2 * ((g : ℝ) + 1)) * X ≤ 1 / (g + 1) * X := by
      refine mul_le_mul_of_nonneg_right ?_ hX
      rw [div_le_div_iff₀ (by positivity) hg0]
      linarith
    have key : IsDiffOnDiffNormMemPred ≤ (k + 1 / (g + 1)) * X + G' g * d := by linarith
    simp only [hm0, zero_mul, zero_div, zero_add]
    rw [div_le_iff₀ hd]
    calc IsDiffOnDiffNormMemPred ≤ (k + 1 / (g + 1)) * X + G' g * d := key
      _ = (k + 1 / (g + 1)) * (X / d * d) + G' g * d := by rw [h_mem_hyp_2866]
      _ = _ := by ring
  ·
    have hM1 : (1 : ℝ) ≤ m := by exact_mod_cast h_lt_hyp_344
    have hM : (0 : ℝ) < m := by linarith
    rcases h_mem_hyp_3848 (G' g) P T (AbelianHeightsNs390.abelian_heights_prop_lem_648 ((hG.core_arithmetic_le_lem_36 g).le.trans h_le_hyp_724) h_step_hyp_48964.1) hD F z
      (CoreArithmeticNs3132.core_arithmetic_prop_lem_2374 (Nat.le_add_right _ _) hz) with hex | matrix_eq_lem_1888
    · exact Or.inl hex
    right
    set ℓ : Place F → ℝ := fun w => (a1 w - k * a2 w - c w / ((g₁ : ℝ) + 1)) / m - mt w with h_has_deriv_hyp_8
    have h_step_hyp_7750 : ∀ w, w ∉ S → ℓ w = 0 := fun w hw => by
      obtain ⟨h1, h2, h3, h4, -⟩ := h_step_hyp_21172 w hw
      simp only [h_has_deriv_hyp_8, h1, h2, h3, h4]
      ring
    have h_step_hyp_6766 : ℓ.support.Finite := h_finite_hyp_88.subset fun w hw => by
      by_contra hn
      exact hw (h_step_hyp_7750 w hn)
    have hbound : ∀ w : Place F, ∃ u : Fin P.n → P.K, (∀ i, AlgOfSize (G' g) (P.x ∘ T) (u i)) ∧
        P.matrixDetDef_90 u ≠ 0 ∧ ℓ w ≤ Real.log (w.norm (z.val (P.matrixDetDef_90 u))) - IsAbelianHeightsExistsPred190 w (z.val ∘ u) +
          Real.log (w.bound (factorial_2 (G' g))) := by
      intro w
      obtain ⟨u, ⟨hu, matrix_eq_zero_lem_168⟩, hw⟩ := hloc w
      refine ⟨u, fun i => CoreArithmeticNs3132.artin_galois_prop_lem_3028 h_le_hyp_13534 (hu i), matrix_eq_zero_lem_168, ?_⟩
      have hB1 : 1 ≤ w.bound (factorial_2 (G g₁)) := (hb w _ 1).1
      have hB0 : 0 ≤ B w := Real.log_nonneg hB1
      have h_nat_deg_eq_hyp_30 : B w ≤ Real.log (w.bound (factorial_2 (G' g))) :=
        Real.log_le_log (by linarith) (CoreArithmeticNs3132.abelian_heights_le_lem_422 hPL w h_le_hyp_13534)
      have val_fld_3706 : Real.log (w.bound (factorial_2 (G' g))) ≤ Real.log (w.bound (factorial_2 (G' g))) * m :=
        le_mul_of_one_le_right (hB0.trans h_nat_deg_eq_hyp_30) hM1
      simp only [h_has_deriv_hyp_8]
      rw [sub_le_iff_le_add, div_le_iff₀ hM]
      linarith
    have hl := matrix_eq_lem_1888 ℓ h_step_hyp_6766 hbound
    rw [sum_mem_lem_1616 h_finite_hyp_88 h_step_hyp_7750] at hl
    have hsplit : ∑ w ∈ h_finite_hyp_88.toFinset, ℓ w =
        (IsDiffOnDiffNormMemPred - k * X - (∑ w ∈ h_finite_hyp_88.toFinset, c w) / ((g₁ : ℝ) + 1)) / m - d * prod_eq_of_matrix_sum_lem := by
      rw [← e1, ← e2, ← matrix_linear_eq_lem_662]
      simp only [h_has_deriv_hyp_8, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    rw [hsplit] at hl
    have witt_subspace_eq_lem_336 : IsDiffOnDiffNormMemPred - k * X - (∑ w ∈ h_finite_hyp_88.toFinset, c w) / ((g₁ : ℝ) + 1) ≤
        (d * prod_eq_of_matrix_sum_lem + 1 / ((G' g : ℝ) + 1) * X + E) * m := by
      rw [← div_le_iff₀ hM]
      linarith
    have hb' : (m : ℝ) / ((G' g : ℝ) + 1) ≤ 1 / (2 * (g + 1)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : ((2 * (g + 1) * g : ℕ) : ℝ) ≤ G' g := by exact_mod_cast norm_le_lem_26
      have h2 : (m : ℝ) ≤ g := by exact_mod_cast (by have := h_step_hyp_48964.2.1; omega : m ≤ g)
      push_cast at h1
      nlinarith [mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 * ((g : ℝ) + 1))]
    have h_le_hyp_12828 : (m : ℝ) / ((G' g : ℝ) + 1) * X ≤ 1 / (2 * (g + 1)) * X := mul_le_mul_of_nonneg_right hb' hX
    have h_eq_hyp_2828 : 1 / ((G' g : ℝ) + 1) * X * m = (m : ℝ) / ((G' g : ℝ) + 1) * X := by ring
    have h_le_hyp_6016 : a * d ≤ G' g * d := mul_le_mul_of_nonneg_right ((ha.trans h_le_hyp_1738).trans hgp) hd.le
    have hh : 1 / (2 * ((g : ℝ) + 1)) + 1 / (2 * ((g : ℝ) + 1)) = 1 / (g + 1) := by
      rw [← add_div, div_eq_div_iff (by positivity) hg0.ne']
      ring
    have h_step_hyp_25484 : 1 / (2 * ((g : ℝ) + 1)) * X + 1 / (2 * ((g : ℝ) + 1)) * X = 1 / (g + 1) * X := by
      rw [← add_mul, hh]
    have key : IsDiffOnDiffNormMemPred ≤ m * prod_eq_of_matrix_sum_lem * d + (k + 1 / (g + 1)) * X + m * E + G' g * d := by linarith
    have h_step_hyp_434 : m * E / d * d = m * E := div_mul_cancel₀ _ hd.ne'
    rw [div_le_iff₀ hd]
    calc IsDiffOnDiffNormMemPred ≤ m * prod_eq_of_matrix_sum_lem * d + (k + 1 / (g + 1)) * X + m * E + G' g * d := key
      _ = m * prod_eq_of_matrix_sum_lem * d + (k + 1 / (g + 1)) * (X / d * d) + m * E / d * d + G' g * d := by rw [h_mem_hyp_2866, h_step_hyp_434]
      _ = _ := by ring

end Arithmetic2.DivisorialModels
