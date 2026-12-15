module
public import Proofs.PolynomialRings.PolynomialRingsNs1842LogLe14
public import Proofs.AbelianHeights.DivisorialModelsSumMem1616

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs1842
open AbcStatement NumberField Height MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.SchemeSetting Arithmetic2.CompleteVarieties
open Arithmetic2.PolynomialRingsNs264 Arithmetic2.DivisorialModels Real

namespace AbelianHeightsNs286

variable {a : ℕ} {G G' : ℕ → ℕ}

theorem abelian_heights_le_lem_248 (hS : CoreArithmeticNs24 a G G') {g j s : ℕ} (hs : G'^[(j + 1) * G' g] g ≤ s) :
    G^[2 * (j + 1) * G g] g ≤ s ∧ G (G g) ≤ s ∧ 2 * (j + 1) * g ≤ s ∧ 1 ≤ G g := by
  have hG := hS.1
  have h1 : G g ≤ G' g := by simpa using hS.le (i := 1) (by norm_num) (le_refl g)
  have h2 : g ≤ G g := by have := hG.log_le_lem_14 g; omega
  have hpos : 1 ≤ G g := by have := hG.log_le_lem_14 g; omega
  have h3 : 2 * (j + 1) * G g ≤ 99 * ((j + 1) * G' g) :=
    calc 2 * (j + 1) * G g = 2 * ((j + 1) * G g) := by ring
      _ ≤ 99 * ((j + 1) * G' g) := Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul_left _ h1)
  have h_step_hyp_24042 : G^[2 * (j + 1) * G g] g ≤ s := (hS.core_arithmetic_le_lem_2330 h3 g).trans hs
  refine ⟨h_step_hyp_24042, ?_, ?_, hpos⟩
  · have h4 : G^[2] g ≤ G^[2 * (j + 1) * G g] g :=
      hG.combinatorics_graph_le_lem_1586 (Nat.le_mul_of_pos_right _ hpos |>.trans' (by omega)) le_rfl
    exact h4.trans h_step_hyp_24042
  · exact (Nat.mul_le_mul_left (2 * (j + 1)) h2).trans
      ((Nat.le_add_left _ _).trans ((hG.artin_galois_le_lem_3310 _ g).trans h_step_hyp_24042))

theorem witt_subspace_exists_of_mvpoly_poly_lem (hG : ArtinGaloisNs2378 a G) {g s : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hT : IsPolynomialRingsLePred166 a P T) (hP : IsWittSubspaceLePred70 g P T) (hs : G (G g) ≤ s) {F : Type} [Field F] {z : CoreArithmeticNs62 P.K F}
    (hz : IsWittSubspaceMemPred14 s (P.x ∘ T) z) : ∃ j, aeval (z.val ∘ P.x) (P.g j) ≠ 0 := by
  obtain ⟨j, hj⟩ := P.proper
  refine ⟨j, ?_⟩
  have hg : g ≤ s := le_trans (by have := hG.log_le_lem_14 g; have := hG.log_le_lem_14 (G g); omega) hs
  have hx : ∀ b, P.x b ∈ z.A := fun b =>
    hz _ (CompleteVarieties.CoreArithmeticNs3132.artin_galois_prop_lem_3028 hg (hP.2.2.1 b))
  have hq : QuotOfSize g P.x (aeval P.x (P.g j)) :=
    ⟨P.g j, 1, hP.2.2.2 j, ⟨by simp, by simp [MvPolynomial.support_one, Nat.one_le_two_pow]⟩, by simp, by simp⟩
  have hcard : Fintype.card (Fin (P.M + 1)) ≤ (a + 2) ^ 2 := by
    rw [Fintype.card_fin]
    have := hT.2.2
    nlinarith
  have ha : AlgOfSize (G g) (P.x ∘ T) (aeval P.x (P.g j)) :=
    (hG.field P.K P.n (P.x ∘ T) hT.1 hT.2.1).quot g (Fin (P.M + 1)) P.x _ hcard hP.2.2.1 hq
  have h0 : z.val (aeval P.x (P.g j)) ≠ 0 := left_ne_zero_of_mul_eq_one (hG.polynomial_rings_ne_zero_lem_4 hT.1.1 hs hz ha hj)
  rwa [(AbelianHeightsNs390.polynomial_rings_mem_of_mvpoly_poly_lem_264 z P.x hx (P.g j)).2] at h0

end AbelianHeightsNs286

open AbelianHeightsNs286 in
theorem abelian_heights_eq_lem_2126 : AbelianHeightsNs286 := by
  intro hPL hC a G G' hS h_step_hyp_36616 h_mem_hyp_3406 g j s N E P T m k r f hT h_step_hyp_48964 hD hf core_arithmetic_eq_zero_lem_46 hs F _ _ z hz
  have hG := hS.1
  obtain ⟨h_step_hyp_24042, h_step_hyp_1144, hjs, val_fld_2938⟩ := abelian_heights_le_lem_248 hS hs
  have h_le_hyp_6126 : G g ≤ s := le_trans (by have := hG.log_le_lem_14 (G g); omega) h_step_hyp_1144
  obtain ⟨-, hb, -, hN, -⟩ := hPL F
  obtain ⟨j₁, hj₁⟩ : ∃ j₁, j₁ + 1 = 2 * (j + 1) * G g :=
    ⟨_, Nat.sub_add_cancel (Nat.mul_pos (by omega) val_fld_2938 : 0 < 2 * (j + 1) * G g)⟩
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  set a1 : Place F → ℝ := fun w => log (⨆ i, w.norm (z.val (f i)))
  set a2 : Place F → ℝ := fun w => log (⨆ b, w.norm (z.val (P.x b)))
  set c : Place F → ℝ := fun w =>
    ∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))
  set mt : Place F → ℝ := fun w => IsWittSubspaceExistsPred294 P (z.val ∘ P.x) w
  set B : Place F → ℝ := fun w => log (w.bound N)
  have hloc : ∀ w : Place F, ∃ u, IsFrame s P T u ∧ a1 w - k * a2 w ≤
      m * (log (w.norm (z.val (P.matrixDetDef_90 u))) - IsAbelianHeightsExistsPred190 w (z.val ∘ u) + mt w) + (m + 1) * B w +
        c w / ((j₁ : ℝ) + 1) :=
    fun w => h_mem_hyp_3406 g j₁ s N E P T m k r f hT h_step_hyp_48964 hD hf core_arithmetic_eq_zero_lem_46 (by rw [hj₁]; exact h_step_hyp_24042) F z w hz
  obtain ⟨-, h_le_hyp_974⟩ := h_step_hyp_36616 g P T m k r f hT h_step_hyp_48964 hD
  obtain ⟨hcf, hcs⟩ := h_le_hyp_974 F z (CompleteVarieties.CoreArithmeticNs3132.core_arithmetic_prop_lem_2374 h_le_hyp_6126 hz.generic)
  have hcs' : ∑ᶠ w, c w ≤ G g * (finrank ℚ F + logHeight (z.val ∘ P.x)) := hcs
  have polynomial_rings_lt_lem_106 : a1.support.Finite ∧ ∑ᶠ w, a1 w = logHeight (z.val ∘ f) := AbelianHeightsNs416.log_height_log_eq_of_supp_lem hPL (z.val ∘ f)
  have matrix_linear_eq_lem_2406 : a2.support.Finite ∧ ∑ᶠ w, a2 w = logHeight (z.val ∘ P.x) :=
    AbelianHeightsNs416.log_height_log_eq_of_supp_lem hPL (z.val ∘ P.x)
  have h_supp_finite_hyp_6 : mt.support.Finite :=
    AbelianHeightsNs416.supp_eq_lem_52 hC P _ (witt_subspace_exists_of_mvpoly_poly_lem hG hT h_step_hyp_48964.1 h_step_hyp_1144 hz.generic)
  have h_sum_hyp_154 : ∑ᶠ w, mt w = finrank ℚ F * P.IsPrimeSpectrumIdealNormIdealLtPred4 (z.val ∘ P.x) := AbelianHeightsNs416.finrank_sum_eq_lem_10 hC P _
  have hBf : B.support.Finite := AbelianHeightsNs416.log_supp_eq_lem_10 hPL _
  have hX : 0 ≤ logHeight (z.val ∘ P.x) := by
    refine CompleteVarieties.CoreArithmeticNs3132.log_height_le_lem_2 hPL _ 0 ?_
    show z.val (P.x 0) = 1
    rw [P.x_zero, AbelianHeightsNs390.polynomial_rings_eq_lem_4206 z (one_mem _)]
    exact map_one z.φ
  have h_log_le_hyp_632 : 0 ≤ log ((N : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast N.one_le)
  set S := a1.support ∪ a2.support ∪ c.support ∪ mt.support ∪ B.support with hSd
  have h_finite_hyp_88 : S.Finite := (((polynomial_rings_lt_lem_106.1.union matrix_linear_eq_lem_2406.1).union hcf).union h_supp_finite_hyp_6).union hBf
  have h_step_hyp_21172 : ∀ w, w ∉ S → a1 w = 0 ∧ a2 w = 0 ∧ c w = 0 ∧ mt w = 0 ∧ B w = 0 := fun w hw => by
    simp only [hSd, Set.mem_union, Function.mem_support, not_or, not_not] at hw
    tauto
  have e1 : ∑ w ∈ h_finite_hyp_88.toFinset, a1 w = logHeight (z.val ∘ f) := by
    rw [← AbelianHeightsNs416.sum_mem_lem_1616 h_finite_hyp_88 fun w hw => (h_step_hyp_21172 w hw).1]
    exact polynomial_rings_lt_lem_106.2
  have e2 : ∑ w ∈ h_finite_hyp_88.toFinset, a2 w = logHeight (z.val ∘ P.x) := by
    rw [← AbelianHeightsNs416.sum_mem_lem_1616 h_finite_hyp_88 fun w hw => (h_step_hyp_21172 w hw).2.1]
    exact matrix_linear_eq_lem_2406.2
  have matrix_linear_eq_lem_9940 : ∑ w ∈ h_finite_hyp_88.toFinset, c w ≤ G g * (finrank ℚ F + logHeight (z.val ∘ P.x)) := by
    rw [← AbelianHeightsNs416.sum_mem_lem_1616 h_finite_hyp_88 fun w hw => (h_step_hyp_21172 w hw).2.2.1]
    exact hcs'
  have matrix_linear_eq_lem_662 : ∑ w ∈ h_finite_hyp_88.toFinset, mt w = finrank ℚ F * P.IsPrimeSpectrumIdealNormIdealLtPred4 (z.val ∘ P.x) := by
    rw [← AbelianHeightsNs416.sum_mem_lem_1616 h_finite_hyp_88 fun w hw => (h_step_hyp_21172 w hw).2.2.2.1]
    exact h_sum_hyp_154
  have matrix_linear_eq_lem_8308 : ∑ w ∈ h_finite_hyp_88.toFinset, B w = 2 * finrank ℚ F * log ((N : ℕ) : ℝ) := by
    rw [← AbelianHeightsNs416.sum_mem_lem_1616 h_finite_hyp_88 fun w hw => (h_step_hyp_21172 w hw).2.2.2.2]
    exact hN N
  set IsDiffOnDiffNormMemPred := logHeight (z.val ∘ f)
  set X := logHeight (z.val ∘ P.x)
  set prod_eq_of_matrix_sum_lem := P.IsPrimeSpectrumIdealNormIdealLtPred4 (z.val ∘ P.x)
  set d : ℝ := (finrank ℚ F : ℝ)
  have hj0 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have matrix_eq_zero_lem_168 : (j₁ : ℝ) + 1 = 2 * ((j : ℝ) + 1) * G g := by exact_mod_cast hj₁
  have h_lt_hyp_2122 : (0 : ℝ) < G g := by exact_mod_cast val_fld_2938
  have h_step_hyp_59630 : (∑ w ∈ h_finite_hyp_88.toFinset, c w) / ((j₁ : ℝ) + 1) ≤ (d + X) / (2 * ((j : ℝ) + 1)) := by
    rw [matrix_eq_zero_lem_168, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (∑ w ∈ h_finite_hyp_88.toFinset, c w) * (2 * ((j : ℝ) + 1)) ≤ G g * (d + X) * (2 * ((j : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right matrix_linear_eq_lem_9940 (by positivity)
      _ = (d + X) * (2 * ((j : ℝ) + 1) * G g) := by ring
  have hh : 1 / (2 * ((j : ℝ) + 1)) + 1 / (2 * ((j : ℝ) + 1)) = 1 / ((j : ℝ) + 1) := by
    rw [← add_div, div_eq_div_iff (by positivity) hj0.ne']
    ring
  have h_step_hyp_41760 : 1 / (2 * ((j : ℝ) + 1)) * X + 1 / (2 * ((j : ℝ) + 1)) * X = 1 / ((j : ℝ) + 1) * X := by
    rw [← add_mul, hh]
  have he1 : 1 / (2 * ((j : ℝ) + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
    linarith
  have hed : 1 / (2 * ((j : ℝ) + 1)) * d ≤ d := mul_le_of_le_one_left hd.le he1
  have h_eq_hyp_9238 : (d + X) / (2 * ((j : ℝ) + 1)) = 1 / (2 * ((j : ℝ) + 1)) * d + 1 / (2 * ((j : ℝ) + 1)) * X := by
    ring
  have h_le_hyp_7720 : 0 ≤ d * log ((N : ℕ) : ℝ) := mul_nonneg hd.le h_log_le_hyp_632
  have heX : 0 ≤ 1 / (2 * ((j : ℝ) + 1)) * X := mul_nonneg (by positivity) hX
  have h_mem_hyp_2866 : X / d * d = X := div_mul_cancel₀ X hd.ne'
  rcases Nat.eq_zero_or_pos m with h0 | h_lt_hyp_344
  ·
    have hm0 : (m : ℝ) = 0 := by exact_mod_cast h0
    have hsum : ∑ w ∈ h_finite_hyp_88.toFinset, (a1 w - k * a2 w) ≤
        ∑ w ∈ h_finite_hyp_88.toFinset, (B w + c w / ((j₁ : ℝ) + 1)) :=
      Finset.sum_le_sum fun w _ => by
        obtain ⟨u, -, hw⟩ := hloc w
        simp only [hm0, zero_mul, zero_add, one_mul] at hw
        exact hw
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, e1, e2, matrix_linear_eq_lem_8308] at hsum
    have key : IsDiffOnDiffNormMemPred ≤ k * X + 1 / ((j : ℝ) + 1) * X + d + 2 * d * log ((N : ℕ) : ℝ) := by linarith
    rw [div_le_iff₀ hd]
    calc IsDiffOnDiffNormMemPred ≤ k * X + 1 / ((j : ℝ) + 1) * X + d + 2 * d * log ((N : ℕ) : ℝ) := key
      _ = (k + 1 / ((j : ℝ) + 1)) * (X / d * d) + (2 * log ((N : ℕ) : ℝ) + 1) * d := by rw [h_mem_hyp_2866]; ring
      _ = _ := by rw [hm0]; ring
  ·
    have hM1 : (1 : ℝ) ≤ m := by exact_mod_cast h_lt_hyp_344
    have hM : (0 : ℝ) < m := by linarith
    set ℓ : Place F → ℝ := fun w => (a1 w - k * a2 w - c w / ((j₁ : ℝ) + 1)) / m - mt w with h_has_deriv_hyp_8
    have h_step_hyp_7750 : ∀ w, w ∉ S → ℓ w = 0 := fun w hw => by
      obtain ⟨h1, h2, h3, h4, -⟩ := h_step_hyp_21172 w hw
      simp only [h_has_deriv_hyp_8, h1, h2, h3, h4]
      ring
    have h_step_hyp_6766 : ℓ.support.Finite := h_finite_hyp_88.subset fun w hw => by
      by_contra hn
      exact hw (h_step_hyp_7750 w hn)
    have hbound : ∀ w : Place F, ∃ u, IsFrame s P T u ∧
        ℓ w ≤ log (w.norm (z.val (P.matrixDetDef_90 u))) - IsAbelianHeightsExistsPred190 w (z.val ∘ u) + log (w.bound (N * N)) := by
      intro w
      obtain ⟨u, hu, hw⟩ := hloc w
      refine ⟨u, hu, ?_⟩
      obtain ⟨hB1, val_fld_3706, -⟩ := hb w N N
      have hB0 : 0 ≤ B w := Real.log_nonneg hB1
      have h_nat_deg_eq_hyp_30 : log (w.bound (N * N)) = 2 * B w := by
        rw [val_fld_3706, Real.log_mul (by linarith) (by linarith)]
        ring
      have h_le_hyp_2006 : B w * 1 ≤ B w * m := mul_le_mul_of_nonneg_left hM1 hB0
      rw [h_nat_deg_eq_hyp_30]
      simp only [h_has_deriv_hyp_8]
      rw [sub_le_iff_le_add, div_le_iff₀ hM]
      linarith
    have hl := hz.frames (N * N) ℓ h_step_hyp_6766 hbound
    rw [AbelianHeightsNs416.sum_mem_lem_1616 h_finite_hyp_88 h_step_hyp_7750] at hl
    have hsplit : ∑ w ∈ h_finite_hyp_88.toFinset, ℓ w =
        (IsDiffOnDiffNormMemPred - k * X - (∑ w ∈ h_finite_hyp_88.toFinset, c w) / ((j₁ : ℝ) + 1)) / m - d * prod_eq_of_matrix_sum_lem := by
      rw [← e1, ← e2, ← matrix_linear_eq_lem_662]
      simp only [h_has_deriv_hyp_8, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    have hNN : log (((N * N : ℕ+) : ℕ) : ℝ) = 2 * log ((N : ℕ) : ℝ) := by
      have val_fld_4070 : ((N : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
      rw [PNat.mul_coe, Nat.cast_mul, Real.log_mul val_fld_4070 val_fld_4070]
      ring
    rw [hsplit, hNN] at hl
    have witt_subspace_eq_lem_336 : IsDiffOnDiffNormMemPred - k * X - (∑ w ∈ h_finite_hyp_88.toFinset, c w) / ((j₁ : ℝ) + 1) ≤
        (d * prod_eq_of_matrix_sum_lem + 1 / ((s : ℝ) + 1) * X + E + 2 * d * (2 * log ((N : ℕ) : ℝ))) * m := by
      rw [← div_le_iff₀ hM]
      linarith
    have hb' : (m : ℝ) / ((s : ℝ) + 1) ≤ 1 / (2 * ((j : ℝ) + 1)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : ((2 * (j + 1) * g : ℕ) : ℝ) ≤ s := by exact_mod_cast hjs
      have h2 : (m : ℝ) ≤ g := by exact_mod_cast (by have := h_step_hyp_48964.2.1; omega : m ≤ g)
      push_cast at h1
      nlinarith [mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 * ((j : ℝ) + 1))]
    have h_le_hyp_12828 : (m : ℝ) / ((s : ℝ) + 1) * X ≤ 1 / (2 * ((j : ℝ) + 1)) * X := mul_le_mul_of_nonneg_right hb' hX
    have h_eq_hyp_2828 : 1 / ((s : ℝ) + 1) * X * m = (m : ℝ) / ((s : ℝ) + 1) * X := by ring
    have hmN : 0 ≤ (m : ℝ) * (d * log ((N : ℕ) : ℝ)) := mul_nonneg hM.le h_le_hyp_7720
    have key : IsDiffOnDiffNormMemPred ≤ m * prod_eq_of_matrix_sum_lem * d + (k + 1 / ((j : ℝ) + 1)) * X + m * E +
        (4 * m + 2) * log ((N : ℕ) : ℝ) * d + d := by
      linarith
    have h_tot_deg_le_hyp_34 : m * E / d * d = m * E := div_mul_cancel₀ _ hd.ne'
    rw [div_le_iff₀ hd]
    calc IsDiffOnDiffNormMemPred ≤ m * prod_eq_of_matrix_sum_lem * d + (k + 1 / ((j : ℝ) + 1)) * X + m * E + (4 * m + 2) * log ((N : ℕ) : ℝ) * d + d := key
      _ = m * prod_eq_of_matrix_sum_lem * d + (k + 1 / ((j : ℝ) + 1)) * (X / d * d) + m * E / d * d +
          (4 * m + 2) * log ((N : ℕ) : ℝ) * d + d := by rw [h_mem_hyp_2866, h_tot_deg_le_hyp_34]
      _ = _ := by ring

end Arithmetic2.PolynomialRingsNs1842
