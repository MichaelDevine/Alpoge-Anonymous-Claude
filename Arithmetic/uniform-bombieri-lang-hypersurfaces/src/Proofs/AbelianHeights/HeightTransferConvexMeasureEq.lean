import Proofs.AbelianHeights.HeightTransferWittSubspaceMvpoly

namespace Arithmetic2.HeightTransfer

open MvPolynomial NumberField Height Module V.EffectiveForm

theorem ConvexMeasureIncNs.convex_measure_eq_lem_86 {M : ℕ} (X : ConvexMeasureIncNs M) (h : X.n = 0) (O : ValuationSubring X.K)
    (hO : ∀ a : ℚ, algebraMap ℚ X.K a ∈ O) : O = ⊤ := by
  have : IsEmpty (Fin X.n) := h ▸ inferInstance
  have alg : Algebra.IsAlgebraic ℚ X.K := X.basis.isEmpty_iff_isAlgebraic.1 inferInstance
  refine top_unique fun a _ => ?_
  obtain ⟨P, monic, root⟩ := (alg.isAlgebraic a).isIntegral
  obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.1 (show IsIntegral O a from
    ⟨P.map ((algebraMap ℚ X.K).codRestrict O hO), monic.map _, by rw [Polynomial.eval₂_map]; exact root⟩)
  exact hc ▸ c.2

theorem abelian_heights_eq_lem_2468 : IsCoreArithmeticEqPred906 := by
  intro G G₁ G' hG hL witt_subspace_eq_of_mvpoly_poly_lem_350 core_arithmetic_eq_lem_18102 core_arithmetic_eq_of_log_lem_2 g M r N B e p α β hd hα hβ F _ _ y hy ne hyp
  set d := finrank ℚ F
  have hM := hd.1
  obtain ⟨s, X, a, b, hX, sp, free⟩ := core_arithmetic_eq_lem_18102 (g * g + g + d + 2) M F y (by omega) hy
  have h₁ := hL.1
  have top : G^[9] s ≤ G' (g + d) := by
    have two : g + d + 2 ≤ G₁^[1] (g + d) := h₁.witt_subspace_le_lem_236 _
    have sq : g * g ≤ G₁^[1] (g + d) := h₁.tensor_liouville_le_lem_8 (i := 0) (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    exact b.trans (hL.le (h₁.abelian_heights_le_lem_2 (le_trans (by omega) (h₁.log_le_lem_14 sq two))) (by norm_num))
  have hc := discr_log_abs_le_lem_14 (B := B) (e := e) y
  have hh := logHeight_nonneg y
  have subsetLogPrice : g ≤ s := by omega
  have core_arithmetic_eq_lem_10620 : d ≤ s := by omega
  obtain ⟨j, m, k, q, j₀, hw, hm, hk, hq, sec⟩ : ∃ (j m k : ℕ) (q : X.K), 0 < j ∧ j + m + k ≤ g + 1 ∧ m ≤ α * j ∧
      k ≤ β * j ∧ q ≠ 0 ∧ ∀ i, X.AbelianHeightsNs520 B m k (aeval X.x (p i) ^ j * q) := by
    rcases Nat.eq_zero_or_pos X.n with n₀ | n₀
    · exact ⟨1, 0, 0, 1, one_pos, by omega, by simpa using hα, by simpa using hβ, one_ne_zero,
        fun i O _ hO => absurd (X.convex_measure_eq_lem_86 n₀ O hO.1) hO.2.1⟩
    obtain ⟨j, m, k, q, j₀, hw, h⟩ := hyp X n₀ sp fun ρ hρ zero => by
      by_contra h
      obtain ⟨H, H₀, H₁, H₂⟩ := witt_subspace_eq_of_mvpoly_poly_lem_350.2.2.2.2.2.2.2.2.1 X.artinGaloisDef_576 s _ X.x X.T ρ rfl hX (witt_subspace_prop_of_mvpoly_poly_lem_190 subsetLogPrice hρ) h
      exact free ⟨H, H₀, witt_subspace_prop_of_mvpoly_poly_lem_190 (hG.up (i := 1) le_rfl (by norm_num)) H₁, H₂ F y sp zero⟩
    exact ⟨j, m, k, q, j₀, by omega, h⟩
  have hb : G (s + d) ≤ G^[9] s := hG.up (hG.abelian_heights_le_lem_2 (hG.log_le_lem_14 (i := 0) le_rfl core_arithmetic_eq_lem_10620)) (by norm_num)
  have key := (core_arithmetic_eq_of_log_lem_2 s M r N m k B e _ X q (hd.pow j subsetLogPrice (by nlinarith)) hX (by omega)
    (ne.imp fun l hl h => hl (sp _ h)) hq (fun i => by simpa only [map_pow] using sec i) F y sp).resolve_left
    fun h => free (abelian_heights_prop_lem_178 hb h)
  rw [log_height_eq_lem_60] at key
  have hj : (1 : ℝ) ≤ j := Nat.one_le_cast.2 j₀
  have hb' : (G (s + d) : ℝ) ≤ j * G' (g + d) :=
    (Nat.cast_le.2 (hb.trans top)).trans (le_mul_of_one_le_left (by positivity) hj)
  have hε : (1 / (s + 1) : ℝ) ≤ j * (1 / (g + 1)) :=
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ subsetLogPrice)).trans
      (le_mul_of_one_le_left (by positivity) hj)
  refine le_of_mul_le_mul_left (key.trans ?_) (one_pos.trans_le hj)
  nlinarith [mul_le_mul_of_nonneg_right hm hc, mul_le_mul_of_nonneg_right hk hh, mul_le_mul_of_nonneg_right hε hh]

end Arithmetic2.HeightTransfer
