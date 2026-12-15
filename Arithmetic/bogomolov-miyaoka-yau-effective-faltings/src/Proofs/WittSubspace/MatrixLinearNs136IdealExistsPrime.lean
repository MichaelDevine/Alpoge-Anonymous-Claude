import Proofs.WittSubspace.WittSubspaceNs420AbelianHeights772
import Proofs.AbelianHeights.WittSubspaceNs420AbelianHeightsNe
import Proofs.CoreArithmetic.WittSubspaceNs420PolynomialRingsFinrank

noncomputable section

namespace Arithmetic2.MatrixLinearNs136

open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs1664.TensorLiouvilleTellNs NumberField Height Module AbcStatement
open Fintype (card)

namespace WittSubspaceNs420

theorem ideal_exists_of_prime_lem (h_step_hyp_15192 : WittSubspaceNs912) {G G' : ℕ → ℕ} (hL : Lift G G') (hQ : IsSumLePred28 G)
    (hT : IsLogHeightDiscrFinrankExistsPred16 G) {g : ℕ} {ι κ μ ν F : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
    [Field F] [NumberField F] (D : Data2 ι κ μ ν F) (hcard : card ι + card κ + card μ + card ν ≤ g)
    (hp : ∀ j k, (D.p j k).IsHomogeneous (D.e j) ∧ Bounded2 g (D.p j k))
    (hf : ∀ i, (D.f i).1.IsHomogeneous (D.n i) ∧ (D.f i).2.IsHomogeneous (D.n i) ∧ Bounded2 g (D.f i).1 ∧
      Bounded2 g (D.f i).2)
    (IsPolyCoeffNatDegLePred6 : finrank ℚ F ≤ g) (hD : ∀ j, ∃ k, aeval D.y (D.p j k) ≠ 0) :
    ∃ v : ι → F, (∀ (r : MvPolynomial ι ℤ) m, r.IsHomogeneous m → Bounded2 g r → aeval D.y r = 0 →
        derivDef_6 D.y v r = 0) ∧
      ((∃ a b, v a * D.y b ≠ D.y a * v b) ∨ logHeight D.y ≤ G' g) ∧
      (∀ i, aeval D.y (D.f i).2 ≠ 0 → derivDef_6 D.y v (D.f i).1 * aeval D.y (D.f i).2 ≠
          aeval D.y (D.f i).1 * derivDef_6 D.y v (D.f i).2 ∨
        ht (aeval D.y (D.f i).1 / aeval D.y (D.f i).2) ≤ G' g) ∧
      ∀ (b : AbsoluteValue F ℝ → ι) (k : AbsoluteValue F ℝ → κ → μ),
        (∀ (w : AbsoluteValue F ℝ) a, w (D.y a) ≤ w (D.y (b w))) →
        (∀ (w : AbsoluteValue F ℝ) j k', w (aeval D.y (D.p j k')) ≤ w (aeval D.y (D.p j (k w j)))) →
        let size := fun w : AbsoluteValue F ℝ => Real.log (IsInfPlaceFinPlaceLogHeightMemPred w D.y v (b w) (fun j => D.p j (k w j)) D.e)
        (Function.support fun w : FinitePlace F => size w.1).Finite ∧
          ∑ w : InfinitePlace F, w.mult * size w.1 + ∑ᶠ w : FinitePlace F, size w.1 ≤
            (∑ᶠ (w : FinitePlace F) (_ : ∃ j, ∀ k, ∃ a, w (aeval D.y (D.p j k)) < w (D.y a) ^ D.e j),
              WittSubspaceNs1084.logNorm w) + Real.log |(discr F : ℝ)| + logHeight D.y / (g + 1) + G' g := by
  obtain ⟨val_fld_2938, h_step_hyp_16280, h_le_hyp_15086, h_step_hyp_25542, h_step_hyp_24816⟩ := polynomial_rings_prop_of_finrank_lem hL g
  set g' := (g + 1) ^ 5 * G g with hg'
  have hι : card ι ≤ g := by omega
  have hg1 : 1 ≤ g := le_trans (Fintype.card_pos_iff.mpr ⟨D.b₀⟩) hι
  have hgg' : g ≤ g' := (Nat.le_succ g).trans h_step_hyp_16280
  have hom := D.polynomial_rings_prop_lem_20 (fun j k => (hp j k).1) fun i => ⟨(hf i).1, (hf i).2.1⟩
  have hpb : ∀ i, Bounded2 g (D.f i).1 ∧ Bounded2 g (D.f i).2 := fun i => ⟨(hf i).2.2.1, (hf i).2.2.2⟩
  have hrel : ∀ l, Bounded2 g' (D.rel l) := fun l => witt_subspace_prop_of_mvpoly_poly_lem_190 h_step_hyp_16280 (D.polynomial_rings_prop_lem_1824 hg1 hp hpb l)
  have h_card_hyp_30 : card D.T ≤ g' := (D.card_le_lem_374 hcard).trans h_le_hyp_15086
  obtain ⟨V, hV1, hV2, hV3⟩ := hT g' D.T F D.x h_card_hyp_30 (IsPolyCoeffNatDegLePred6.trans hgg') D.polynomial_rings_ne_zero_lem_8
  have h_le_hyp_706 : (G g' : ℝ) ≤ G' g := by exact_mod_cast (Nat.le_succ _).trans h_step_hyp_25542
  refine ⟨D.v V, fun r m hr hb h0 => D.polynomial_rings_eq_zero_of_mvpoly_poly_lem_56 V hV1 hr (witt_subspace_prop_of_mvpoly_poly_lem_190 hgg' hb) h0, ?_, ?_, ?_⟩
  · by_cases coeff_ne_zero_of_val_lem : ∃ a, D.convexMeasureDef_8 V a ≠ 0
    · obtain ⟨a, ha⟩ := coeff_ne_zero_of_val_lem
      left
      refine ⟨a, D.b₀, ?_⟩
      have abs_sum_le_lem_246 : D.v V D.b₀ = 0 := by
        show D.y D.b₀ * D.convexMeasureDef_8 V D.b₀ = 0
        rw [D.polynomial_rings_eq_zero_lem_172 hom V hV1 hrel, mul_zero]
      rw [abs_sum_le_lem_246, mul_zero]
      exact mul_ne_zero (mul_ne_zero D.hb₀ ha) D.hb₀
    · right
      push_neg at coeff_ne_zero_of_val_lem
      have hd' : (finrank ℚ F : ℝ) ≤ g := by exact_mod_cast IsPolyCoeffNatDegLePred6
      have core_arithmetic_prop_lem_2528 : ∀ a, logHeight₁ (D.t a) ≤ g * G g' := fun a => by
        by_cases hya : D.y a = 0
        · rw [D.polynomial_rings_ne_zero_lem_360, hya, zero_div, logHeight₁_zero]
          positivity
        · have h := hV2 (D.artin_galois_eq_lem_56 a hya)
          rw [← D.polynomial_rings_eq_zero_lem_330 V a hya, coeff_ne_zero_of_val_lem a] at h
          rcases h with h | h
          · exact absurd rfl h
          · rw [D.mvpoly_poly_eq_lem_2344] at h
            have h_eq_hyp_7622 : 0 ≤ ht (D.t a) := by
              unfold ht
              exact div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
            rw [log_height_finrank_eq_lem_40]
            calc (finrank ℚ F : ℝ) * ht (D.t a) ≤ g * ht (D.t a) := mul_le_mul_of_nonneg_right hd' h_eq_hyp_7622
              _ ≤ g * G g' := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
      have hsum : ∑ a, logHeight₁ (D.t a) ≤ card ι * (g * G g') := by
        have h := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => core_arithmetic_prop_lem_2528 a
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
        exact h
      have hι' : (card ι : ℝ) ≤ g := by exact_mod_cast hι
      have hfin : ((g * g * G g' : ℕ) : ℝ) ≤ G' g := by exact_mod_cast h_step_hyp_24816
      push_cast at hfin
      rw [← D.polynomial_rings_eq_lem_6252, logHeight_smul_eq_logHeight _ D.hb₀]
      refine (log_height_sum_le_lem_36 _).trans (hsum.trans ?_)
      calc (card ι : ℝ) * (g * G g') ≤ g * (g * G g') := mul_le_mul_of_nonneg_right hι' (by positivity)
        _ = g * g * G g' := by ring
        _ ≤ G' g := hfin
  · intro i norm_le_lem_352
    by_cases hi1 : aeval D.y (D.f i).1 = 0
    · right
      rw [hi1, zero_div]
      unfold ht
      rw [logHeight₁_zero, zero_div]
      positivity
    · rcases hV2 ⟨.inr (.inr i), hi1, norm_le_lem_352⟩ with h | h
      · left
        have htan := D.tangent_2 hom V hV1 hrel ⟨.inr (.inr i), hi1, norm_le_lem_352⟩
        intro heq
        apply h
        rw [htan]
        change (derivDef_6 D.y (D.v V) (D.f i).1 * aeval D.y (D.f i).2 -
          aeval D.y (D.f i).1 * derivDef_6 D.y (D.v V) (D.f i).2) / aeval D.y (D.f i).2 ^ 2 = 0
        rw [heq, sub_self, zero_div]
      · right
        change ht (aeval D.y (D.f i).1 / aeval D.y (D.f i).2) ≤ G g' at h
        exact h.trans h_le_hyp_706
  · intro b k hb hk size
    by_cases coeff_ne_zero_of_val_lem : ∃ a, D.convexMeasureDef_8 V a ≠ 0
    · obtain ⟨hS, a', b', hle⟩ := D.witt_subspace_prop_of_prime_lem_6 h_step_hyp_15192 hom (fun j k => (hp j k).1) V hV1 hrel hD coeff_ne_zero_of_val_lem b k hb hk
      refine ⟨hS, ?_⟩
      change ∑ w : InfinitePlace F, (w.mult : ℝ) * D.abelianHeightsDef_772 V b k w.1 +
        ∑ᶠ w : FinitePlace F, D.abelianHeightsDef_772 V b k w.1 ≤ _
      have val_fld_5644 := hV3 a' b'
      have h_le_hyp_452 : (G g' : ℝ) + 1 ≤ G' g := by exact_mod_cast h_step_hyp_25542
      have hH := D.log_height_finrank_sum_le_lem_2 hom hQ hg1 hp hpb hι IsPolyCoeffNatDegLePred6
      have hN : (card D.T : ℝ) ≤ ((g : ℝ) + 1) ^ 3 := by exact_mod_cast D.card_le_lem_374 hcard
      have h_ne_zero_hyp_280 : 0 ≤ logHeight D.y := logHeight_nonneg _
      have h_le_hyp_724 : (1 : ℝ) ≤ G g := by exact_mod_cast val_fld_2938
      have hA : (1 : ℝ) ≤ (g : ℝ) + 1 := by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
      have h_ne_zero_hyp_1368 : ((g : ℝ) + 1) ≠ 0 := by positivity
      have hgA : (g : ℝ) ≤ (g : ℝ) + 1 := by linarith
      have h_eq_hyp_7926 : ((g' : ℕ) : ℝ) = ((g : ℝ) + 1) ^ 5 * G g := by
        rw [hg', Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      have h_nat_deg_hyp_62 : ∑ l, logHeight₁ (D.x l) ≤ ((g : ℝ) + 1) ^ 4 * G g * (1 + logHeight D.y) := by
        refine hH.trans ?_
        have h1 : (card D.T : ℝ) * (g * G g * (1 + logHeight D.y)) ≤
            ((g : ℝ) + 1) ^ 3 * (g * G g * (1 + logHeight D.y)) :=
          mul_le_mul_of_nonneg_right hN (by positivity)
        have h2 : ((g : ℝ) + 1) ^ 3 * (g * G g * (1 + logHeight D.y)) ≤
            ((g : ℝ) + 1) ^ 3 * (((g : ℝ) + 1) * G g * (1 + logHeight D.y)) := by gcongr
        linarith [h1, h2, show ((g : ℝ) + 1) ^ 3 * (((g : ℝ) + 1) * G g * (1 + logHeight D.y)) =
          ((g : ℝ) + 1) ^ 4 * G g * (1 + logHeight D.y) by ring]
      have he : (logHeight D.y / ((g : ℝ) + 1) + 1 / ((g : ℝ) + 1)) * (((g : ℝ) + 1) ^ 5 * G g) =
          ((g : ℝ) + 1) ^ 4 * G g * (1 + logHeight D.y) := by
        rw [← add_div, div_mul_eq_mul_div, div_eq_iff h_ne_zero_hyp_1368]
        ring
      have h_val_hyp_138 : 1 / ((g : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; exact hA
      have h_eq_hyp_322 : (∑ l, logHeight₁ (D.x l)) / ((g' : ℝ) + 1) ≤ logHeight D.y / ((g : ℝ) + 1) + 1 := by
        rw [div_le_iff₀ (by positivity), h_eq_hyp_7926]
        have h3 : (logHeight D.y / ((g : ℝ) + 1) + 1 / ((g : ℝ) + 1)) * (((g : ℝ) + 1) ^ 5 * G g) ≤
            (logHeight D.y / ((g : ℝ) + 1) + 1) * (((g : ℝ) + 1) ^ 5 * G g + 1) :=
          mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
        linarith
      linarith
    · push_neg at coeff_ne_zero_of_val_lem
      have core_arithmetic_eq_lem_15176 : D.v V = 0 := funext fun a => by
        show D.y D.b₀ * D.convexMeasureDef_8 V a = 0
        rw [coeff_ne_zero_of_val_lem a, mul_zero]
      have log_height_finrank_log_le_lem_8 : ∀ w : AbsoluteValue F ℝ, size w = 0 := fun w => by
        show Real.log (IsInfPlaceFinPlaceLogHeightMemPred w D.y (D.v V) (b w) (fun j => D.p j (k w j)) D.e) = 0
        rw [core_arithmetic_eq_lem_15176]
        simp [IsInfPlaceFinPlaceLogHeightMemPred, derivDef_6]
      refine ⟨Set.finite_empty.subset fun w hw => (hw (log_height_finrank_log_le_lem_8 w.1)).elim, ?_⟩
      simp only [log_height_finrank_log_le_lem_8, mul_zero, Finset.sum_const_zero, finsum_zero, zero_add]
      have h1 : 0 ≤ ∑ᶠ (w : FinitePlace F) (_ : ∃ j, ∀ k, ∃ a, w (aeval D.y (D.p j k)) < w (D.y a) ^ D.e j),
          WittSubspaceNs1084.logNorm w := finsum_nonneg fun w => finsum_nonneg fun _ => Real.log_natCast_nonneg _
      have h2 : 0 ≤ Real.log |(discr F : ℝ)| :=
        Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
      have h3 : 0 ≤ logHeight D.y / ((g : ℝ) + 1) := div_nonneg (logHeight_nonneg _) (by positivity)
      have h4 : (0 : ℝ) ≤ G' g := Nat.cast_nonneg _
      linarith

end WittSubspaceNs420

open WittSubspaceNs420 in
theorem witt_subspace_exists_lem_164 : WittSubspaceNs1014 := by
  intro h_step_hyp_15192 G G' hL hQ hT g ι κ μ ν _ _ _ _ p e f n hcard hp hf F _ _ y IsPolyCoeffNatDegLePred6 hy hD
  obtain ⟨b₀, hb₀⟩ : ∃ b, y b ≠ 0 := Function.ne_iff.mp hy
  exact ideal_exists_of_prime_lem h_step_hyp_15192 hL hQ hT ⟨p, e, f, n, y, b₀, hb₀⟩ hcard hp hf IsPolyCoeffNatDegLePred6 hD

end Arithmetic2.MatrixLinearNs136
