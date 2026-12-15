import Proofs.PolynomialRings.WittSubspaceNs420FinMvpolyPolyEq
import Proofs.WittSubspace.WittSubspaceNs420FinPlaceAbs
import Proofs.WittSubspace.WittSubspaceNs420LogCardSum

noncomputable section

namespace Arithmetic2.MatrixLinearNs136.WittSubspaceNs420

open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs1664.TensorLiouvilleTellNs NumberField

namespace Data2

variable {ι κ μ ν F : Type} [Field F] [NumberField F] (D : Data2 ι κ μ ν F)
  [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

def abelianHeightsDef_772 (V : D.T → F) (b : AbsoluteValue F ℝ → ι) (k : AbsoluteValue F ℝ → κ → μ)
    (w : AbsoluteValue F ℝ) : ℝ :=
  Real.log (IsInfPlaceFinPlaceLogHeightMemPred w D.y (D.v V) (b w) (fun j => D.p j (k w j)) D.e)

theorem witt_subspace_prop_of_prime_lem_6 (h_step_hyp_15192 : WittSubspaceNs912)
    (hom : ∀ c, (D.abelian_heights_le_lem_14 c).IsHomogeneous (D.deg_ne_lem c) ∧ (D.den c).IsHomogeneous (D.deg_ne_lem c))
    (hp : ∀ j k, (D.p j k).IsHomogeneous (D.e j)) {g : ℕ} (V : D.T → F) (hV : IsMatrixDerivSumEqZeroPred g D.x V)
    (hrel : ∀ l, Bounded2 g (D.rel l)) (hD : ∀ j, ∃ k, aeval D.y (D.p j k) ≠ 0) (coeff_ne_zero_of_val_lem : ∃ a, D.convexMeasureDef_8 V a ≠ 0)
    (b : AbsoluteValue F ℝ → ι) (k : AbsoluteValue F ℝ → κ → μ)
    (hb : ∀ (w : AbsoluteValue F ℝ) a, w (D.y a) ≤ w (D.y (b w)))
    (hk : ∀ (w : AbsoluteValue F ℝ) j k', w (aeval D.y (D.p j k')) ≤ w (aeval D.y (D.p j (k w j)))) :
    (Function.support fun w : FinitePlace F => D.abelianHeightsDef_772 V b k w.1).Finite ∧
      ∃ (a' : InfinitePlace F → D.T) (b' : FinitePlace F → D.T),
        ∑ v : InfinitePlace F, v.mult * D.abelianHeightsDef_772 V b k v.1 + ∑ᶠ w : FinitePlace F, D.abelianHeightsDef_772 V b k w.1 ≤
          infPlaceFinPlaceDef_4 (fun l => V l / D.x l) (fun l (_ : Unit) => D.x l) a' b' +
            ∑ᶠ (w : FinitePlace F) (_ : ∃ j, ∀ k', ∃ a, w (aeval D.y (D.p j k')) < w (D.y a) ^ D.e j),
              WittSubspaceNs1084.logNorm w := by
  classical
  obtain ⟨q, nn, hq, -⟩ := h_step_hyp_15192 F
  have hpk := fun w : AbsoluteValue F ℝ => D.IsCoreArithmeticExistsPred22 hom V hV hrel coeff_ne_zero_of_val_lem hD w (b w) (k w) (hb w) (hk w)
  choose lw hpos h_mem_hyp_3830 using hpk
  have hr0 : ∀ w : AbsoluteValue F ℝ, V (lw w) / D.x (lw w) ≠ 0 := fun w h => by
    have h1 := hpos w
    rw [h, map_zero] at h1
    exact lt_irrefl _ h1
  have matrix_linear_le_lem_796 : ∀ w : FinitePlace F, w (V (lw w.1) / D.x (lw w.1)) = 1 → w (D.x (lw w.1)) = 1 →
      D.abelianHeightsDef_772 V b k w.1 = 0 := fun w h1 h2 => by
    unfold abelianHeightsDef_772
    rcases h_mem_hyp_3830 w.1 with ⟨h3, -⟩ | ⟨j, -, h3⟩
    · rw [h3]
      change Real.log (w (V (lw w.1) / D.x (lw w.1)) * w (D.x (lw w.1))) = 0
      rw [h1, h2, mul_one, Real.log_one]
    · rw [h3]
      change Real.log (w (V (lw w.1) / D.x (lw w.1))) = 0
      rw [h1, Real.log_one]
  have hS : (Function.support fun w : FinitePlace F => D.abelianHeightsDef_772 V b k w.1).Finite := by
    refine (fin_place_abs_exists_lem (Sum.elim (fun l => V l / D.x l) D.x)).subset fun w hw => ?_
    by_contra hcon
    simp only [Set.mem_setOf_eq, not_exists, not_and, not_not] at hcon
    exact hw (matrix_linear_le_lem_796 w (hcon (.inl (lw w.1)) (hr0 w.1)) (hcon (.inr (lw w.1)) (D.polynomial_rings_ne_zero_lem_8 _)))
  refine ⟨hS, fun v => lw v.1, fun w => lw w.1, log_card_sum_le_lem_2 (D.abelianHeightsDef_772 V b k)
    (fun w => ∑ᶠ (_ : ∃ j, ∀ k', ∃ a, w (aeval D.y (D.p j k')) < w (D.y a) ^ D.e j), WittSubspaceNs1084.logNorm w)
    _ _ _ _ ?_ ?_ hS ?_ ?_⟩
  · intro v
    have hx0 : 0 < v.1 (D.x (lw v.1)) := v.1.pos (D.polynomial_rings_ne_zero_lem_8 _)
    change Real.log (IsInfPlaceFinPlaceLogHeightMemPred v.1 D.y (D.v V) (b v.1) (fun j => D.p j (k v.1 j)) D.e) ≤
      Real.log (v.1 (V (lw v.1) / D.x (lw v.1)))
    rcases h_mem_hyp_3830 v.1 with ⟨h1, h2⟩ | ⟨j, -, h1⟩
    · rw [h1, Real.log_mul (hpos v.1).ne' hx0.ne']
      have h3 : Real.log (v.1 (D.x (lw v.1))) ≤ 0 := Real.log_nonpos hx0.le h2
      linarith
    · rw [h1]
  · intro w
    have hx0 : 0 < w.1 (D.x (lw w.1)) := w.1.pos (D.polynomial_rings_ne_zero_lem_8 _)
    have h_mem_hyp_2510 : 0 ≤ ∑ᶠ (_ : ∃ j, ∀ k', ∃ a, w (aeval D.y (D.p j k')) < w (D.y a) ^ D.e j), WittSubspaceNs1084.logNorm w :=
      finsum_nonneg fun _ => Real.log_natCast_nonneg _
    change Real.log (IsInfPlaceFinPlaceLogHeightMemPred w.1 D.y (D.v V) (b w.1) (fun j => D.p j (k w.1 j)) D.e) ≤ _
    rcases h_mem_hyp_3830 w.1 with ⟨h1, h2⟩ | ⟨j, hj, h1⟩
    · rw [h1, Real.log_mul (hpos w.1).ne' hx0.ne']
      split_ifs with h
      · obtain ⟨_, hne1⟩ := h
        have hlt : w.1 (D.x (lw w.1)) < 1 := lt_of_le_of_ne h2 hne1
        have hle := Real.log_le_log hx0 ((hq w).2.2.2 _ hlt)
        rw [Real.log_inv] at hle
        change Real.log (w.1 (V (lw w.1) / D.x (lw w.1))) + Real.log (w.1 (D.x (lw w.1))) ≤
          Real.log (w.1 (V (lw w.1) / D.x (lw w.1))) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) + _
        linarith
      · have h_eq_hyp_8490 : w.1 (D.x (lw w.1)) = 1 := by
          push_neg at h
          exact h ()
        rw [h_eq_hyp_8490, Real.log_one]
        change Real.log (w.1 (V (lw w.1) / D.x (lw w.1))) + 0 ≤ Real.log (w.1 (V (lw w.1) / D.x (lw w.1))) - 0 + _
        linarith
    · rw [h1]
      split_ifs with h
      · obtain ⟨_, hne1⟩ := h
        have hyb : 0 < w.1 (D.y (b w.1)) := (w.1.pos D.hb₀).trans_le (hb w.1 D.b₀)
        have hxl : D.x (lw w.1) = aeval D.y (D.p j (k w.1 j)) / D.y (b w.1) ^ D.e j := by
          unfold Data2.x
          rw [hj]
          simp [Data2.abelian_heights_le_lem_14, Data2.den]
        have hP := witt_subspace_le_of_mvpoly_poly_lem_70 w (hp j (k w.1 j)) D.y (b w.1) (hb w.1)
        have h_lt_hyp_1972 : 0 < w.1 (D.y (b w.1)) ^ D.e j := pow_pos hyb _
        have h_val_hyp_138 : w.1 (D.x (lw w.1)) ≤ 1 := by
          rw [hxl, map_div₀, map_pow, div_le_one h_lt_hyp_1972]
          exact hP
        have hlt : w.1 (aeval D.y (D.p j (k w.1 j))) < w.1 (D.y (b w.1)) ^ D.e j := by
          have h3 := lt_of_le_of_ne h_val_hyp_138 hne1
          rwa [hxl, map_div₀, map_pow, div_lt_one h_lt_hyp_1972] at h3
        have h_step_hyp_35970 : ∃ j, ∀ k', ∃ a, w (aeval D.y (D.p j k')) < w (D.y a) ^ D.e j :=
          ⟨j, fun k' => ⟨b w.1, lt_of_le_of_lt (hk w.1 j k') hlt⟩⟩
        rw [finsum_eq_if, if_pos h_step_hyp_35970]
        unfold WittSubspaceNs1084.logNorm
        change Real.log (w.1 (V (lw w.1) / D.x (lw w.1))) ≤
          Real.log (w.1 (V (lw w.1) / D.x (lw w.1))) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) +
            Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)
        linarith
      · change Real.log (w.1 (V (lw w.1) / D.x (lw w.1))) ≤ Real.log (w.1 (V (lw w.1) / D.x (lw w.1))) - 0 + _
        linarith
  · refine (fin_place_abs_exists_lem (Sum.elim (fun l => V l / D.x l) D.x)).subset fun w hw => ?_
    by_contra hcon
    simp only [Set.mem_setOf_eq, not_exists, not_and, not_not] at hcon
    apply hw
    have h1 : w (V (lw w.1) / D.x (lw w.1)) = 1 := hcon (.inl (lw w.1)) (hr0 w.1)
    have h2 : w (D.x (lw w.1)) = 1 := hcon (.inr (lw w.1)) (D.polynomial_rings_ne_zero_lem_8 _)
    simp [h1, h2]
  · obtain ⟨k₀, hk₀⟩ : ∃ k₀ : κ → μ, ∀ j, aeval D.y (D.p j (k₀ j)) ≠ 0 := ⟨fun j => (hD j).choose,
      fun j => (hD j).choose_spec⟩
    refine (fin_place_abs_exists_lem (Sum.elim (fun c : κ × ι => aeval D.y (D.p c.1 (k₀ c.1)) / D.y c.2 ^ D.e c.1)
      fun j => aeval D.y (D.p j (k₀ j)))).subset fun w hw => ?_
    have hm : ∃ j, ∀ k', ∃ a, w (aeval D.y (D.p j k')) < w (D.y a) ^ D.e j := by
      by_contra hc
      apply hw
      change (∑ᶠ (_ : ∃ j, ∀ k', ∃ a, w (aeval D.y (D.p j k')) < w (D.y a) ^ D.e j), WittSubspaceNs1084.logNorm w) = 0
      rw [finsum_eq_if, if_neg hc]
    obtain ⟨j, hj⟩ := hm
    obtain ⟨a, ha⟩ := hj (k₀ j)
    by_cases hya : D.y a = 0
    · refine ⟨.inr j, hk₀ j, ne_of_lt (lt_of_lt_of_le ha ?_)⟩
      rw [hya, map_zero]
      exact pow_le_one₀ le_rfl zero_le_one
    · refine ⟨.inl (j, a), div_ne_zero (hk₀ j) (pow_ne_zero _ hya), ne_of_lt ?_⟩
      change w (aeval D.y (D.p j (k₀ j)) / D.y a ^ D.e j) < 1
      have h_eq_hyp_6708 : 0 < w (D.y a) ^ D.e j := pow_pos (w.1.pos hya) _
      rw [map_div₀, map_pow, div_lt_one h_eq_hyp_6708]
      exact ha

end Data2

end Arithmetic2.MatrixLinearNs136.WittSubspaceNs420
