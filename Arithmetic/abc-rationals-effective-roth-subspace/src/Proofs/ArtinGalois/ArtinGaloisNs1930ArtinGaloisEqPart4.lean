import Proofs.ArtinGalois.ArtinGaloisNs1930CoeffSumLtPart2
import Proofs.ArtinGalois.ArtinGaloisNs1930FinrankNcardAbs
import Proofs.ArtinGalois.ArtinGaloisNs1930ConstantsArtinGaloisEq
import Proofs.ArtinGalois.ArtinGaloisNs1930ArtinGaloisLePart2
import Proofs.ArtinGalois.ArtinGaloisNs1930WittPrime2
import Proofs.ArtinGalois.ArtinGaloisNs1930CoeffSumLt

noncomputable section
namespace ExplicitBounds.ArtinGaloisNs1930
open Arithmetic2 Arithmetic2.PlaneModel
open NumberField Polynomial IntermediateField Module WithZero Arithmetic2.D
private theorem CoreArithmeticNs2430.artin_galois_eq_lem_1216 {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω] (ConvexMeasureNs1758 : CoreArithmeticNs2430 Ω)
    {v : Place Ω}
    {b b' : AlgebraicNumbers} {e e' : ℕ} (h : ConvexMeasureNs1758.Over v b e) (h' : ConvexMeasureNs1758.Over v b' e') : e = e' := by
  have hlt : ∀ k : ℕ, 0 < k → WithZero.exp (-k : ℤ) < 1 := fun k hk => by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  have h_ne_zero_hyp_1932 : b = b' := by
    by_contra coeff_ne_zero_of_val_lem
    have h1 : v.1 (algebraMap AlgebraicNumbers Ω (b' - b)) = 1 := v.2.2 _ (sub_ne_zero.mpr (Ne.symm coeff_ne_zero_of_val_lem))
    have h2 : algebraMap AlgebraicNumbers Ω (b' - b) = (ConvexMeasureNs1758.t - algebraMap AlgebraicNumbers Ω b) - (ConvexMeasureNs1758.t - algebraMap AlgebraicNumbers Ω
        b') := by
      rw [map_sub]; ring
    have h3 := v.1.map_sub (ConvexMeasureNs1758.t - algebraMap AlgebraicNumbers Ω b) (ConvexMeasureNs1758.t - algebraMap AlgebraicNumbers Ω b')
    rw [← h2, h1, h.2, h'.2] at h3
    exact absurd h3 (not_le.mpr (max_lt (hlt e h.1) (hlt e' h'.1)))
  subst h_ne_zero_hyp_1932
  have h4 := WithZero.exp_injective (h.2.symm.trans h'.2)
  omega

theorem artin_galois_eq_lem_6078 : IsArtinGaloisEqPred16 := by
  classical
  unfold IsArtinGaloisEqPred16 ArtinGaloisStruct512
  intro h_step_hyp_56518 h_le_hyp_1704 hPK hU hN K _ _ δ Λ M i Ω _ _ ConvexMeasureNs1758 y hg
  obtain ⟨core_arithmetic_eq_lem_3242, h_nat_deg_le_hyp_34⟩ := M.artin_galois_le_lem_2798 i ConvexMeasureNs1758 y hg
  have hδ : 1 ≤ δ := core_arithmetic_eq_lem_3242.trans h_nat_deg_le_hyp_34
  obtain ⟨hfin, hcard⟩ := M.ncard_le_lem_88 i ConvexMeasureNs1758 y h_step_hyp_56518 hU hg
  have h_step_hyp_49644 : ∀ v : Place Ω, ∃ e : ℕ, ∃ W : Submodule AlgebraicNumbers (Fin (2 * δ ^ 3 + 1) × Fin δ → AlgebraicNumbers),
      v ∈ ConvexMeasureNs1758.IsAbsExistsPred328 → (∃ b, ConvexMeasureNs1758.Over v b e) ∧ W ≠ ⊤ ∧
        ∀ c ∉ W, v.1 (ConvexMeasureNs1758.d (M.wittPrimeDef_2 i ConvexMeasureNs1758 y c)) = exp (e - 1 : ℤ) := by
    intro v
    by_cases core_arithmetic_eq_lem_15176 : v ∈ ConvexMeasureNs1758.IsAbsExistsPred328
    · obtain ⟨b, e, h_mem_hyp_1504, he⟩ := core_arithmetic_eq_lem_15176
      obtain ⟨W, hW, h_cont_hyp_88⟩ := M.submodule_ne_lem_2 i ConvexMeasureNs1758 y h_step_hyp_56518 h_le_hyp_1704 hPK hU hg h_mem_hyp_1504 he
      exact ⟨e, W, fun _ => ⟨⟨b, h_mem_hyp_1504⟩, hW, h_cont_hyp_88⟩⟩
    · exact ⟨0, ⊤, fun h => absurd h core_arithmetic_eq_lem_15176⟩
  choose IsArtinGaloisLtPred82 WF hF using h_step_hyp_49644
  have hε : Function.Injective fun p : Fin (2 * δ ^ 3 + 1) × Fin δ => (p.2 : ℕ) + δ * p.1 := by
    intro p q hpq
    simp only at hpq
    have hp2 := p.2.isLt
    have norm_le_lem_540 := q.2.isLt
    have h2 : (p.2 : ℕ) = q.2 := by
      have := congrArg (· % δ) hpq
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp2, Nat.mod_eq_of_lt norm_le_lem_540] using this
    have h1 : (p.1 : ℕ) = q.1 := by
      have := congrArg (· / δ) hpq
      simpa [Nat.add_mul_div_left _ _ (by omega : 0 < δ), Nat.div_eq_of_lt hp2,
          Nat.div_eq_of_lt norm_le_lem_540] using this
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  have hsup : (Finset.univ.sup fun p : Fin (2 * δ ^ 3 + 1) × Fin δ => (p.2 : ℕ) + δ * p.1) ≤
      δ * (2 * δ ^ 3 + 1) := by
    refine Finset.sup_le fun p _ => ?_
    have h1 : (p.1 : ℕ) ≤ 2 * δ ^ 3 := Nat.lt_succ_iff.mp p.1.isLt
    have h2 := p.2.isLt
    have h3 := Nat.mul_le_mul_left δ h1
    nlinarith
  obtain ⟨j, hj, h_le_hyp_6852⟩ := card_le_of_submodule_inj_lem (F := AlgebraicNumbers) _ hε hfin.toFinset WF
    (fun v core_arithmetic_eq_lem_15176 => (hF v (hfin.mem_toFinset.mp core_arithmetic_eq_lem_15176)).2.1)
  have hj' : j ≤ 2 * δ ^ 4 * (δ * (2 * δ ^ 3 + 1)) := by
    refine hj.trans (Nat.mul_le_mul ?_ hsup)
    rw [← Set.ncard_eq_toFinset_card _ hfin]
    exact hcard
  set w := M.wittPrimeDef_2 i ConvexMeasureNs1758 y (fun p => (j : AlgebraicNumbers) ^ ((p.2 : ℕ) + δ * p.1)) with hw
  have h_step_hyp_60696 : w = ConvexMeasureNs1758.matrix_linear_eq_zero_of_det_lem (value_2 ((algebraMap AlgebraicNumbers Ω).comp i) ConvexMeasureNs1758.t y (C M.R)) δ (2 * δ ^ 4)
      (value_2 ((algebraMap AlgebraicNumbers Ω).comp i) ConvexMeasureNs1758.t y (IsCoeffSumLtPred6 K δ j) /
        value_2 ((algebraMap AlgebraicNumbers Ω).comp i) ConvexMeasureNs1758.t y (C M.Δ)) := by
    simp only [hw, ArtinGaloisNs80.wittPrimeDef_2, artin_galois_prop_of_sum_lem_32, Algebra.smul_def, map_pow, map_natCast]
  obtain ⟨A', h_step_hyp_25938, h_step_hyp_32320⟩ := hN K δ Λ _ M i Ω ConvexMeasureNs1758 y (IsCoeffSumLtPred6 K δ j) hg (log_prop_lem_44 δ j)
  dsimp only at h_step_hyp_32320
  have h_eq_hyp_9176 := h_step_hyp_60696.trans h_step_hyp_32320
  have h_step_hyp_35872 : IsIntegral (Algebra.adjoin AlgebraicNumbers {ConvexMeasureNs1758.t}) w := by
    rw [h_step_hyp_60696]
    exact M.artin_galois_prop_lem_326 i ConvexMeasureNs1758 y h_step_hyp_56518 hPK hN hg (log_prop_lem_44 δ j)
  have h_step_hyp_7018 := M.schemes_curves_prop_lem_1572 i ConvexMeasureNs1758 y hg
  have := ConvexMeasureNs1758.finite
  obtain ⟨h_fin_place_prod_eq_hyp, h_card_le_hyp_228⟩ := finrank_ncard_abs_ne_lem (k := AlgebraicNumbers) ConvexMeasureNs1758.t y w hg.2.1
  have IsPolyCoeffNatDegLePred6 : finrank AlgebraicNumbers⟮ConvexMeasureNs1758.t⟯ Ω ^ 2 ≤ δ ^ 2 := Nat.pow_le_pow_left h_nat_deg_le_hyp_34 2
  have h_subset_hyp_154 : ∀ v ∈ ConvexMeasureNs1758.IsAbsExistsPred328,
      {c : AlgebraicNumbers | v.1 (ConvexMeasureNs1758.d w + c • ConvexMeasureNs1758.d y) < exp (IsArtinGaloisLtPred82 v - 1 : ℤ)}.Subsingleton := fun v core_arithmetic_eq_lem_15176 =>
    abs_lt_lem_550 v _ _ _
      ((hF v core_arithmetic_eq_lem_15176).2.2 _ (h_le_hyp_6852 v (hfin.mem_toFinset.mpr core_arithmetic_eq_lem_15176)))
  let polynomial_rings_eq_lem_4016 : Place Ω → Finset AlgebraicNumbers := fun v =>
    if h : {c : AlgebraicNumbers | v.1 (ConvexMeasureNs1758.d w + c • ConvexMeasureNs1758.d y) < exp (IsArtinGaloisLtPred82 v - 1 : ℤ)}.Finite then h.toFinset else ∅
  have hbF : ∀ v ∈ hfin.toFinset, (polynomial_rings_eq_lem_4016 v).card ≤ 1 := by
    intro v core_arithmetic_eq_lem_15176
    have hs := h_subset_hyp_154 v (hfin.mem_toFinset.mp core_arithmetic_eq_lem_15176)
    simp only [polynomial_rings_eq_lem_4016, hs.finite, ↓reduceDIte]
    rw [Finset.card_le_one]
    intro a ha b hb
    exact hs ((Set.Finite.mem_toFinset _).mp ha) ((Set.Finite.mem_toFinset _).mp hb)
  set schemes_curves_prop_lem_1272 := h_fin_place_prod_eq_hyp.toFinset ∪ hfin.toFinset.biUnion polynomial_rings_eq_lem_4016 with h_step_hyp_23802
  have h_card_le_hyp_256 : schemes_curves_prop_lem_1272.card ≤ δ ^ 2 + 2 * δ ^ 4 := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · rw [← Set.ncard_eq_toFinset_card _ h_fin_place_prod_eq_hyp]
      exact h_card_le_hyp_228.trans IsPolyCoeffNatDegLePred6
    · refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ 1 hbF).trans ?_)
      rw [smul_eq_mul, mul_one, ← Set.ncard_eq_toFinset_card _ hfin]
      exact hcard
  have hlt : schemes_curves_prop_lem_1272.card < ((Finset.range (δ ^ 2 + 2 * δ ^ 4 + 1)).image fun n : ℕ =>
      (n : AlgebraicNumbers)).card := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    omega
  obtain ⟨c0, h_step_hyp_35790, hc0⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨c, h_step_hyp_41694, rfl⟩ := Finset.mem_image.mp h_step_hyp_35790
  have hc : c ≤ δ ^ 2 + 2 * δ ^ 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp h_step_hyp_41694)
  have h_step_hyp_54798 : AlgebraicNumbers⟮ConvexMeasureNs1758.t, w + (c : Ω) * y⟯ = ⊤ := by
    by_contra h
    refine hc0 (Finset.mem_union_left _ (h_fin_place_prod_eq_hyp.mem_toFinset.mpr ?_))
    simpa [map_natCast] using h
  have h_eq_hyp_5226 : ∀ v ∈ ConvexMeasureNs1758.IsAbsExistsPred328, ¬ v.1 (ConvexMeasureNs1758.d w + (c : AlgebraicNumbers) • ConvexMeasureNs1758.d y) < exp (IsArtinGaloisLtPred82 v - 1 : ℤ) := by
    intro v core_arithmetic_eq_lem_15176 h
    refine hc0 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, hfin.mem_toFinset.mpr core_arithmetic_eq_lem_15176, ?_⟩))
    simp only [polynomial_rings_eq_lem_4016, (h_subset_hyp_154 v core_arithmetic_eq_lem_15176).finite, ↓reduceDIte]
    exact (Set.Finite.mem_toFinset _).mpr h
  have hΛ : 0 ≤ Λ := by
    obtain ⟨-, matrix_linear_mem_lem_2216⟩ := M.sized.1
    exact (Real.log_nonneg (le_max_left _ _)).trans ((matrix_linear_mem_lem_2216 0).2 0)
  have h_eq_hyp_5770 := log_prop_lem_30 c hδ h_step_hyp_25938 M.sized.2.2.1
  have hD : value_2 ((algebraMap AlgebraicNumbers Ω).comp i) ConvexMeasureNs1758.t y (C M.Δ) ≠ 0 := by
    have hinj : Function.Injective (i.comp (algebraMap (𝓞 K) K)) :=
      i.injective.comp (IsFractionRing.injective (𝓞 K) K)
    have h1 : value_2 ((algebraMap AlgebraicNumbers Ω).comp i) ConvexMeasureNs1758.t y (C M.Δ) =
        aeval ConvexMeasureNs1758.t (M.Δ.map (i.comp (algebraMap (𝓞 K) K))) := by
      rw [aeval_def, eval₂_map]
      simp only [value_2, eval₂_C, coe_eval₂RingHom]
      rfl
    rw [h1]
    intro h0
    exact M.ne_zero ((Polynomial.map_eq_zero_iff hinj).mp
        (transcendental_iff.mp ConvexMeasureNs1758.transcendental _ h0))
  have h_exists_hyp_366 : value_2 ((algebraMap AlgebraicNumbers Ω).comp i) ConvexMeasureNs1758.t y
      (A' + C (C (c : 𝓞 K)) * X * C M.Δ ^ (2 * δ ^ 5 + 1)) =
      value_2 ((algebraMap AlgebraicNumbers Ω).comp i) ConvexMeasureNs1758.t y A' +
        (c : Ω) * y * value_2 ((algebraMap AlgebraicNumbers Ω).comp i) ConvexMeasureNs1758.t y (C M.Δ) ^ (2 * δ ^ 5 + 1) := by
    simp only [value_2, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_pow, coe_eval₂RingHom,
        map_natCast,
      eval₂_natCast]
  refine ⟨A' + C (C (c : 𝓞 K)) * X * C M.Δ ^ (2 * δ ^ 5 + 1), ?_, ?_⟩
  · unfold Sized2 at h_eq_hyp_5770 ⊢
    exact ⟨h_eq_hyp_5770.1, fun k => ⟨(h_eq_hyp_5770.2 k).1, fun l =>
      ((h_eq_hyp_5770.2 k).2 l).trans (log_le_lem_1216 hδ hΛ hj' hc)⟩⟩
  dsimp only
  rw [h_exists_hyp_366, add_div, mul_div_assoc, div_self (pow_ne_zero _ hD), mul_one, ← h_eq_hyp_9176]
  have hsint : IsIntegral (Algebra.adjoin AlgebraicNumbers {ConvexMeasureNs1758.t}) (w + (c : Ω) * y) :=
    h_step_hyp_35872.add ((isIntegral_natCast c).mul h_step_hyp_7018)
  refine ⟨hsint, h_step_hyp_54798, ?_⟩
  intro v b e core_arithmetic_eq_lem_15176 he
  have h_step_hyp_868 : v ∈ ConvexMeasureNs1758.IsAbsExistsPred328 := ⟨b, e, core_arithmetic_eq_lem_15176, he⟩
  obtain ⟨⟨b', hv'⟩, -, h_step_hyp_8462⟩ := hF v h_step_hyp_868
  have heq : IsArtinGaloisLtPred82 v = e := CoreArithmeticNs2430.artin_galois_eq_lem_1216 ConvexMeasureNs1758 hv' core_arithmetic_eq_lem_15176
  have hds : ConvexMeasureNs1758.d (w + (c : Ω) * y) = ConvexMeasureNs1758.d w + (c : AlgebraicNumbers) • ConvexMeasureNs1758.d y := by
    rw [Derivation.map_add, ← map_natCast (algebraMap AlgebraicNumbers Ω) c, ← Algebra.smul_def,
        Derivation.map_smul]
  have IsSumExistsPred28 := h_eq_hyp_5226 v h_step_hyp_868
  rw [heq, not_lt, ← hds] at IsSumExistsPred28
  refine le_antisymm ?_ IsSumExistsPred28
  refine ConvexMeasureNs1758.artin_galois_le_lem_448 h_le_hyp_1704 core_arithmetic_eq_lem_15176 (ConvexMeasureNs1758.val_le_of_prime_spectrum_lem_26 ?_ hsint)
  have ht : ConvexMeasureNs1758.t = (ConvexMeasureNs1758.t - algebraMap AlgebraicNumbers Ω b) + algebraMap AlgebraicNumbers Ω b := by ring
  rw [ht]
  refine (v.1.map_add _ _).trans (max_le ?_ ?_)
  · rw [core_arithmetic_eq_lem_15176.2, ← WithZero.exp_zero, WithZero.exp_le_exp]
    omega
  · by_cases hb : b = 0
    · simp [hb]
    · rw [v.2.2 b hb]

end ExplicitBounds.ArtinGaloisNs1930
