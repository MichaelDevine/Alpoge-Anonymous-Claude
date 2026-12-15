import Proofs.WittSubspace.ExplicitInequalitiesMvpolyPolyPred164Part2
import Proofs.WittSubspace.CombinatoricsGraphNs30WittSubspaceEqPart3
import Proofs.WittSubspace.PolynomialRingsNs52HeightWittSubspaceLePart2

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities
open PlacedTensorLiouville Arithmetic2.V Arithmetic2.V.CombinatoricsGraphNs30 Polynomial NumberField

theorem abelian_heights_eq_lem_2852 : IsMvpolyPolyIdealLtPred4 := by
  intro γ σ ν ζ φ 𝒜 I M E τ ℬ e B δ C r ρ hE measurableDef_2 hτ hℬ hB F _ _ J c t ϑ a b hD hc h_step_hyp_17692 htJ val_fld_2606 h_finrank_ne_zero_hyp_2 hW
      hβ hzf hzi hδ
  let t' : σ ⊕ Option ν → F := Sum.elim (fun l => t (.inl l)) fun o => o.elim ϑ fun l => t (.inr l)
  have ht't : t' ∘ Sum.map id some = t := by
    funext l
    cases l <;> rfl
  have h_step_hyp_4764 : (𝒜.W.map (abelianHeightsDef_36 c t)).eval ϑ = 0 := by
    rw [eval_map]
    exact hW
  have hW' : (derivative (𝒜.W.map (abelianHeightsDef_36 c t))).eval ϑ ≠ 0 := by
    rw [derivative_map, eval_map]
    exact measurableDef_2 F c t ϑ hc h_finrank_ne_zero_hyp_2 hW
  have hN : 0 < 𝒜.W.natDegree := by
    rcases Nat.eq_zero_or_pos 𝒜.W.natDegree with h | h
    · have h1 := (Polynomial.Monic.natDegree_eq_zero 𝒜.monic).1 h
      rw [mvpolyPolyDef_1352, h1, eval₂_one] at hW
      exact absurd hW one_ne_zero
    · exact h
  have hτ1 := mvpoly_poly_eq_lem_1994 hN hE hτ F
  have hBD : abelianHeightsDef_36 c t' ℬ.D ≠ 0 := by
    have h := hℬ.ne_zero F c t'
    dsimp only at h
    rw [ht't] at h
    refine h h_finrank_ne_zero_hyp_2 h_step_hyp_4764 hW' (fun f => ?_) (by rw [hτ1]; exact one_ne_zero)
    rw [eval_map]
    exact hβ f
  have core_arithmetic_eq_lem_15176 := hℬ.values F c t' (isUnit_iff_ne_zero.2 hBD)
  dsimp only at core_arithmetic_eq_lem_15176
  rw [ht't] at core_arithmetic_eq_lem_15176
  simp only [show t' (.inr none) = ϑ from rfl] at core_arithmetic_eq_lem_15176
  obtain ⟨u, hu, -, core_arithmetic_eq_lem_15176⟩ := core_arithmetic_eq_lem_15176
  have hη : (𝒜.W.map (abelianHeightsDef_36 c t)).eval ϑ * u = 0 := by rw [h_step_hyp_4764, zero_mul]
  have hAD : abelianHeightsDef_36 c t 𝒜.D ≠ 0 := h_finrank_ne_zero_hyp_2
  have h_step_hyp_10732 : ∀ f, mvpolyPolyDef_1352 c t' 0 (ℬ.β f) / abelianHeightsDef_36 c t' ℬ.D =
      mvpolyPolyDef_1352 c t ϑ (𝒜.β f) / abelianHeightsDef_36 c t 𝒜.D := by
    intro f
    obtain ⟨-, h_eq_hyp_9166, -⟩ := core_arithmetic_eq_lem_15176 f
    have h := h_eq_hyp_9166 (mvpolyPolyDef_1352 c t' 0 (ℬ.β f) / abelianHeightsDef_36 c t' ℬ.D) (mul_div_cancel₀ _ hBD)
    rw [eq_div_iff hAD, mul_comm, h, eval_map]
    rfl
  have key : ∀ f (Z : Base 𝒜.W.natDegree M ζ → F),
      (∀ w, abelianHeightsDef_36 c t' ℬ.D * Z w = mvpolyPolyDef_1352 c t' 0 (ℬ.z f w)) →
      ∀ w, Z w = 0 ∨ Z w = 1 ∨ Z w = -1 ∨ ∃ i, Z w = mvpolyPolyDef_1352 c t ϑ (𝒜.z f i) / abelianHeightsDef_36 c t 𝒜.D := by
    intro f Z IsConvexMeasureExistsPred82
    obtain ⟨h_mem_hyp_2256, -, h_sum_hyp_2⟩ := core_arithmetic_eq_lem_15176 f
    obtain ⟨h1, h2, h3, h4⟩ := h_sum_hyp_2 Z IsConvexMeasureExistsPred82
    simp only [hη, neg_zero] at h1 h2 h3
    have h_ne_zero_hyp_1570 : ((𝒜.β f).map (abelianHeightsDef_36 c t)).eval ϑ ≠ 0 := h_mem_hyp_2256.ne_zero
    have hinl : ∀ j : Fin 𝒜.W.natDegree, Z (.inl j) = if (j : ℕ) + 1 =
        𝒜.W.natDegree then -1 else 0 := by
      intro j
      have hj := j.isLt
      rw [h1 j]
      split_ifs with h
      · have e1 : 𝒜.W.natDegree - (j : ℕ) = 1 := by omega
        have e0 : 𝒜.W.natDegree - (j : ℕ) - 1 = 0 := by omega
        rw [e0, e1, hasseDeriv_one, pow_zero, pow_one, mul_one]
        linear_combination -hu
      · rw [zero_pow (by omega), mul_zero, zero_mul]
    intro w
    rcases w with j | ⟨_ | i, j⟩ | ⟨⟩
    · rw [hinl]
      split_ifs
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl rfl
    · have h := h3 j
      by_cases hj : (j : ℕ) = 0
      · rw [hj, hasseDeriv_zero, LinearMap.id_apply, pow_zero, mul_one] at h
        exact Or.inr (Or.inl (mul_left_cancel₀ h_ne_zero_hyp_1570 (h.trans (mul_one _).symm)))
      · rw [zero_pow hj, mul_zero] at h
        exact Or.inl ((mul_eq_zero.1 h).resolve_left h_ne_zero_hyp_1570)
    · have h := h2 i j
      by_cases hj : (j : ℕ) = 0
      · rw [hj, hasseDeriv_zero, LinearMap.id_apply, pow_zero, mul_one] at h
        refine Or.inr (Or.inr (Or.inr ⟨i, ?_⟩))
        rw [eq_div_iff hAD, mul_comm, h, eval_map]
        rfl
      · rw [zero_pow hj, mul_zero] at h
        exact Or.inl ((mul_eq_zero.1 h).resolve_left hAD)
    · rw [show (fun j => Z (.inl j)) = _ from funext hinl, hτ1, one_mul] at h4
      exact Or.inr (Or.inl h4)
  have IsConvexMeasureExistsPred82 : ∀ f w, abelianHeightsDef_36 c t' ℬ.D * (mvpolyPolyDef_1352 c t' 0 (ℬ.z f w) / abelianHeightsDef_36 c t' ℬ.D) =
      mvpolyPolyDef_1352 c t' 0 (ℬ.z f w) :=
    fun f w => by field_simp
  have h_eq_hyp_7622 : AbcStatement.ht (0 : F) ≤ C * J := by
    have h0 : AbcStatement.ht (0 : F) = 0 := by simp [AbcStatement.ht, Height.logHeight₁_zero]
    have hn : 0 ≤ AbcStatement.ht ϑ := div_nonneg (Height.zero_le_logHeight₁ ϑ) (Nat.cast_nonneg _)
    rw [h0]
    exact hn.trans val_fld_2606
  refine hB F J c t' 0 a b hD hc h_step_hyp_17692 ?_ h_eq_hyp_7622 hBD ?_ ?_ ?_ ?_ ?_
  · rintro (l | _ | l)
    exacts [htJ _, val_fld_2606, htJ _]
  · rw [mvpolyPolyDef_1352, hℬ.trivial, eval₂_X]
  · intro f h0
    have h := h_step_hyp_10732 f
    rw [h0, zero_div] at h
    exact div_ne_zero (hβ f) hAD h.symm
  · intro w i
    exact fin_place_ideal_le_lem w (hzf w) (key (b w) _ (IsConvexMeasureExistsPred82 (b w)) i)
  · intro v i
    exact witt_subspace_le_of_inf_place_lem_4 v (hzi v) (key (a v) _ (IsConvexMeasureExistsPred82 (a v)) i)
  · rw [show (fun f => mvpolyPolyDef_1352 c t' 0 (ℬ.β f) / abelianHeightsDef_36 c t' ℬ.D) = _ from funext h_step_hyp_10732]
    exact hδ

end Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module Arithmetic2.V Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 WittSubspaceNs70
open Arithmetic2.V.WittSubspaceNs60 (specialize WittSubspaceNs468 AbelianHeightsStateNs CoreArithmeticNs596)
open Arithmetic2.V.EffectiveForm (Bounded2)
open Arithmetic2.V.EffectiveForm.PolynomialRingsNs52.WittSubspaceNs168 (witt_subspace_prop_of_witt_mvpoly_lem_92 witt_subspace_prop_of_mvpoly_poly_lem_190)
open Fintype (card)

namespace PolynomialRingsNs270

theorem polynomial_rings_prop_of_mvpoly_poly_lem_778 (hL : WittSubspaceStruct50) {γ α β F : Type} [Field F] [NumberField F]
    {den : MvPolynomial (γ ⊕ α) ℤ} {num : β → MvPolynomial (γ ⊕ α) ℤ} {k k' B B' : ℕ} {ρ J : ℝ}
    {c : γ → 𝓞 F}
    {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ} {M : 𝓞 F} (h : MvpolyPolyStruct200 den num k B ρ J c z τ M)
    (hk : k ≤ k')
    (hB : B' ≤ B) (matrix_eq_zero_lem_168 : 0 ≤ J) : MvpolyPolyStruct200 den num k' B' ρ J c z τ M where
  IsLogPrimeEqPred := ((hL F).2 B').2.2 B hB |>.trans h.IsLogPrimeEqPred
  small := h.small
  size l := ⟨(h.size l).1, (h.size l).2.trans (Nat.cast_le.2 hk)⟩
  artin_galois_ne_zero_of_matrix_det_lem := h.artin_galois_ne_zero_of_matrix_det_lem
  rel := h.rel
  modulus := ⟨h.modulus.1, h.modulus.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) matrix_eq_zero_lem_168)⟩

end PolynomialRingsNs270

end Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module Arithmetic2.V Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 WittSubspaceNs70
  Arithmetic2.V.WittSubspaceNs60
open AbcStatement (ht)
open Arithmetic2.V.EffectiveForm (Bounded2 IsSumLePred28)
open Fintype (card)

namespace WittSubspaceHeightNs2

theorem polynomial_rings_eq_of_mvpoly_poly_lem_948 {γ F R : Type} [Fintype γ] [Field F] [NumberField F] [CommRing R]
    {I : Ideal (MvPolynomial γ ℤ)} {c : γ → F} (hc : MatrixLinearNs402 I c) (m : 𝓞 F) (y : γ → 𝓞 F)
    (hy : ∀ g, algebraMap (𝓞 F) F (y g) = algebraMap (𝓞 F) F m * c g) (s : 𝓞 F →+* R) (u : R)
    (hu : s m * u = 1) : MatrixLinearNs402 I fun g => u * s (y g) := by
  intro P hP
  have h0 : aeval c P = 0 := hc P hP
  set D := P.totalDegree
  have hF := WittSubspaceWeightNs6.supp_coeff_mem_of_mvpoly_poly_lem_76 (Int.castRingHom F) P D le_rfl (algebraMap (𝓞 F) F m) c
  rw [← coe_eval₂Hom, ← algebraMap_int_eq, ← aeval_eq_eval₂Hom, h0, mul_zero] at hF
  set X : 𝓞 F := ∑ a ∈ P.support, Int.castRingHom (𝓞 F) (P.coeff a) * m ^ (D - a.degree) * ∏ i,
      y i ^ a i
    with hX
  have h_step_hyp_61424 : X = 0 := by
    apply IsFractionRing.injective (𝓞 F) F
    rw [hX, map_zero, hF, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul, map_pow, map_prod, map_intCast, eq_intCast, hy]
  have hR := WittSubspaceWeightNs6.supp_coeff_mem_of_mvpoly_poly_lem_76 (Int.castRingHom R) P D le_rfl (s m) fun g => u * s (y g)
  have h_le_hyp_5052 : ∑ a ∈ P.support, Int.castRingHom R (P.coeff a) * s m ^ (D - a.degree) * ∏ i,
      (s m * (u * s (y i))) ^ a i
      = s X := by
    rw [hX, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul, map_pow, map_prod, map_intCast, eq_intCast, ← mul_assoc, hu, one_mul]
  rw [h_le_hyp_5052, h_step_hyp_61424, map_zero, ← coe_eval₂Hom, ← algebraMap_int_eq, ← aeval_eq_eval₂Hom] at hR
  have hunit : IsUnit (s m ^ D) := (isUnit_iff_exists_inv.mpr ⟨u, hu⟩).pow D
  exact hunit.mul_right_eq_zero.mp hR

theorem finrank_le_lem_330 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : logNorm x ≤ logHeightFinrankDef_2 x := by
  have h := ((Arithmetic2.V.WittSubspaceNs60.finrank_lt_lem_84 F).2 x 0).2.2.2.2.2.2.1
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold logNorm
  rw [div_le_iff₀ hd]
  linarith

end WittSubspaceHeightNs2

end Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities

end
