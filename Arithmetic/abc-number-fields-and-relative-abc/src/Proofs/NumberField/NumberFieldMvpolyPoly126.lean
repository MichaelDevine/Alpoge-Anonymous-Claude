import Proofs.NumberField.NumberFieldPlaceMvpoly134
import Proofs.WittVector.WittNumberFieldPlaceEq
import Proofs.WittVector.WittNumberFieldMvpolyLe15

noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439
open aux_sym_4249 aux_sym_5167.V aux_sym_5167.V.aux_sym_280 Polynomial NumberField

theorem aux_lem_29469 : mvpolyIdealDef_8 := by
  intro γ σ ν ζ φ 𝒜 I M E τ ℬ e B δ C r ρ hE aux_sym_4369 hτ hℬ hB F _ _ J c t ϑ a b hD hc h_step_15598 htJ aux_sym_4395 h_step_31870 hW
      hβ hzf hzi hδ
  let t' : σ ⊕ Option ν → F := Sum.elim (fun l => t (.inl l)) fun o => o.elim ϑ fun l => t (.inr l)
  have ht't : t' ∘ Sum.map id some = t := by
    funext l
    cases l <;> rfl
  have h_step_4185 : (𝒜.W.map (aux_sym_636 c t)).eval ϑ = 0 := by
    rw [eval_map]
    exact hW
  have hW' : (derivative (𝒜.W.map (aux_sym_636 c t))).eval ϑ ≠ 0 := by
    rw [derivative_map, eval_map]
    exact aux_sym_4369 F c t ϑ hc h_step_31870 hW
  have hN : 0 < 𝒜.W.natDegree := by
    rcases Nat.eq_zero_or_pos 𝒜.W.natDegree with h | h
    · have h1 := (Polynomial.Monic.natDegree_eq_zero 𝒜.monic).1 h
      rw [mvpolyPolyEvalDef_14, h1, eval₂_one] at hW
      exact absurd hW one_ne_zero
    · exact h
  have hτ1 := mvpoly_aeval_eq_lem_104 hN hE hτ F
  have hBD : aux_sym_636 c t' ℬ.D ≠ 0 := by
    have h := hℬ.ne_zero F c t'
    dsimp only at h
    rw [ht't] at h
    refine h h_step_31870 h_step_4185 hW' (fun f => ?_) (by rw [hτ1]; exact one_ne_zero)
    rw [eval_map]
    exact hβ f
  have aux_sym_6589 := hℬ.values F c t' (isUnit_iff_ne_zero.2 hBD)
  dsimp only at aux_sym_6589
  rw [ht't] at aux_sym_6589
  simp only [show t' (.inr none) = ϑ from rfl] at aux_sym_6589
  obtain ⟨u, hu, -, aux_sym_6589⟩ := aux_sym_6589
  have hη : (𝒜.W.map (aux_sym_636 c t)).eval ϑ * u = 0 := by rw [h_step_4185, zero_mul]
  have hAD : aux_sym_636 c t 𝒜.D ≠ 0 := h_step_31870
  have h_step_9423 : ∀ f, mvpolyPolyEvalDef_14 c t' 0 (ℬ.β f) / aux_sym_636 c t' ℬ.D =
      mvpolyPolyEvalDef_14 c t ϑ (𝒜.β f) / aux_sym_636 c t 𝒜.D := by
    intro f
    obtain ⟨-, h_step_52520, -⟩ := aux_sym_6589 f
    have h := h_step_52520 (mvpolyPolyEvalDef_14 c t' 0 (ℬ.β f) / aux_sym_636 c t' ℬ.D) (mul_div_cancel₀ _ hBD)
    rw [eq_div_iff hAD, mul_comm, h, eval_map]
    rfl
  have key : ∀ f (Z : Base 𝒜.W.natDegree M ζ → F),
      (∀ w, aux_sym_636 c t' ℬ.D * Z w = mvpolyPolyEvalDef_14 c t' 0 (ℬ.z f w)) →
      ∀ w, Z w = 0 ∨ Z w = 1 ∨ Z w = -1 ∨ ∃ i, Z w = mvpolyPolyEvalDef_14 c t ϑ (𝒜.z f i) / aux_sym_636 c t 𝒜.D := by
    intro f Z aux_sym_5944
    obtain ⟨h_step_29485, -, h_step_775⟩ := aux_sym_6589 f
    obtain ⟨h1, h2, h3, h4⟩ := h_step_775 Z aux_sym_5944
    simp only [hη, neg_zero] at h1 h2 h3
    have h_step_42864 : ((𝒜.β f).map (aux_sym_636 c t)).eval ϑ ≠ 0 := h_step_29485.ne_zero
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
        exact Or.inr (Or.inl (mul_left_cancel₀ h_step_42864 (h.trans (mul_one _).symm)))
      · rw [zero_pow hj, mul_zero] at h
        exact Or.inl ((mul_eq_zero.1 h).resolve_left h_step_42864)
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
  have aux_sym_5944 : ∀ f w, aux_sym_636 c t' ℬ.D * (mvpolyPolyEvalDef_14 c t' 0 (ℬ.z f w) / aux_sym_636 c t' ℬ.D) =
      mvpolyPolyEvalDef_14 c t' 0 (ℬ.z f w) :=
    fun f w => by field_simp
  have h_step_43670 : aux_sym_4157.ht (0 : F) ≤ C * J := by
    have h0 : aux_sym_4157.ht (0 : F) = 0 := by simp [aux_sym_4157.ht, Height.logHeight₁_zero]
    have hn : 0 ≤ aux_sym_4157.ht ϑ := div_nonneg (Height.zero_le_logHeight₁ ϑ) (Nat.cast_nonneg _)
    rw [h0]
    exact hn.trans aux_sym_4395
  refine hB F J c t' 0 a b hD hc h_step_15598 ?_ h_step_43670 hBD ?_ ?_ ?_ ?_ ?_
  · rintro (l | _ | l)
    exacts [htJ _, aux_sym_4395, htJ _]
  · rw [mvpolyPolyEvalDef_14, hℬ.trivial, eval₂_X]
  · intro f h0
    have h := h_step_9423 f
    rw [h0, zero_div] at h
    exact div_ne_zero (hβ f) hAD h.symm
  · intro w i
    exact aux_sym_810 w (hzf w) (key (b w) _ (aux_sym_5944 (b w)) i)
  · intro v i
    exact le_of_number_field_place_lem_2 v (hzi v) (key (a v) _ (aux_sym_5944 (a v)) i)
  · rw [show (fun f => mvpolyPolyEvalDef_14 c t' 0 (ℬ.β f) / aux_sym_636 c t' ℬ.D) = _ from funext h_step_9423]
    exact hδ

end aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module aux_sym_5167.V aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_349
open aux_sym_5167.V.aux_sym_309 (specialize AuxNs2862 AuxNs409 AuxNs1135)
open aux_sym_5167.V.aux_sym_7037 (aux_sym_388)
open aux_sym_5167.V.aux_sym_7037.AuxNs207.AuxNs1132 (of_witt_mvpoly_lem_23 aux_sym_6714)
open Fintype (card)

namespace AuxNs917

theorem of_number_field_mvpoly_lem_19 (hL : numberFieldDef_42) {γ α β F : Type} [Field F] [NumberField F]
    {den : MvPolynomial (γ ⊕ α) ℤ} {num : β → MvPolynomial (γ ⊕ α) ℤ} {k k' B B' : ℕ} {ρ J : ℝ}
    {c : γ → 𝓞 F}
    {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ} {M : 𝓞 F} (h : NumberFieldMvpolyStruct den num k B ρ J c z τ M)
    (hk : k ≤ k')
    (hB : B' ≤ B) (aux_sym_5952 : 0 ≤ J) : NumberFieldMvpolyStruct den num k' B' ρ J c z τ M where
  aux_sym_7170 := ((hL F).2 B').2.2 B hB |>.trans h.aux_sym_7170
  small := h.small
  size l := ⟨(h.size l).1, (h.size l).2.trans (Nat.cast_le.2 hk)⟩
  aux_sym_3930 := h.aux_sym_3930
  rel := h.rel
  modulus := ⟨h.modulus.1, h.modulus.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) aux_sym_5952)⟩

end AuxNs917

end aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module aux_sym_5167.V aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_349
  aux_sym_5167.V.aux_sym_309
open aux_sym_4157 (ht)
open aux_sym_5167.V.aux_sym_7037 (aux_sym_388 numberFieldSumDef_3)
open Fintype (card)

namespace AuxNs3555

theorem of_number_field_mvpoly_lem_18 {γ F R : Type} [Fintype γ] [Field F] [NumberField F] [CommRing R]
    {I : Ideal (MvPolynomial γ ℤ)} {c : γ → F} (hc : AuxNs1139 I c) (m : 𝓞 F) (y : γ → 𝓞 F)
    (hy : ∀ g, algebraMap (𝓞 F) F (y g) = algebraMap (𝓞 F) F m * c g) (s : 𝓞 F →+* R) (u : R)
    (hu : s m * u = 1) : AuxNs1139 I fun g => u * s (y g) := by
  intro P hP
  have h0 : aeval c P = 0 := hc P hP
  set D := P.totalDegree
  have hF := AuxNs5739.coeff_eval_of_mvpoly_lem_2 (Int.castRingHom F) P D le_rfl (algebraMap (𝓞 F) F m) c
  rw [← coe_eval₂Hom, ← algebraMap_int_eq, ← aeval_eq_eval₂Hom, h0, mul_zero] at hF
  set X : 𝓞 F := ∑ a ∈ P.support, Int.castRingHom (𝓞 F) (P.coeff a) * m ^ (D - a.degree) * ∏ i,
      y i ^ a i
    with hX
  have h_step_54353 : X = 0 := by
    apply IsFractionRing.injective (𝓞 F) F
    rw [hX, map_zero, hF, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul, map_pow, map_prod, map_intCast, eq_intCast, hy]
  have hR := AuxNs5739.coeff_eval_of_mvpoly_lem_2 (Int.castRingHom R) P D le_rfl (s m) fun g => u * s (y g)
  have h_step_18188 : ∑ a ∈ P.support, Int.castRingHom R (P.coeff a) * s m ^ (D - a.degree) * ∏ i,
      (s m * (u * s (y i))) ^ a i
      = s X := by
    rw [hX, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul, map_pow, map_prod, map_intCast, eq_intCast, ← mul_assoc, hu, one_mul]
  rw [h_step_18188, h_step_54353, map_zero, ← coe_eval₂Hom, ← algebraMap_int_eq, ← aeval_eq_eval₂Hom] at hR
  have hunit : IsUnit (s m ^ D) := (isUnit_iff_exists_inv.mpr ⟨u, hu⟩).pow D
  exact hunit.mul_right_eq_zero.mp hR

theorem aux_le_lem_10065 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : aux_sym_4393 x ≤ aux_sym_2211 x := by
  have h := ((aux_sym_5167.V.aux_sym_309.aux_lem_23513 F).2 x 0).2.2.2.2.2.2.1
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold aux_sym_4393
  rw [div_le_iff₀ hd]
  linarith

end AuxNs3555

end aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439

end
