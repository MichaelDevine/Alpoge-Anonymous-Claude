import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionIdealNe40
import Proofs.ArtinGalois.DeductionIdealNormIdealPart3
import Proofs.ArtinGalois.DeductionArtinGaloisEqPart8
import Proofs.ArtinGalois.DeductionArtinGaloisEqPart18

namespace Deduction

namespace ArtinGaloisNs1706

open NumberField NumberField.InfinitePlace

noncomputable section

private theorem artin_galois_eq_of_galois_ideal_lem_16 {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (ψ : Gal(L/K) →* ℂˣ) {p : Ideal (𝓞 K)}
    (hp : p.IsMaximal) (hp0 : p ≠ ⊥) (n : ℕ) :
    idealIdealDef_26 K L ψ (p ^ n) = (ψ (convexMeasureDef_12 K L p) : ℂ) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Ideal.one_eq_top, ideal_ne_lem_40]
  | succ n ih =>
    have hpn : p ^ n ≠ ⊥ := pow_ne_zero n hp0
    rw [pow_succ, artin_galois_eq_of_ideal_lem_72 ψ hpn hp0, ih, artin_galois_eq_of_ideal_lem_70 ψ hp hp0, pow_succ]

private theorem ideal_eq_lem_136 {K E : Type} [Field K] [NumberField K] [Field E]
    [NumberField E] [Algebra K E] (P : Ideal (𝓞 E)) [P.IsMaximal] :
    Ideal.relNorm (𝓞 K) P = (P.under (𝓞 K)) ^ P.inertiaDeg (𝓞 K) := by
  have : PerfectField (FractionRing (𝓞 K)) := inferInstance
  exact Ideal.relNorm_eq_pow_of_isMaximal P (P.under (𝓞 K))

private theorem artin_galois_prop_of_galois_ideal_lem_14 {K E L L' : Type} [Field K] [NumberField K]
    [Field E] [NumberField E] [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra K E]
    [Algebra E L'] [Algebra K L'] [Algebra K L] [Algebra L L'] [IsScalarTower K E L']
    [IsScalarTower K L L'] [IsGalois K L] [IsGalois K L'] [IsGalois E L']
    (hab : ∀ a b : Gal(L'/K), a * b = b * a) (ψ : Gal(L/K) →* ℂˣ) {Q : ℕ} {ζ : 𝓞 L'}
    (hζ : ζ ^ Q = 1) (P : Ideal (𝓞 E)) (h_step_hyp_1450 : P.IsMaximal) (hPQ : ((Q : ℕ) : 𝓞 E) ∉ P)
    (h_sum_eq_zero_hyp : ¬ IsInfPlaceIdealIdealExistsPred K L' (P.under (𝓞 K))) :
    ∃ g : Gal(L'/E), idealIdealDef_26 K L ψ (Ideal.relNorm (𝓞 K) P) =
      ψ ((g.restrictScalars K).restrictNormal L) ∧ g • ζ = ζ ^ Ideal.absNorm P := by
  set p := P.under (𝓞 K) with h_step_hyp_13888
  have matrix_linear_eq_lem_7668 : p.IsMaximal := Ideal.IsMaximal.under (𝓞 K) P
  have hp0 : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField matrix_linear_eq_lem_7668 (RingOfIntegers.not_isField K)
  obtain ⟨P', h_step_hyp_54500, h_step_hyp_8668⟩ : ∃ P' : Ideal (𝓞 L'), P'.IsMaximal ∧ P'.LiesOver P :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral P
  have h_step_hyp_39202 : P'.under (𝓞 E) = P := (Ideal.LiesOver.over (P := P') (p := P)).symm
  have h_step_hyp_23018 : P'.under (𝓞 K) = p := by rw [h_step_hyp_13888, ← h_step_hyp_39202, Ideal.under_under]
  have h_step_hyp_24040 : P'.inertia Gal(L'/K) = ⊥ := artin_galois_eq_of_galois_ideal_lem_10 h_sum_eq_zero_hyp P' h_step_hyp_23018
  have h_step_hyp_40878 : ¬ IsInfPlaceIdealIdealExistsPred E L' P := by
    rintro ⟨CoreArithmeticNs3418, h_step_hyp_22690, h_step_hyp_3408, h_ne_zero_hyp_604⟩
    apply h_ne_zero_hyp_604
    have := h_step_hyp_22690
    have hK : CoreArithmeticNs3418.inertia Gal(L'/K) = ⊥ :=
      artin_galois_eq_of_galois_ideal_lem_10 h_sum_eq_zero_hyp CoreArithmeticNs3418 (by rw [h_step_hyp_13888, ← h_step_hyp_3408, Ideal.under_under])
    rw [eq_bot_iff]
    intro σ hσ
    have h1 : σ.restrictScalars K ∈ CoreArithmeticNs3418.inertia Gal(L'/K) := by
      rw [Ideal.mem_inertia] at hσ ⊢
      exact hσ
    rw [hK, Subgroup.mem_bot] at h1
    rw [Subgroup.mem_bot]
    exact AlgEquiv.restrictScalars_injective K (h1.trans rfl)
  have h_step_hyp_51694 : ∀ a b : Gal(L'/E), a * b = b * a := fun a b =>
    AlgEquiv.restrictScalars_injective K (hab (a.restrictScalars K) (b.restrictScalars K))
  set g := convexMeasureDef_12 E L' P with h_step_hyp_50890
  have hg : IsArithFrobAt (𝓞 E) g P' := artin_galois_prop_of_galois_ideal_lem h_step_hyp_51694 h_step_hyp_1450 h_step_hyp_40878 P' h_step_hyp_39202
  set F := convexMeasureDef_12 K L' p with h_step_hyp_33128
  have hF : IsArithFrobAt (𝓞 K) F P' := artin_galois_prop_of_galois_ideal_lem hab matrix_linear_eq_lem_7668 h_sum_eq_zero_hyp P' h_step_hyp_23018
  have constantH : g.restrictScalars K = F ^ P.inertiaDeg (𝓞 K) := by
    have h := artin_galois_mem_of_galois_ideal_lem_2 (K := K) P' g hg F hF
    rw [h_step_hyp_24040, Subgroup.mem_bot, h_step_hyp_39202, mul_inv_eq_one] at h
    exact h
  set P'' := P'.under (𝓞 L) with h_step_hyp_26810
  have h_step_hyp_35214 : P''.under (𝓞 K) = p := by rw [Ideal.under_under, h_step_hyp_23018]
  have prop_fld_480 : IsArithFrobAt (𝓞 K) (F.restrictNormal L) P'' :=
    artin_galois_prop_of_galois_ideal_lem_12 P' F hF
  have h_eq_hyp_5272 : ∀ a b : Gal(L/K), a * b = b * a := by
    intro a b
    obtain ⟨a', rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) L' a
    obtain ⟨b', rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) L' b
    rw [← map_mul, ← map_mul, hab]
  have h_mem_hyp_1370 : P''.inertia Gal(L/K) = ⊥ := by
    rw [ArtinGaloisNs2122.artin_galois_iff_of_ideal_lem_10]
    have h1 : P'.ramificationIdx (𝓞 K) = 1 := ArtinGaloisNs2122.artin_galois_iff_of_ideal_lem_10.mp h_step_hyp_24040
    have h2 := Ideal.ramificationIdx_tower (R := 𝓞 K) (q := P'') (r := P')
    rw [h1] at h2
    exact Nat.eq_one_of_mul_eq_one_right h2.symm
  have h_step_hyp_9988 : convexMeasureDef_12 K L p = F.restrictNormal L := by
    rw [← h_step_hyp_35214]
    exact artin_galois_eq_of_galois_ideal_lem_4 h_eq_hyp_5272 P'' h_mem_hyp_1370 _ prop_fld_480
  refine ⟨g, ?_, ?_⟩
  · rw [ideal_eq_lem_136 P, artin_galois_eq_of_galois_ideal_lem_16 ψ matrix_linear_eq_lem_7668 hp0, h_step_hyp_9988, constantH]
    have h3 : (F ^ P.inertiaDeg (𝓞 K)).restrictNormal L =
        (F.restrictNormal L) ^ P.inertiaDeg (𝓞 K) :=
      map_pow (AlgEquiv.restrictNormalHom (F := K) (K₁ := L') L) F _
    rw [h3, map_pow, Units.val_pow_eq_pow_val]
  · have h_ideal_prime_le_hyp_4 : ((Q : ℕ) : 𝓞 L') ∉ P' := by
      intro h
      apply hPQ
      rw [← h_step_hyp_39202, Ideal.under, Ideal.mem_comap, map_natCast]
      exact h
    rw [ideal_norm_ideal_eq_of_galois_lem g P' hg hζ h_ideal_prime_le_hyp_4, h_step_hyp_39202]

theorem artin_galois_prop_of_galois_ideal_lem_2 {K E L L' : Type} [Field K] [NumberField K] [Field E]
    [NumberField E] [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra K E]
    [Algebra E L'] [Algebra K L'] [Algebra K L] [Algebra L L'] [IsScalarTower K E L']
    [IsScalarTower K L L'] [IsGalois K L] [IsGalois K L'] [IsGalois E L']
    (hab : ∀ a b : Gal(L'/K), a * b = b * a) (ψ : Gal(L/K) →* ℂˣ) {Q : ℕ} {ζ : 𝓞 L'}
    (hζ : ζ ^ Q = 1) {J : Ideal (𝓞 E)} (matrix_eq_zero_lem_168 : J ≠ ⊥)
    (h_le_hyp_6572 : IsCoprime J (Ideal.span {(Q : 𝓞 E)}))
    (h_step_hyp_852 : ∀ P : Ideal (𝓞 E), P.IsMaximal → J ≤ P → ¬ IsInfPlaceIdealIdealExistsPred K L' (P.under (𝓞 K))) :
    ∃ g : Gal(L'/E), idealIdealDef_26 K L ψ (Ideal.relNorm (𝓞 K) J) =
      ψ ((g.restrictScalars K).restrictNormal L) ∧ g • ζ = ζ ^ Ideal.absNorm J := by
  revert matrix_eq_zero_lem_168 h_le_hyp_6572 h_step_hyp_852
  refine UniqueFactorizationMonoid.induction_on_prime J ?_ ?_ ?_
  · intro matrix_eq_zero_lem_168
    exact absurd Ideal.zero_eq_bot matrix_eq_zero_lem_168
  · intro x hx _ _ _
    rw [Ideal.isUnit_iff.mp hx]
    refine ⟨1, ?_, ?_⟩
    · rw [Ideal.relNorm_top, ideal_ne_lem_40]
      have h1 : ((1 : Gal(L'/E)).restrictScalars K).restrictNormal L = 1 :=
        map_one ((AlgEquiv.restrictNormalHom (F := K) (K₁ := L') L).comp
          (AlgEquiv.restrictScalarsHom (S := E) (A := L') K))
      rw [h1, map_one, Units.val_one]
    · rw [← Ideal.one_eq_top, map_one, pow_one, one_smul]
  · intro B P hB hP ih matrix_eq_zero_lem_168 h_le_hyp_6572 h_step_hyp_852
    have hP0 : P ≠ ⊥ := hP.ne_zero
    have h_step_hyp_1450 : P.IsMaximal := ((Ideal.prime_iff_isPrime hP0).mp hP).isMaximal hP0
    have hB0 : B ≠ ⊥ := hB
    have hPQ' : IsCoprime P (Ideal.span {(Q : 𝓞 E)}) := h_le_hyp_6572.of_mul_left_left
    have h_step_hyp_57196 : IsCoprime B (Ideal.span {(Q : 𝓞 E)}) := h_le_hyp_6572.of_mul_left_right
    have hPQ : ((Q : ℕ) : 𝓞 E) ∉ P := by
      intro h
      have h3 : P ⊔ Ideal.span {(Q : 𝓞 E)} = ⊤ := Ideal.isCoprime_iff_sup_eq.mp hPQ'
      exact h_step_hyp_1450.ne_top (top_le_iff.mp
        (h3 ▸ sup_le le_rfl ((Ideal.span_singleton_le_iff_mem P).mpr h)))
    have h_not_hyp_176 : ¬ IsInfPlaceIdealIdealExistsPred K L' (P.under (𝓞 K)) := h_step_hyp_852 P h_step_hyp_1450 Ideal.mul_le_left
    have h_step_hyp_25634 : ∀ R : Ideal (𝓞 E), R.IsMaximal → B ≤ R →
        ¬ IsInfPlaceIdealIdealExistsPred K L' (R.under (𝓞 K)) :=
      fun R hR h_discr_finrank_eq_hyp_2 => h_step_hyp_852 R hR (le_trans Ideal.mul_le_right h_discr_finrank_eq_hyp_2)
    obtain ⟨g1, h1, h_eq_hyp_8490⟩ := artin_galois_prop_of_galois_ideal_lem_14 hab ψ hζ P h_step_hyp_1450 hPQ h_not_hyp_176
    obtain ⟨g2, h2, h2'⟩ := ih hB0 h_step_hyp_57196 h_step_hyp_25634
    refine ⟨g1 * g2, ?_, ?_⟩
    · have h_le_hyp_10786 : Ideal.relNorm (𝓞 K) P ≠ ⊥ := fun h => hP0 (Ideal.relNorm_eq_bot_iff.mp h)
      have hnB : Ideal.relNorm (𝓞 K) B ≠ ⊥ := fun h => hB0 (Ideal.relNorm_eq_bot_iff.mp h)
      rw [map_mul, artin_galois_eq_of_ideal_lem_72 ψ h_le_hyp_10786 hnB, h1, h2]
      have h4 : ((g1 * g2).restrictScalars K).restrictNormal L =
          (g1.restrictScalars K).restrictNormal L * (g2.restrictScalars K).restrictNormal L :=
        map_mul ((AlgEquiv.restrictNormalHom (F := K) (K₁ := L') L).comp
          (AlgEquiv.restrictScalarsHom (S := E) (A := L') K)) g1 g2
      rw [h4, map_mul, Units.val_mul]
    · rw [mul_smul, h2', smul_pow', h_eq_hyp_8490, map_mul, pow_mul]

end

end ArtinGaloisNs1706

end Deduction
