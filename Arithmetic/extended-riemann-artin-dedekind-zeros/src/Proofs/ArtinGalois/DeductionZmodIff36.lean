import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionArtinGaloisEqPart9
import Proofs.WittSubspace.DeductionWittSubspaceInj
import Proofs.ArtinGalois.DeductionArtinGaloisGaloisPart3
import Proofs.ArtinGalois.DeductionCardLe196
import Proofs.ArtinGalois.DeductionIdealGalois
import Proofs.ArtinGalois.DeductionArtinGaloisInf
import Proofs.ArtinGalois.DeductionIdealEqGaloisPart2
import Proofs.ArtinGalois.DeductionIdealNe40

namespace Deduction

namespace ArtinGaloisNs1706

open NumberField NumberField.InfinitePlace

noncomputable section

private lemma zmod_iff_lem_36 {L' : Type} [Field L'] [NumberField L'] {Q : ℕ} {ζ : 𝓞 L'}
    (hζ : IsPrimitiveRoot ζ Q) (hQ : 0 < Q) (a b : ℕ) : ζ ^ a = ζ ^ b ↔ ((a : ZMod Q) = b) := by
  have hfin : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.mpr ⟨Q, hQ, hζ.pow_eq_one⟩
  rw [ZMod.natCast_eq_natCast_iff, hζ.eq_orderOf]
  exact hfin.pow_eq_pow_iff_modEq

private lemma coprime_prop_of_ideal_lem_2 {R : Type} [CommRing R] (P A : Ideal R) (hP : P.IsMaximal)
    (h : ¬ A ≤ P) : IsCoprime P A := by
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra coeff_ne_zero_of_val_lem
  exact h (le_sup_right.trans (hP.eq_of_le coeff_ne_zero_of_val_lem le_sup_left).ge)

private lemma artin_galois_ne_of_ideal_lem_4 {R : Type} [CommRing R] [IsDomain R] (I J : Ideal R) (hI : I ≠ ⊥)
    (matrix_eq_zero_lem_168 : J ≠ ⊥) : I * J ≠ ⊥ := by
  rw [← Ideal.zero_eq_bot] at hI matrix_eq_zero_lem_168 ⊢
  exact mul_ne_zero hI matrix_eq_zero_lem_168

private lemma artin_galois_ne_of_ideal_lem_6 {R : Type} [CommRing R] [IsDomain R] (I : Ideal R) (n : ℕ)
    (hI : I ≠ ⊥) : I ^ n ≠ ⊥ := by
  rw [← Ideal.zero_eq_bot] at hI ⊢
  exact pow_ne_zero n hI

theorem artin_galois_prop_of_galois_prime_lem (hH : DiffNormStruct) (h₁ : GaloisIdealFinrankStruct6) (h₂ : GaloisIdealFinrankStruct8)
    {K L L' : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field L'] [NumberField L'] [Algebra K L] [Algebra L L'] [Algebra K L'] [IsScalarTower K L L']
    [IsGalois K L] [IsGalois K L'] (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ) {Q : ℕ}
    (hQ : Q.Prime) (h_le_hyp_5894 : 2 < Q) {ζ : 𝓞 L'} (hζ : IsPrimitiveRoot ζ Q)
    (h_step_hyp_23158 : ∀ g : Gal(L'/K), (∀ x : L, g (algebraMap L L' x) = algebraMap L L' x) → g • ζ = ζ →
      g = 1)
    (hunr : ∀ p : Ideal (𝓞 K), p.IsMaximal → (Q : 𝓞 K) ∉ p → ¬ IsInfPlaceIdealIdealExistsPred K L p →
      ¬ IsInfPlaceIdealIdealExistsPred K L' p)
    (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (h_step_hyp_58514 : ∀ p : Ideal (𝓞 K), p.IsMaximal → IsInfPlaceIdealIdealExistsPred K L p → m ≤ p)
    {x y : Ideal (𝓞 K)} (hx : x.IsMaximal) (hy : y.IsMaximal) (hxm : IsCoprime x m)
    (h_step_hyp_56996 : IsCoprime y m) (hxQ : (Q : 𝓞 K) ∉ x) (h_step_hyp_55972 : (Q : 𝓞 K) ∉ y) (c : ℕ)
    (hσ : convexMeasureDef_12 K L x = convexMeasureDef_12 K L y ^ c)
    (ht : ((Ideal.absNorm x : ℕ) : ZMod Q) = ((Ideal.absNorm y : ℕ) : ZMod Q) ^ c)
    (h_step_hyp_30152 : orderOf (convexMeasureDef_12 K L y) ∣ orderOf ((Ideal.absNorm y : ℕ) : ZMod Q)) :
    IsIdealCoprimeIdealExistsPred K L m x (y ^ c) := by
  classical
  have hab : ∀ a b : Gal(L/K), a * b = b * a := fun a b => hψ (by rw [map_mul, map_mul, mul_comm])
  have h_ne_zero_hyp_604 : 0 < Q := hQ.pos
  have : NeZero Q := ⟨hQ.ne_zero⟩
  have h_step_hyp_19860 : ∀ g : Gal(L'/K), ∃ a : ℕ, g • ζ = ζ ^ a := by
    intro g
    have h1 : (g • ζ) ^ Q = 1 := by rw [← smul_pow', hζ.pow_eq_one, smul_one]
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one h1
    exact ⟨i, hi.symm⟩
  have hab' : ∀ a b : Gal(L'/K), a * b = b * a := by
    intro a b
    obtain ⟨i, hi⟩ := h_step_hyp_19860 a
    obtain ⟨j, hj⟩ := h_step_hyp_19860 b
    refine artin_galois_eq_of_galois_lem_34 hζ h_step_hyp_23158 ?_ ?_
    · change AlgEquiv.restrictNormalHom L (a * b) = AlgEquiv.restrictNormalHom L (b * a)
      rw [map_mul, map_mul, hab]
    · rw [mul_smul, mul_smul, hi, hj, smul_pow', smul_pow', hi, hj, ← pow_mul, ← pow_mul, mul_comm]
  have hnr : ∀ p : Ideal (𝓞 K), p.IsMaximal → IsCoprime p m → ¬ IsInfPlaceIdealIdealExistsPred K L p := by
    intro p hp matrix_linear_eq_lem_7668 hr
    have hle := h_step_hyp_58514 p hp hr
    rw [Ideal.isCoprime_iff_sup_eq, sup_eq_left.mpr hle] at matrix_linear_eq_lem_7668
    exact hp.ne_top matrix_linear_eq_lem_7668
  have hxL := hnr x hx hxm
  have hyL := hnr y hy h_step_hyp_56996
  have h_le_hyp_14398 := hunr x hx hxQ hxL
  have h_eq_hyp_6610 := hunr y hy h_step_hyp_55972 hyL
  obtain ⟨hxr, hxz⟩ := artin_galois_prop_of_galois_ideal_lem_8 hζ h_step_hyp_23158 hab hab' hx hxQ hxL h_le_hyp_14398
  obtain ⟨hyr, hyz⟩ := artin_galois_prop_of_galois_ideal_lem_8 hζ h_step_hyp_23158 hab hab' hy h_step_hyp_55972 hyL h_eq_hyp_6610
  have h_step_hyp_57844 : ∀ k : ℕ, convexMeasureDef_12 K L' y ^ k • ζ = ζ ^ (Ideal.absNorm y) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_smul, hyz, smul_pow', ih, ← pow_mul, ← pow_succ]
  have hres : ∀ k : ℕ, (convexMeasureDef_12 K L' y ^ k).restrictNormal L = convexMeasureDef_12 K L y ^ k := by
    intro k
    change AlgEquiv.restrictNormalHom L (convexMeasureDef_12 K L' y ^ k) = _
    rw [map_pow]
    exact congrArg (· ^ k) hyr
  have hxy : convexMeasureDef_12 K L' x = convexMeasureDef_12 K L' y ^ c := by
    refine artin_galois_eq_of_galois_lem_34 hζ h_step_hyp_23158 ?_ ?_
    · rw [hxr, hres, hσ]
    · rw [hxz, h_step_hyp_57844, zmod_iff_lem_36 hζ h_ne_zero_hyp_604, ht, Nat.cast_pow]
  set H : Subgroup Gal(L'/K) := Subgroup.zpowers (convexMeasureDef_12 K L' y) with h_step_hyp_47006
  set E := IntermediateField.fixedField H with h_step_hyp_46612
  have hfix : IntermediateField.fixingSubgroup E = H := IntermediateField.fixingSubgroup_fixedField H
  have h_mem_hyp_2690 : ∀ g : Gal(L'/E), g.restrictScalars K ∈ H := by
    intro g
    rw [← hfix, IntermediateField.mem_fixingSubgroup_iff]
    intro z hz
    exact g.commutes ⟨z, hz⟩
  have h_step_hyp_57730 : ∀ (g : Gal(L'/E)) (n : ℕ), (g ^ n).restrictScalars K = (g.restrictScalars K) ^ n :=
    fun g n => map_pow (AlgEquiv.restrictScalarsHom K : Gal(L'/E) →* Gal(L'/K)) g n
  have h_step_hyp_4282 : ∀ g : Gal(L'/E), g • ζ = (g.restrictScalars K) • ζ := fun g => rfl
  have h_mem_hyp_1010 : convexMeasureDef_12 K L' x ∈ H := by rw [hxy]; exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) c
  have h_mem_hyp_1582 : convexMeasureDef_12 K L' y ∈ H := Subgroup.mem_zpowers _
  obtain ⟨MvpolyPolyStruct20, hPx, h_step_hyp_7634⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L') x
  obtain ⟨CoreArithmeticNs1462, h_step_hyp_38010, h_step_hyp_14958⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L') y
  have h_step_hyp_46530 : MvpolyPolyStruct20.under (𝓞 K) = x := ((Ideal.liesOver_iff _ _).mp h_step_hyp_7634).symm
  have h_step_hyp_34666 : CoreArithmeticNs1462.under (𝓞 K) = y := ((Ideal.liesOver_iff _ _).mp h_step_hyp_14958).symm
  obtain ⟨h_le_hyp_13642, h_step_hyp_62182, h_fin_place_prod_eq_hyp_2⟩ := ideal_eq_of_galois_lem hab' H hx h_le_hyp_14398 h_mem_hyp_1010 MvpolyPolyStruct20 h_step_hyp_46530
  obtain ⟨h_step_hyp_32994, h_step_hyp_59806, h_finite_hyp_36⟩ := ideal_eq_of_galois_lem hab' H hy h_eq_hyp_6610 h_mem_hyp_1582 CoreArithmeticNs1462 h_step_hyp_34666
  have h_step_hyp_20224 : ∀ g : Gal(L'/E), ∃ n : ℕ, g = convexMeasureDef_12 E L' (CoreArithmeticNs1462.under (𝓞 E)) ^ n := by
    intro g
    obtain ⟨n, hn⟩ := (mem_powers_iff_mem_zpowers).mpr (h_mem_hyp_2690 g)
    refine ⟨n, AlgEquiv.restrictScalars_injective K ?_⟩
    rw [h_step_hyp_57730, h_finite_hyp_36]
    exact hn.symm
  have h_step_hyp_44368 : ∀ g : Gal(L'/E), g • ζ = ζ → g = 1 := by
    intro g hg
    obtain ⟨n, rfl⟩ := h_step_hyp_20224 g
    rw [h_step_hyp_4282, h_step_hyp_57730, h_finite_hyp_36] at hg
    have h2 : ζ ^ (Ideal.absNorm y) ^ n = ζ ^ 1 := by rw [pow_one, ← h_step_hyp_57844]; exact hg
    have h3 := (zmod_iff_lem_36 hζ h_ne_zero_hyp_604 _ _).mp h2
    rw [Nat.cast_pow, Nat.cast_one] at h3
    have h5 : convexMeasureDef_12 K L y ^ n = 1 := orderOf_dvd_iff_pow_eq_one.mp (h_step_hyp_30152.trans (orderOf_dvd_of_pow_eq_one h3))
    have core_arithmetic_eq_lem_23628 : convexMeasureDef_12 K L' y ^ n = 1 := by
      refine artin_galois_eq_of_galois_lem_34 hζ h_step_hyp_23158 ?_ ?_
      · rw [hres, h5]
        change (1 : Gal(L/K)) = AlgEquiv.restrictNormalHom L 1
        rw [map_one]
      · rw [hg, one_smul]
    refine AlgEquiv.restrictScalars_injective K ?_
    rw [h_step_hyp_57730, h_finite_hyp_36, core_arithmetic_eq_lem_23628]
    rfl
  have : IsCyclic Gal(L'/E) := ⟨⟨convexMeasureDef_12 E L' (CoreArithmeticNs1462.under (𝓞 E)), fun g => by
    obtain ⟨n, rfl⟩ := h_step_hyp_20224 g
    exact ⟨n, by simp⟩⟩⟩
  obtain ⟨h_step_hyp_27436, h_step_hyp_2658⟩ := inj_prop_lem_134 (G := Gal(L'/E))
  obtain ⟨m₀, hm₀, h_step_hyp_15160, det_exists_lem_30⟩ :=
    ideal_prop_of_galois_lem hH h₁ h₂ h_step_hyp_27436 h_step_hyp_2658 hQ h_le_hyp_5894 hζ h_step_hyp_44368
  set X := MvpolyPolyStruct20.under (𝓞 E) with h_step_hyp_53260
  set Y := CoreArithmeticNs1462.under (𝓞 E) with h_step_hyp_54166
  have h_step_hyp_21214 : X.IsMaximal := Ideal.IsMaximal.under _ _
  have h_step_hyp_52188 : Y.IsMaximal := Ideal.IsMaximal.under _ _
  have hx0 : x ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hx (NumberField.RingOfIntegers.not_isField K)
  have hy0 : y ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hy (NumberField.RingOfIntegers.not_isField K)
  have h_step_hyp_61424 : X ≠ ⊥ := fun h => hx0 (by rw [← h_le_hyp_13642, h, Ideal.relNorm_bot])
  have h_mem_hyp_2608 : Y ≠ ⊥ := fun h => hy0 (by rw [← h_step_hyp_32994, h, Ideal.relNorm_bot])
  have h_det_hyp_82 : X.under (𝓞 K) = x := by rw [h_step_hyp_53260, Ideal.under_under]; exact h_step_hyp_46530
  have h_mem_hyp_1758 : Y.under (𝓞 K) = y := by rw [h_step_hyp_54166, Ideal.under_under]; exact h_step_hyp_34666
  set core_arithmetic_eq_lem_15772 : Ideal (𝓞 E) := m₀ * Ideal.span {(Q : 𝓞 E)} * m.map (algebraMap (𝓞 K) (𝓞 E)) with h_step_hyp_28540
  have h_eq_hyp_134 : (Q : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne_zero
  have h_ne_hyp_310 : core_arithmetic_eq_lem_15772 ≠ ⊥ := artin_galois_ne_of_ideal_lem_4 _ _ (artin_galois_ne_of_ideal_lem_4 _ _ hm₀ (by rwa [Ne, Ideal.span_singleton_eq_bot]))
    (Ideal.map_ne_bot_of_ne_bot hm)
  have h_le_hyp_13122 : core_arithmetic_eq_lem_15772 ≤ m₀ := Ideal.mul_le_left.trans Ideal.mul_le_left
  have h_ideal_le_hyp_18 : core_arithmetic_eq_lem_15772 ≤ Ideal.span {(Q : 𝓞 E)} := Ideal.mul_le_left.trans Ideal.mul_le_right
  have h_le_hyp_300 : core_arithmetic_eq_lem_15772 ≤ m.map (algebraMap (𝓞 K) (𝓞 E)) := Ideal.mul_le_right
  have h_step_hyp_18938 : ∀ (P : Ideal (𝓞 E)) (p : Ideal (𝓞 K)), P.IsMaximal → p.IsMaximal →
      P.under (𝓞 K) = p → (Q : 𝓞 K) ∉ p → IsCoprime p m → ¬ IsInfPlaceIdealIdealExistsPred E L' P →
      IsCoprime P core_arithmetic_eq_lem_15772 := by
    intro P p hP hp hPp hpQ matrix_linear_eq_lem_7668 h_prod_le_hyp_18
    refine IsCoprime.mul_right (IsCoprime.mul_right ?_ ?_) ?_
    · exact coprime_prop_of_ideal_lem_2 P _ hP (fun h => h_prod_le_hyp_18 ((h_step_hyp_15160 P hP).mp h))
    · refine coprime_prop_of_ideal_lem_2 P _ hP (fun h => hpQ ?_)
      rw [← hPp]
      show algebraMap (𝓞 K) (𝓞 E) (Q : 𝓞 K) ∈ P
      rw [map_natCast]
      exact h (Ideal.mem_span_singleton_self _)
    · refine coprime_prop_of_ideal_lem_2 P _ hP (fun h => ?_)
      have hle : m ≤ p := by rw [← hPp]; exact Ideal.map_le_iff_le_comap.mp h
      rw [Ideal.isCoprime_iff_sup_eq, sup_eq_left.mpr hle] at matrix_linear_eq_lem_7668
      exact hp.ne_top matrix_linear_eq_lem_7668
  have h_card_eq_hyp_30 : IsCoprime X core_arithmetic_eq_lem_15772 := h_step_hyp_18938 X x h_step_hyp_21214 hx h_det_hyp_82 hxQ hxm h_step_hyp_62182
  have h_exists_hyp_348 : IsCoprime Y core_arithmetic_eq_lem_15772 := h_step_hyp_18938 Y y h_step_hyp_52188 hy h_mem_hyp_1758 h_step_hyp_55972 h_step_hyp_56996 h_step_hyp_59806
  have h_step_hyp_10960 : convexMeasureDef_12 E L' X = convexMeasureDef_12 E L' Y ^ c :=
    AlgEquiv.restrictScalars_injective K (by rw [h_fin_place_prod_eq_hyp_2, h_step_hyp_57730, h_finite_hyp_36, hxy])
  have h_step_hyp_32972 : convexMeasureDef_12 E L' Y ^ orderOf (convexMeasureDef_12 K L' y) = 1 :=
    AlgEquiv.restrictScalars_injective K (by rw [h_step_hyp_57730, h_finite_hyp_36, pow_orderOf_eq_one]; rfl)
  have h_step_hyp_36936 : ∀ n : ℕ, idealIdealDef_26 E L' h_step_hyp_27436 (Y ^ n) = ((h_step_hyp_27436 (convexMeasureDef_12 E L' Y ^ n) : ℂˣ) : ℂ) := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero, map_one, Units.val_one, Ideal.one_eq_top, ideal_ne_lem_40]
    | succ n ih =>
      rw [pow_succ, artin_galois_eq_of_ideal_lem_72 h_step_hyp_27436 (artin_galois_ne_of_ideal_lem_6 _ _ h_mem_hyp_2608) h_mem_hyp_2608, ih,
        artin_galois_eq_of_ideal_lem_70 h_step_hyp_27436 h_step_hyp_52188 h_mem_hyp_2608, pow_succ, map_mul, Units.val_mul]
  have hr : 0 < orderOf (convexMeasureDef_12 K L' y) := orderOf_pos _
  have h_step_hyp_41694 : c + c * (orderOf (convexMeasureDef_12 K L' y) - 1) = orderOf (convexMeasureDef_12 K L' y) * c := by
    obtain ⟨s, hs⟩ : ∃ s, orderOf (convexMeasureDef_12 K L' y) = s + 1 := ⟨orderOf (convexMeasureDef_12 K L' y) - 1, by omega⟩
    rw [hs, Nat.add_sub_cancel]
    ring
  have h_eq_hyp_322 : ∀ I : Ideal (𝓞 E), I ≠ ⊥ → IsCoprime I core_arithmetic_eq_lem_15772 →
      idealIdealDef_26 E L' h_step_hyp_27436 I = ((h_step_hyp_27436 (convexMeasureDef_12 E L' Y ^ c) : ℂˣ) : ℂ) →
      IsIdealCoprimeIdealExistsPred E L' core_arithmetic_eq_lem_15772 (I * Y ^ (c * (orderOf (convexMeasureDef_12 K L' y) - 1))) ⊤ := by
    intro I hI hIc h_step_hyp_60672
    refine (det_exists_lem_30 core_arithmetic_eq_lem_15772 h_ne_hyp_310 h_le_hyp_13122 h_ideal_le_hyp_18 _ (artin_galois_ne_of_ideal_lem_4 _ _ hI (artin_galois_ne_of_ideal_lem_6 _ _ h_mem_hyp_2608))
      (IsCoprime.mul_left hIc (IsCoprime.pow_left h_exists_hyp_348))).mp ?_
    rw [artin_galois_eq_of_ideal_lem_72 h_step_hyp_27436 hI (artin_galois_ne_of_ideal_lem_6 _ _ h_mem_hyp_2608), h_step_hyp_60672, h_step_hyp_36936, ← Units.val_mul, ← map_mul,
      ← pow_add, h_step_hyp_41694, pow_mul, h_step_hyp_32972, one_pow, map_one, Units.val_one]
  have hN1 := h_eq_hyp_322 X h_step_hyp_61424 h_card_eq_hyp_30 (by rw [artin_galois_eq_of_ideal_lem_70 h_step_hyp_27436 h_step_hyp_21214 h_step_hyp_61424, h_step_hyp_10960])
  have hN2 := h_eq_hyp_322 (Y ^ c) (artin_galois_ne_of_ideal_lem_6 _ _ h_mem_hyp_2608) (IsCoprime.pow_left h_exists_hyp_348) (h_step_hyp_36936 c)
  have hXY : IsIdealCoprimeIdealExistsPred E L' core_arithmetic_eq_lem_15772 X (Y ^ c) :=
    WittSubspaceNs4.artin_galois_prop_of_ideal_lem_24 (artin_galois_ne_of_ideal_lem_6 _ _ h_mem_hyp_2608)
      (WittSubspaceNs4.artin_galois_prop_of_ideal_lem_12 hN1 (WittSubspaceNs4.artin_galois_eq_of_ideal_lem_36 hN2))
  have hfin := artin_galois_prop_of_inf_place_galois_lem (K := K) (E := E) (L := L) (L' := L')
    (artin_galois_prop_of_inf_place_lem_6 h_le_hyp_5894 hζ) m h_le_hyp_300 hXY
  rwa [map_pow, h_le_hyp_13642, h_step_hyp_32994] at hfin

end

end ArtinGaloisNs1706

end Deduction
