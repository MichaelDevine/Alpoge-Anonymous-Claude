module
public import Proofs.CombinatoricsGraph.RelativeFormPolynomialRingsEq
public import Proofs.ArtinGalois.RelativeFormCoreArithmetic2590

@[expose] public section

noncomputable section
open Arithmetic2.AbelianHeights.RelativeForm Arithmetic2.AbelianHeights.Dual Arithmetic2.AbelianHeights.CoreArithmeticNs2408 Arithmetic2.AbelianHeights.Neron NumberField IntermediateField
  Polynomial
open scoped NNReal ENNReal
namespace Arithmetic2.AbelianHeights.RelativeForm
open ArtinGaloisNs74

def IsCardNeZeroPred6 : Prop := IsArtinGaloisPropPred16 fun K _ _ L _ _ ι _ _ _ δ n g _ φ x s t => ∀ (m₀ r : ℕ) (θ θ' : Fin r → ArtinGaloisStruct462),
  m₀ ≠ 0 → CombinatoricsGraphNs124 K L m₀ θ θ' → ∀ c ∈ smoothMultipliers K (𝓞 K) (sum_eq_lem_32 K φ x),
    s.v ((m₀ * n ^ (Fintype.card ι * δ + 6)) ^ g * c) * t ≤ 1

theorem artin_galois_prop_lem_2786 : CoreArithmeticStruct526 → IsArtinGaloisExistsPred558 → PolynomialRingsNs1502 → IsArtinGaloisIffPred14 → IsArtinGaloisLePred12 →
    IsArtinGaloisExistsPred452 → SchemesCurvesNs258 → IsSumExistsPred56 → IsMvpolyPolySumNeZeroPred2 → IsArtinGaloisExistsPred318 → Tangent2 → IsCardNeZeroPred6 := by
  intro hK h_eq_hyp_2758 h_step_hyp_12012 h_step_hyp_41416 h_step_hyp_40508 hSI h_subset_hyp_122 h_step_hyp_34482 h_eq_hyp_1778 h_step_hyp_56518 h_step_hyp_8726 _ K _ A L _ W ι _ _ G δ n 𝒞 g φ x F _ _
    ψ s hψ hx hφ m₀ _ _ _ hm₀ hd c hc
  obtain ⟨u₀, l, Φ, h_zmod_eq_hyp_14⟩ := 𝒞.equations
  have hn : n ≠ 0 := 𝒞.ne
  obtain ⟨L', _, J', _, θ, θ', h_mem_hyp_3192, hroots, hdiag⟩ := hd.InjMvpolyPolyStruct hn fun i => (h_zmod_eq_hyp_14 i).1
  obtain ⟨⟨w, T, hT⟩, h_ideal_mem_hyp_34⟩ := h_eq_hyp_2758 s (Fin G × J')
  obtain ⟨h_step_hyp_55566, hwc, hint, h_step_hyp_63250⟩ := h_ideal_mem_hyp_34 w T hT
  have core_arithmetic_le_lem_1142 : (n : ArtinGaloisStruct462) ≠ 0 := Nat.cast_ne_zero.2 hn
  set u : Fin G → ℂ := fun i => (u₀ i : ℂ) + (n : ℂ) ^ 2 * ∑ j, θ j • T (i, j) with hu
  have h_step_hyp_10576 : AlgebraicIndependent ArtinGaloisStruct462 fun i : Fin G =>
      ∑ j, algebraMap ArtinGaloisStruct462 ℂ (θ j) * T (i, j) := by
    have h := hdiag.artin_galois_prop_lem_8 (fun _ : Unit => 1) h_step_hyp_55566 (fun _ _ _ => rfl) fun r r' _ => rfl
    exact h.comp (fun i : Fin G => ((), i)) (fun i i' hii => by simpa using hii)
  have h_step_hyp_794 : AlgebraicIndependent ArtinGaloisStruct462 u := by
    have h := artin_galois_eq_lem_8624 h_step_hyp_10576 (fun i => (u₀ i : ArtinGaloisStruct462)) (pow_ne_zero 2 core_arithmetic_le_lem_1142)
    convert h using 1
    funext i
    simp [u, Algebra.smul_def]
  obtain ⟨b, χ, polynomial_rings_eq_lem_496, hbu, hχ⟩ := (h_step_hyp_56518 K A L W ι G δ n 𝒞).2 u h_step_hyp_794
  set y : ι → ℂ := fun i => MvPolynomial.aeval u (l i) * artin_galois_eq_lem_56 𝒞.p 𝒞.f b i with hy
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ i, (Φ i).eval₂ (MvPolynomial.aeval u).toRingHom (y i) = 0 := by
    intro i
    have h := (h_zmod_eq_hyp_14 i).2 b polynomial_rings_eq_lem_496
    rw [hbu] at h
    exact h
  have h_eq_hyp_2588 := fun i => h_eq_hyp_1778 L L' G δ n u₀ (l i) (Φ i) J' θ s w T u (y i) (h_zmod_eq_hyp_14 i).1 hn h_mem_hyp_3192
    (hroots i)
    (fun j => (hdiag.matrix_linear_mem_lem_64 j).2.1) hT (fun i => rfl) (witt_subspace_prop_of_mvpoly_poly_lem_138 i)
  have h_step_hyp_48554 : s.v (n : ArtinGaloisStruct462) ≠ 0 := (Valuation.ne_zero_iff _).2 core_arithmetic_le_lem_1142
  have hlu : ∀ i, MvPolynomial.aeval u (l i) ≠ 0 := by
    intro i h
    have h1 := (h_eq_hyp_2588 i).1
    rw [h, map_zero] at h1
    exact h_step_hyp_48554 (le_antisymm h1 zero_le)
  have h_eq_hyp_4880 : ∀ i, s.v n * w (artin_galois_eq_lem_56 𝒞.p 𝒞.f b i) ≤ 1 := by
    intro i
    calc s.v n * w (artin_galois_eq_lem_56 𝒞.p 𝒞.f b i)
          ≤ w (MvPolynomial.aeval u (l i)) * w (artin_galois_eq_lem_56 𝒞.p 𝒞.f b i) := by
          gcongr; exact (h_eq_hyp_2588 i).1
      _ = w (y i) := (map_mul w _ _).symm
      _ ≤ 1 := (h_eq_hyp_2588 i).2.1
  set m : ℕ := m₀ * n ^ (Fintype.card ι * δ) with hm
  have hm0 : (m : ArtinGaloisStruct462) ≠ 0 :=
    Nat.cast_ne_zero.2 (mul_ne_zero hm₀ (pow_ne_zero _ hn))
  have h_step_hyp_46002 : s.v (m : ArtinGaloisStruct462) ≠ 0 := (Valuation.ne_zero_iff _).2 hm0
  set β : ℝ≥0 := (s.v (m : ArtinGaloisStruct462) * s.v (n : ArtinGaloisStruct462) ^ 2)⁻¹ with hβ
  choose E hE using fun k : Fin G => artin_galois_eq_lem_6786 h_step_hyp_12012 h_step_hyp_55566
    (fun a : Fin G × J' => if a.1 = k then algebraMap ArtinGaloisStruct462 ℂ (θ' a.2 / (n : ArtinGaloisStruct462) ^ 2) else 0)
  have h_step_hyp_57612 : ∀ k i, E k (u i) = if k = i then 1 else 0 := by
    intro k i
    have h1 : u i = algebraMap ArtinGaloisStruct462 ℂ (u₀ i : ArtinGaloisStruct462) + ((n : ArtinGaloisStruct462) ^ 2) • ∑ j, θ j • T (i, j) := by
      simp [u, Algebra.smul_def]
    rw [h1, map_add, Derivation.map_algebraMap, zero_add, Derivation.map_smul, map_sum]
    simp only [Derivation.map_smul, hE]
    by_cases hki : k = i
    · subst hki
      simp only [ite_true, Algebra.smul_def, ← map_mul, ← map_sum]
      rw [← map_one (algebraMap ArtinGaloisStruct462 ℂ)]
      congr 1
      rw [← hdiag.one, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp
    · simp [Ne.symm hki, hki]
  have h_step_hyp_26100 : ∀ k a, w (E k (T a)) ≤ β := by
    intro k a
    rw [hE]
    split_ifs
    · rw [hwc, map_div₀, map_pow, hβ, div_eq_mul_inv, mul_inv]
      gcongr
      have h1 : s.v ((m : ArtinGaloisStruct462) * θ' a.2) ≤ 1 := hint _ (hdiag.matrix_linear_mem_lem_64 a.2).2.2
      rw [map_mul] at h1
      exact (NNReal.le_inv_iff_mul_le h_step_hyp_46002).2 (by rwa [mul_comm])
    · simp
  set E₀ : Subfield ℂ := Subfield.closure (Set.range (ArtinGaloisStruct12 K) ∪ Set.range T) with h_step_hyp_40588
  have h_ne_zero_hyp_1558 : ∀ a, T a ∈ E₀ := fun a => Subfield.subset_closure (Or.inr ⟨a, rfl⟩)
  have h_mem_hyp_370 : ∀ c, ArtinGaloisStruct12 K c ∈ E₀ := fun c => Subfield.subset_closure (Or.inl ⟨c, rfl⟩)
  have h_step_hyp_23560 : Countable E₀ := by
    have := artin_galois_eq_lem_8822 K
    exact card_ne_zero_lem_26 ((Set.countable_range _).union (Set.countable_range _))
  have h_step_hyp_4510 : ∀ i, u i ∈ adjoin ArtinGaloisStruct462 (Set.range T) := fun i =>
    add_mem (_root_.intCast_mem _ _) (mul_mem (pow_mem (_root_.natCast_mem _ _) _)
      (sum_mem fun j _ =>
        IntermediateField.smul_mem _ (subset_adjoin _ _ (Set.mem_range_self (i, j)))))
  have h_step_hyp_47550 : ∀ i, IsMvpolyPolyExistsPred264 u (y i) := fun i => artin_galois_prop_of_mvpoly_poly_lem_12 (h_zmod_eq_hyp_14 i).1.monic (witt_subspace_prop_of_mvpoly_poly_lem_138 i)
  obtain ⟨Z, h_step_hyp_58618, h_step_hyp_50910⟩ := core_arithmetic_mem_lem_502 L'
  obtain ⟨N, M, I, h_le_hyp_8370, h_eq_zero_hyp_34, hIN, h_step_hyp_51080, hMI, h_step_hyp_23876⟩ := h_step_hyp_41416 w E₀ (Finset.univ.image y ∪ Z) h_step_hyp_23560 (by
    intro z hz
    rcases Finset.mem_union.1 hz with hz | hz
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
      exact artin_galois_prop_lem_2130 h_ne_zero_hyp_1558 (artin_galois_prop_lem_2326 h_step_hyp_4510 (h_step_hyp_47550 i))
    · obtain ⟨q, rfl⟩ := h_step_hyp_58618 z hz
      exact artin_galois_prop_lem_2130 h_ne_zero_hyp_1558 (artin_galois_mem_lem_1210 (IntermediateField.algebraMap_mem _ q)))
  have hIM : ∀ σ ∈ I, ∀ z ∈ M, σ z = z := fun σ hσ z hz => (hMI z).1 hz σ hσ
  have h_subset_hyp_46 : ∀ σ ∈ I, ∀ a, σ (T a) = T a := fun σ hσ a => hIM σ hσ _ (h_step_hyp_51080 (h_ne_zero_hyp_1558 a))
  have hIK : ∀ σ ∈ I, ∀ c, σ (ArtinGaloisStruct12 K c) = ArtinGaloisStruct12 K c := fun σ hσ c => hIM σ hσ _ (h_step_hyp_51080 (h_mem_hyp_370 c))
  have h_step_hyp_37866 : ∀ σ ∈ I, ∀ i,
      σ (u i) = (u₀ i : ℂ) + (n : ℂ) ^ 2 * ∑ j, σ (algebraMap ArtinGaloisStruct462 ℂ (θ j)) * T (i, j) := by
    intro σ hσ i
    simp [u, map_add, map_mul, map_sum, Algebra.smul_def, h_subset_hyp_46 σ hσ]
  have h_step_hyp_3988 : ∀ ρ : ℂ ≃+* ℂ, ConvexMeasureFixedNs ρ L' → ConvexMeasureFixedNs ρ L := fun ρ h c => h ⟨c, h_mem_hyp_3192 c.2⟩
  have h_step_hyp_48848 : ∀ ρ ∈ I, ConvexMeasureFixedNs ρ L' → ∀ i, ρ (u i) = u i := by
    intro ρ hρ h_step_hyp_37446 i
    rw [h_step_hyp_37866 ρ hρ i]
    simp only [u, Algebra.smul_def]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show algebraMap ArtinGaloisStruct462 ℂ (θ j) = ArtinGaloisStruct12 L' ⟨θ j, (hdiag.matrix_linear_mem_lem_64 j).1⟩ from rfl, h_step_hyp_37446]
  have hPL := hK.core_arithmetic_eq_lem_4442 K ℂ A (ArtinGaloisStruct12 K)
  have h_eq_hyp_2148 : χ.comp (algebraMap K A.SchemesCurvesStruct8) = ArtinGaloisStruct12 K := (hPL.2.1 _ _ hχ).1
  have h_mem_hyp_4362 : ∀ ρ ∈ I, ConvexMeasureFixedNs ρ L' → (ρ : ℂ →+* ℂ).comp χ = χ := by
    intro ρ hρ h_step_hyp_37446
    have h_step_hyp_59334 : ∀ i, ρ (y i) = y i := fun i => (h_eq_hyp_2588 i).2.2 N ρ
      (h_eq_zero_hyp_34 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
      (h_step_hyp_50910 N fun z hz => h_eq_zero_hyp_34 _ (Finset.mem_union_right _ hz)) h_step_hyp_37446 (h_step_hyp_48848 ρ hρ h_step_hyp_37446) (hIN ρ hρ)
    have h_eq_hyp_2206 : ∀ i, ρ (artin_galois_eq_lem_56 𝒞.p 𝒞.f b i) = artin_galois_eq_lem_56 𝒞.p 𝒞.f b i := by
      intro i
      have h1 : artin_galois_eq_lem_56 𝒞.p 𝒞.f b i = y i / MvPolynomial.aeval u (l i) := by
        rw [eq_div_iff (hlu i)]
        simp only [y]
        ring
      rw [h1, map_div₀, h_step_hyp_59334 i, mvpoly_poly_eq_lem_2018 (h_step_hyp_3988 ρ h_step_hyp_37446) (h_step_hyp_48848 ρ hρ h_step_hyp_37446) (h_zmod_eq_hyp_14 i).1.matrix_linear_mem_lem_64.1]
    have hsend : IsArtinGaloisExistsPred326 𝒞.p ρ b b := by
      refine ⟨ρ (𝒞.p b (𝒞.f none)) / 𝒞.p b (𝒞.f none), funext fun i => ?_⟩
      have h2 : 𝒞.p b i = artin_galois_eq_lem_56 𝒞.p 𝒞.f b i * 𝒞.p b (𝒞.f none) := by
        simp [artin_galois_eq_lem_56, div_mul_cancel₀ _ polynomial_rings_eq_lem_496]
      rw [Pi.smul_apply, smul_eq_mul, h2, map_mul, h_eq_hyp_2206 i]
      field_simp
    obtain ⟨h, hh⟩ := 𝒞.prop_fld_108 ρ (h_step_hyp_3988 ρ h_step_hyp_37446) b b hsend
    have h3 := (hPL.2.2.2 ℂ (ρ : ℂ →+* ℂ) (ArtinGaloisStruct12 K) h).2 _ _ hχ
    rw [hh] at h3
    exact (hPL.2.1 _ _ hχ).2 _ h3
  have h_step_hyp_12396 : ∀ i, IsMvpolyPolyExistsPred264 u (artin_galois_eq_lem_56 𝒞.p 𝒞.f b i) := by
    intro i
    have hl : IsMvpolyPolyExistsPred264 u (MvPolynomial.aeval u (l i)) := artin_galois_mem_lem_1210
      (IntermediateField.algebra_adjoin_le_adjoin ArtinGaloisStruct462 _ (by
        rw [← MvPolynomial.aeval_range]; exact ⟨l i, rfl⟩))
    have h1 : artin_galois_eq_lem_56 𝒞.p 𝒞.f b i = y i / MvPolynomial.aeval u (l i) := by
      rw [eq_div_iff (hlu i)]
      simp only [y]
      ring
    rw [h1]
    refine artin_galois_mem_lem_594 (S := {y i, MvPolynomial.aeval u (l i)}) ?_ _
      (div_mem (Subfield.subset_closure (by simp)) (Subfield.subset_closure (by simp)))
    rintro z (rfl | rfl)
    exacts [h_step_hyp_47550 i, hl]
  have h_step_hyp_25138 : ∀ z, IsMvpolyPolyExistsPred264 u (χ z) := by
    have hBc : Countable (Subfield.closure (Set.range (ArtinGaloisStruct12 L) ∪
        Set.range fun a : ι × ι => 𝒞.p b a.1 / 𝒞.p b a.2)) := by
      have := artin_galois_eq_lem_8822 L
      exact card_ne_zero_lem_26 ((Set.countable_range _).union (Set.countable_range _))
    have h_eq_hyp_354 := (h_step_hyp_56518 K A L W ι G δ n 𝒞).1 _ hBc (fun c => Subfield.subset_closure (Or.inl ⟨c, rfl⟩))
      |>.1 b χ hχ (fun i j => Subfield.subset_closure (Or.inr ⟨(i, j), rfl⟩))
    intro z
    refine artin_galois_mem_lem_594 ?_ _ (h_eq_hyp_354 z)
    rintro z (⟨c, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
    · exact artin_galois_mem_lem_1210 (IntermediateField.algebraMap_mem _ _)
    · have h1 : 𝒞.p b i / 𝒞.p b j = artin_galois_eq_lem_56 𝒞.p 𝒞.f b i / artin_galois_eq_lem_56 𝒞.p 𝒞.f b j := by
        simp only [artin_galois_eq_lem_56]
        rw [div_div_div_cancel_right₀ polynomial_rings_eq_lem_496]
      simp only
      rw [h1]
      refine artin_galois_mem_lem_594 (S := {artin_galois_eq_lem_56 𝒞.p 𝒞.f b i, artin_galois_eq_lem_56 𝒞.p 𝒞.f b j}) ?_ _
        (div_mem (Subfield.subset_closure (by simp)) (Subfield.subset_closure (by simp)))
      rintro z (rfl | rfl)
      exacts [h_step_hyp_12396 i, h_step_hyp_12396 j]
  obtain ⟨R, _, τ, hτ1, h_step_hyp_33114, h_inj_hyp_208, h_step_hyp_40002⟩ := artin_galois_prop_lem_1718 I L'
  set t : Option R → Fin G → ℂ := fun r i => ∑ j, τ r (algebraMap ArtinGaloisStruct462 ℂ (θ j)) * T (i, j) with ht
  have h_step_hyp_59332 : AlgebraicIndependent ArtinGaloisStruct462 (Function.uncurry t) :=
    hdiag.artin_galois_prop_lem_8 τ h_step_hyp_55566 (fun r r' => hIK _ (mul_mem (inv_mem (h_step_hyp_33114 r')) (h_step_hyp_33114 r))) h_inj_hyp_208
  set h_step_hyp_24602 : Option R → A.SchemesCurvesStruct8 →+* ℂ := fun r => (τ r : ℂ →+* ℂ).comp χ with h_step_hyp_45468
  have h_step_hyp_25152 : ∀ r, (h_step_hyp_24602 r).comp (algebraMap K A.SchemesCurvesStruct8) = ArtinGaloisStruct12 K := by
    intro r
    rw [h_step_hyp_45468, RingHom.comp_assoc, h_eq_hyp_2148]
    ext c
    exact hIK _ (h_step_hyp_33114 r) c
  choose P hP using fun r => (hPL.1 (h_step_hyp_24602 r) (h_step_hyp_25152 r)).exists
  have h_step_hyp_62306 : ∀ r z, IsMvpolyPolyExistsPred264 (t r) (h_step_hyp_24602 r z) := by
    intro r z
    refine artin_galois_prop_lem_2326 (fun i => ?_) (artin_galois_eq_lem_904 (τ r) (h_step_hyp_25138 z))
    rw [h_step_hyp_37866 _ (h_step_hyp_33114 r) i]
    exact add_mem (_root_.intCast_mem _ _) (mul_mem (pow_mem (_root_.natCast_mem _ _) _)
      (subset_adjoin _ _ (Set.mem_range_self i)))
  obtain ⟨ζ, hζ, zmodDef_48⟩ := h_step_hyp_34482 K A g φ x R (Fin G) t P h_step_hyp_24602 hx hφ h_step_hyp_59332 (fun r => ⟨hP r, h_step_hyp_62306 r⟩)
  have h_mem_hyp_4238 : ∀ σ ∈ I, ∀ z, σ (ζ z) = ζ z := by
    intro σ hσ z
    obtain ⟨π, hπ⟩ := h_step_hyp_40002 σ hσ
    have h_eq_hyp_7896 : (σ : ℂ →+* ℂ).comp (ArtinGaloisStruct12 K) = ArtinGaloisStruct12 K := RingHom.ext (hIK σ hσ)
    have h_step_hyp_23300 : ∀ r, A.schemesCurvesDef_530 (σ : ℂ →+* ℂ) h_eq_hyp_7896 (P r) = P (π r) := by
      intro r
      have h_mem_hyp_3626 : (τ (π r))⁻¹ * (σ * τ r) ∈ I := mul_mem (inv_mem (h_step_hyp_33114 _)) (mul_mem hσ (h_step_hyp_33114 r))
      have h_eq_hyp_1006 := h_mem_hyp_4362 _ h_mem_hyp_3626 (hπ r)
      have h1 := (hPL.2.2.2 ℂ (σ : ℂ →+* ℂ) (ArtinGaloisStruct12 K) h_eq_hyp_7896).2 _ _ (hP r)
      have h2 : (σ : ℂ →+* ℂ).comp (h_step_hyp_24602 r) = h_step_hyp_24602 (π r) := by
        ext y
        have h4 := congrArg (fun f => τ (π r) (f y)) h_eq_hyp_1006
        change σ (τ r (χ y)) = τ (π r) (χ y)
        rw [← h4]
        change σ (τ r (χ y)) = τ (π r) ((τ (π r)).symm (σ (τ r (χ y))))
        rw [RingEquiv.apply_symm_apply]
      rw [h2] at h1
      exact (hPL.1 _ (h_step_hyp_25152 (π r))).unique h1 (hP (π r))
    have hsum : A.schemesCurvesDef_530 (σ : ℂ →+* ℂ) h_eq_hyp_7896 (∑ r, P r) = ∑ r, P r := by
      rw [map_sum]
      simp_rw [h_step_hyp_23300]
      exact Equiv.sum_comp π P
    have h3 := (hPL.2.2.2 ℂ (σ : ℂ →+* ℂ) (ArtinGaloisStruct12 K) h_eq_hyp_7896).2 _ _ hζ
    rw [hsum] at h3
    exact congrArg (fun f => f z) ((hPL.2.1 _ _ hζ).2 _ h3)
  have h_step_hyp_35400 : ∀ k (r : R) i, E k (t (some r) i) = 0 := by
    intro k r i
    have submodule_le_lem_172 : ¬ ConvexMeasureFixedNs (τ (some r)) L' := by
      intro h
      have h' := h_inj_hyp_208 (some r) none (by rw [hτ1, inv_one, one_mul]; exact h)
      exact Option.some_ne_none r h'
    have h_abs_hyp_36 : ∀ j, E k (τ (some r) (algebraMap ArtinGaloisStruct462 ℂ (θ j)) * T (i, j)) =
        τ (some r) (algebraMap ArtinGaloisStruct462 ℂ (θ j)) * E k (T (i, j)) := by
      intro j
      obtain ⟨q, hq⟩ := artin_galois_eq_lem_60 (τ (some r)) (θ j)
      rw [hq, ← Algebra.smul_def, Derivation.map_smul, Algebra.smul_def]
    simp only [t, map_sum, h_abs_hyp_36, hE]
    by_cases hik : i = k
    · subst hik
      simp only [ite_true]
      calc ∑ j, τ (some r) (algebraMap ArtinGaloisStruct462 ℂ (θ j)) * algebraMap ArtinGaloisStruct462 ℂ (θ' j / (n : ArtinGaloisStruct462) ^ 2)
          = (∑ j, τ (some r) (algebraMap ArtinGaloisStruct462 ℂ (θ j)) * algebraMap ArtinGaloisStruct462 ℂ (θ' j)) *
              algebraMap ArtinGaloisStruct462 ℂ ((n : ArtinGaloisStruct462) ^ 2)⁻¹ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [div_eq_mul_inv, map_mul, mul_assoc]
        _ = 0 := by rw [hdiag.zero _ (hIK _ (h_step_hyp_33114 _)) submodule_le_lem_172, zero_mul]
    · simp [hik]
  have h_step_hyp_55724 : ∀ z, ζ z ∈ M := fun z => (hMI _).2 fun σ hσ => h_mem_hyp_4238 σ hσ z
  have h_mem_hyp_1702 : ζ.comp (algebraMap K A.SchemesCurvesStruct8) = ArtinGaloisStruct12 K := (hPL.2.1 _ _ hζ).1
  obtain ⟨O, hO, h_step_hyp_27448⟩ :=
    hSI K (Fin G × J') s w T E₀ M hT rfl h_step_hyp_51080 h_step_hyp_23876 A.SchemesCurvesStruct8 g x ζ hx h_mem_hyp_1702 h_step_hyp_55724
  have hreg := hc O hO (fun r => O.algebraMap_mem r)
  have h_eq_hyp_5752 := fun k => h_step_hyp_40508 K (Fin G × J') s w T E₀ M hT rfl h_step_hyp_51080 h_step_hyp_23876 (E k) β (h_step_hyp_26100 k)
  have h_step_hyp_23344 : h_step_hyp_24602 none = χ := by
    rw [h_step_hyp_45468]
    simp only [hτ1]
    rfl
  have hbound : ∀ I' : Fin g → Fin G, s.v (c : ArtinGaloisStruct462) * w (value_2 φ x χ (E ∘ I')) ≤ β ^ g := by
    intro I'
    have h_step_hyp_14332 : ∀ k (c' : K), (E ∘ I') k (ζ (algebraMap K A.SchemesCurvesStruct8 c')) = 0 := by
      intro k c'
      rw [← RingHom.comp_apply, h_mem_hyp_1702]
      exact Derivation.map_algebraMap _ _
    have h1 :=
      ((h_subset_hyp_122 K A.SchemesCurvesStruct8 g (algebraMap K A.SchemesCurvesStruct8 c * φ) x ζ (E ∘ I') w β).1 h_step_hyp_14332).2
      (O : Set A.SchemesCurvesStruct8) (fun z hz => ⟨h_step_hyp_27448 z hz, fun k => h_eq_hyp_5752 (I' k) _ (h_step_hyp_55724 z) (h_step_hyp_27448 z hz)⟩)
      (by simpa only [sum_eq_lem_32, mul_smul] using hreg)
    have h2 : value_2 (algebraMap K A.SchemesCurvesStruct8 c * φ) x ζ (E ∘ I') =
        ArtinGaloisStruct12 K c * value_2 φ x ζ (E ∘ I') := by
      simp only [value_2, map_mul, mul_assoc]
      rw [← RingHom.comp_apply ζ, h_mem_hyp_1702]
    rw [h2, map_mul, show w (ArtinGaloisStruct12 K c) = s.v (c : ArtinGaloisStruct462) from hwc _] at h1
    rcases zmodDef_48 (E ∘ I') (fun k r i => h_step_hyp_35400 _ r i) with h | h <;> rw [h_step_hyp_23344] at h
    · rwa [h] at h1
    · rwa [h, Valuation.map_neg] at h1
  have h_step_hyp_43010 := h_step_hyp_8726 K A L W ι G δ n 𝒞 g φ x F ψ s hψ hx hφ w b χ E polynomial_rings_eq_lem_496 (by rw [hbu]; exact h_step_hyp_794) hχ
    hwc
    (fun z hz => h_step_hyp_63250 z (artin_galois_prop_lem_2326 h_step_hyp_4510 (by rw [hbu] at hz; exact hz))) h_eq_hyp_4880
    (fun i j => by rw [hbu]; exact h_step_hyp_57612 i j)
  set V : ℝ≥0 := Finset.univ.sup fun I' : Fin g → Fin G => w (value_2 φ x χ (E ∘ I')) with hV
  have h_mem_hyp_452 : s.v (c : ArtinGaloisStruct462) * V ≤ β ^ g := by
    by_cases hc0 : s.v (c : ArtinGaloisStruct462) = 0
    · simp [hc0]
    · rw [mul_comm, ← le_div_iff₀ (pos_iff_ne_zero.2 hc0)]
      exact Finset.sup_le fun I' _ =>
        (le_div_iff₀ (pos_iff_ne_zero.2 hc0)).2 (by rw [mul_comm]; exact hbound I')
  have key : s.v (m : ArtinGaloisStruct462) ^ g * s.v (n : ArtinGaloisStruct462) ^ (2 * g) * (s.v (c : ArtinGaloisStruct462) * V) ≤ 1 := by
    calc _ ≤ s.v (m : ArtinGaloisStruct462) ^ g * s.v (n : ArtinGaloisStruct462) ^ (2 * g) * β ^ g := by gcongr
      _ = 1 := by
        rw [hβ, inv_pow, pow_mul, ← mul_pow,
          mul_inv_cancel₀ (pow_ne_zero _ (mul_ne_zero h_step_hyp_46002 (pow_ne_zero _    h_step_hyp_48554)))]
  have hsplit :
      s.v (((m₀ : ArtinGaloisStruct462) * (n : ArtinGaloisStruct462) ^ (Fintype.card ι * δ + 6)) ^ g * (c : ArtinGaloisStruct462)) =
        (s.v (m : ArtinGaloisStruct462) ^ g * s.v (n : ArtinGaloisStruct462) ^ (2 * g) * s.v (c : ArtinGaloisStruct462)) *
          s.v (n : ArtinGaloisStruct462) ^ (4 * g) := by
    simp only [hm, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow]
    ring
  rw [hsplit, ENNReal.coe_mul, mul_assoc, ENNReal.coe_pow]
  calc _ ≤ ((s.v (m : ArtinGaloisStruct462) ^ g * s.v (n : ArtinGaloisStruct462) ^ (2 * g) * s.v (c : ArtinGaloisStruct462) : ℝ≥0) : ℝ≥0∞) * V := by
        gcongr
    _ ≤ 1 := by
        rw [← ENNReal.coe_mul, ENNReal.coe_le_one_iff]
        calc _ = s.v (m : ArtinGaloisStruct462) ^ g * s.v (n : ArtinGaloisStruct462) ^ (2 * g) * (s.v (c : ArtinGaloisStruct462) * V) := by ring
          _ ≤ 1 := key

open Module in
theorem CombinatoricsGraphNs30.discr_finrank_log_prop_lem (k : CoreArithmeticStruct526) [Algebra ArtinGaloisStruct462 ℂ] {K L : Ground} [NumberField K] [NumberField L]
    {A : AbelianVariety K} {W ι : Type} [AddCommGroup W] [Fintype ι] {G δ n : ℕ} (𝒞 : CombinatoricsGraphNs30 A L W ι G δ n)
    (h0 : A.dim ≠ 0) {m} (hm : m.Regular2) {H : ℝ} (hH : IsAbelianHeightsEqPred10 m H) :
    WittSubspaceNs884 K A m (H + A.dim * (finrank ℚ L * (Real.log |(discr L : ℝ)| / finrank ℚ L -
      Real.log |(discr K : ℝ)| / finrank ℚ K) + (Fintype.card ι * δ + 6 : ℕ) * Real.log n)) := by
  have S := core_arithmetic_prop_lem_2590
  have extend : ArtinGaloisStruct112 := S.val_fld_5216 k
  have matrix_linear_dvd_of_ideal_prime_lem : IsArtinGaloisExistsPred558 := S.val_fld_3688 k extend
  have basis : IsArtinGaloisExistsPred270 := S.val_fld_4320 k matrix_linear_dvd_of_ideal_prime_lem
  have fields : IsArtinGaloisExistsPred318 := S.val_fld_4768 k S.core_arithmetic_eq_lem_10118
  have hD : IsCardNeZeroPred6 := artin_galois_prop_lem_2786 k matrix_linear_dvd_of_ideal_prime_lem S.val_fld_500 (S.primeSpectrumDef_12 S.core_arithmetic_eq_lem_10118 (S.inertia S.decomposition))
    (S.val_fld_2354 k matrix_linear_dvd_of_ideal_prime_lem) (S.val_fld_566 k matrix_linear_dvd_of_ideal_prime_lem basis (S.val_fld_3114 k matrix_linear_dvd_of_ideal_prime_lem basis)) S.core_arithmetic_eq_lem_6184
    (S.val_fld_6366 k S.val_fld_500 S.exchange) (S.val_fld_5130 matrix_linear_dvd_of_ideal_prime_lem) fields
    (S.tangent k S.val_fld_500 S.exchange S.core_arithmetic_eq_lem_6184 fields S.val_fld_3198 (S.wittDef_108 k extend) S.val_fld_5546)
  have hx := ((k.core_arithmetic_eq_lem_14966 K A.SchemesCurvesStruct8 A.dim).1 m).1
  have : IsLocalization (⊥ : Submonoid (𝓞 K)) (𝓞 K) := IsLocalization.self bot_le
  obtain ⟨m₀, r, θ, θ', hm₀, hd, e⟩ := discr_finrank_log_exists_lem_4 𝒞.le
  obtain ⟨F, _, _, ψ, polynomial_rings_eq_lem_148, hcov, matrix_linear_mem_lem_1702⟩ := S.invariant k S.val_fld_500 S.core_arithmetic_eq_lem_6184 (S.mvpolyPolyAbsDef_88 k) K A m hm h0
  have h := S.finrankLogDef_6 k K A.SchemesCurvesStruct8 F (algebraMap K ArtinGaloisStruct462) ψ polynomial_rings_eq_lem_148 A.dim m
    ((m₀ * n ^ (Fintype.card ι * δ + 6)) ^ A.dim) H _ (pow_ne_zero _ (mul_ne_zero hm₀ (pow_ne_zero _ 𝒞.ne))) hcov
    (fun c hc s => by
      simpa [Function.comp_def] using hD K A L W ι G δ n 𝒞 A.dim (m.coeff : A.SchemesCurvesStruct8) _ F ψ s polynomial_rings_eq_lem_148 hx matrix_linear_mem_lem_1702 m₀ r θ θ'
        hm₀ hd c hc) hH le_rfl
  rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, Real.log_pow, Real.log_mul (Nat.cast_ne_zero.2 hm₀)
    (pow_ne_zero _ (Nat.cast_ne_zero.2 𝒞.ne)), Real.log_pow, e] at h
  exact ⟨h, fun 𝒩 hN => by rwa [k.core_arithmetic_eq_lem_14846 K (𝓞 K) ⊥ A 𝒩 (Or.inl hN) A.dim (MatrixLinearNs1408.finrank_eq_lem_332 k.core_arithmetic_eq_lem_16476 hx)]⟩

end Arithmetic2.AbelianHeights.RelativeForm
