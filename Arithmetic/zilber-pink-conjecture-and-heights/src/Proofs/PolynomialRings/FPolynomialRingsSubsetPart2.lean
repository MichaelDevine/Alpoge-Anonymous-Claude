import Mathlib
import Proofs.ArtinGalois.MatrixLinearNs2372Closed2
import Proofs.CoreArithmetic.CoreArithmeticNs3602CardEq462

set_option autoImplicit false

namespace MatrixLinearNs2372.F

open MvPolynomial MatrixLinearNs2372.CoreArithmeticNs3602

private theorem polynomial_rings_subset_lem_64 {A κ : Type} (θ : A → κ → ℂ) {K K' : Set ℂ} (h : K ⊆ K') :
    IsMvpolyPolyCoeffExistsPred32 θ K ⊆ IsMvpolyPolyCoeffExistsPred32 θ K' := by
  rintro f ⟨k, P, hP, hc, rfl⟩
  exact ⟨k, P, hP, fun m => h (hc m), rfl⟩

private theorem polynomial_rings_prop_lem_1004 {A : Type} {X : Set A} {𝓕 𝓕' : Set (A → ℂ)} (h : 𝓕 ⊆ 𝓕') {W : Set A}
    (hW : Closed2 X 𝓕 W) : Closed2 X 𝓕' W := by
  obtain ⟨T, hT, rfl⟩ := hW
  exact ⟨T, hT.trans h, rfl⟩

private theorem matrix_linear_subset_lem_76 {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {W : Set A}
    (h : Closed2 X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun τ hτ => hτ.1

private theorem abs_mem_lem_118 {A κ : Type} (X : Set A) (θ : A → κ → ℂ) (E : Subfield ℂ) {V : Set A}
    (hV : Closed2 X (IsMvpolyPolyCoeffExistsPred32 θ E) V) (c₀ : κ) {w : ℕ} (j : Fin w → κ) (t : Fin w → ℂ)
    (ht : ∀ i, t i ∈ E) : Closed2 X (IsMvpolyPolyCoeffExistsPred32 θ E) {τ ∈ V | ∀ i, θ τ (j i) = t i * θ τ c₀} := by
  classical
  obtain ⟨T, hT, rfl⟩ := hV
  refine ⟨T ∪ Set.range (fun i τ => eval (θ τ) (MvPolynomial.X (j i) - C (t i) * MvPolynomial.X c₀)), ?_, ?_⟩
  · rintro f (hf | ⟨i, rfl⟩)
    · exact hT hf
    · refine ⟨1, MvPolynomial.X (j i) - C (t i) * MvPolynomial.X c₀, (isHomogeneous_X ℂ _).sub (isHomogeneous_C_mul_X _ _),
        fun m => ?_, rfl⟩
      rw [coeff_sub, coeff_C_mul, coeff_X, coeff_X]
      refine E.sub_mem ?_ (E.mul_mem (ht i) ?_) <;> split_ifs
      all_goals first | exact E.one_mem | exact E.zero_mem
  · ext τ
    constructor
    · rintro ⟨⟨hX, hf⟩, hj⟩
      refine ⟨hX, ?_⟩
      rintro f (h_prime_spectrum_val_lt_hyp | ⟨i, rfl⟩)
      · exact hf f h_prime_spectrum_val_lt_hyp
      · simp [hj i]
    · rintro ⟨hX, hf⟩
      refine ⟨⟨hX, fun f h_prime_spectrum_val_lt_hyp => hf f (Or.inl h_prime_spectrum_val_lt_hyp)⟩, fun i => ?_⟩
      have h := hf _ (Or.inr ⟨i, rfl⟩)
      simpa [sub_eq_zero] using h

end MatrixLinearNs2372.F

open MatrixLinearNs2372.F MatrixLinearNs2372.CoreArithmeticNs3602 in
theorem MatrixLinearNs2372.F.polynomial_rings_eq_lem_2842 : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448 → MatrixLinearNs2372.F.IsAbsExistsPred170 → MatrixLinearNs2372.F.WittSubspaceWeightNs10 → MatrixLinearNs2372.F.CoreArithmeticNs124 → MatrixLinearNs2372.F.CoreArithmeticNs234 → MatrixLinearNs2372.F.ArtinGaloisStruct496 → MatrixLinearNs2372.F.PolynomialRingsNs1298 → MatrixLinearNs2372.F.BinaryPolynomial → MatrixLinearNs2372.F.MatrixLinearNs1854 → MatrixLinearNs2372.F.CoreArithmeticNs1156 → MatrixLinearNs2372.F.PolynomialRingsNs612 → MatrixLinearNs2372.F.ArtinGaloisNs2836 → MatrixLinearNs2372.F.ArtinGaloisStruct82 := by
  intro h_step_hyp_9818 h_step_hyp_326 hN1 _ _ h_le_hyp_3118 h_mvpoly_poly_eq_hyp_2 hP2 h_eq_hyp_1636 h_step_hyp_23492 h_step_hyp_29356 h_eq_hyp_2686 A κ _ X θ 𝒯 PolynomialRingsNs272 sp CoreArithmeticNs2664 ζ hM hSp h_eq_hyp_6460 h_step_hyp_30600 V hV
  classical
  have hN := hN1 A X (polynomial_rings_iff_lem_218 θ) (h_le_hyp_3118 A κ X θ 𝒯 hM).1
  have h_step_hyp_12682 : IsMvpolyPolySubmoduleEqZeroPred θ AlgebraicNumbers X := (hSp.sub X hSp.top).2
  obtain ⟨s, h_card_supp_le_hyp⟩ := ((h_mvpoly_poly_eq_hyp_2 A κ X θ).1 V hV.1).1
  set E₀ : Subfield ℂ := Subfield.closure ((insert ζ s : Finset ℂ) : Set ℂ) with h_step_hyp_40588
  have : Countable E₀ := card_eq_lem_462 _
  set K : Subfield ℂ := (algebraicClosure E₀ ℂ).toSubfield with h_step_hyp_26958
  have hKc : Countable K := core_arithmetic_prop_lem_3812 E₀
  have h_step_hyp_60910 : IsAlgClosed K := core_arithmetic_prop_lem_2574 E₀
  have h_mem_hyp_3408 : ∀ k ∈ K, IsAlgebraic E₀ k := fun k hk => mem_algebraicClosure_iff.1 hk
  have h_subset_hyp_26 : (E₀ : Set ℂ) ⊆ K := fun x hx =>
    mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨x, hx⟩ : E₀))
  have h_subset_hyp_28 : (Subfield.closure (s : Set ℂ) : Set ℂ) ⊆ E₀ :=
    Subfield.closure_mono (Finset.coe_subset.2 (Finset.subset_insert _ _))
  have h_mem_hyp_1702 : ζ ∈ K := h_subset_hyp_26 (Subfield.subset_closure (by simp))
  have h_step_hyp_28446 : ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ K, σ y = y) → σ ζ = ζ := fun σ h => h ζ h_mem_hyp_1702
  have hVK : Closed2 X (IsMvpolyPolyCoeffExistsPred32 θ K) V := polynomial_rings_prop_lem_1004 (polynomial_rings_subset_lem_64 θ (h_subset_hyp_28.trans h_subset_hyp_26)) h_card_supp_le_hyp
  have h_eq_hyp_8886 : (K : Set ℂ).Countable := Set.countable_coe_iff.mp hKc
  have h_eq_hyp_4188 := fun p hp => (h_eq_hyp_1636 A κ X θ 𝒯 PolynomialRingsNs272 sp CoreArithmeticNs2664 ζ hM hSp).2.1 K h_step_hyp_60910 p hp
  have h_eq_hyp_6378 := (hP2 A κ X θ 𝒯 hM).2 h_step_hyp_12682 K h_step_hyp_60910
  have h_mem_hyp_2418 : ∀ p ∈ X, p ∈ core_arithmetic_eq_lem_236 X θ K p := fun p hp => ⟨hp, fun _ _ h => h⟩
  have h_subset_hyp_150 : ∀ p ∈ V, core_arithmetic_eq_lem_236 X θ K p ⊆ V := by
    intro p hp τ hτ
    obtain ⟨T, hT, h_mem_hyp_3372⟩ := hVK
    rw [h_mem_hyp_3372] at hp ⊢
    exact ⟨hτ.1, fun f hf => hτ.2 f (hT hf) (hp.2 f hf)⟩
  have hloc : ∀ W, Optimal X (polynomial_rings_iff_lem_218 θ) PolynomialRingsNs272 V W → ∃ p ∈ W, core_arithmetic_eq_lem_236 X θ K p = W := by
    intro W hW
    obtain ⟨p, hpW, h_step_hyp_50406⟩ := (hP2 A κ X θ 𝒯 hM).1 W K hW.1 h_eq_hyp_8886
    have hpX : p ∈ X := matrix_linear_subset_lem_76 hW.1.1 hpW
    refine ⟨p, hpW, ?_⟩
    by_contra coeff_ne_zero_of_val_lem
    have hlt : W ⊂ core_arithmetic_eq_lem_236 X θ K p := lt_of_le_of_ne h_step_hyp_50406 (Ne.symm coeff_ne_zero_of_val_lem)
    have h1 := hW.2.2 _ (h_eq_hyp_6378 p hpX).1 hlt (h_subset_hyp_150 p (hW.2.1 hpW))
    have h2 := (h_eq_hyp_4188 p hpX).2 W hpW h_step_hyp_50406
    have h3 := (h_eq_hyp_4188 p hpX).2 _ (h_mem_hyp_2418 p hpX) subset_rfl
    have h4 := (hN.2.2.2.2 W hW.1).2 _ (h_eq_hyp_6378 p hpX).1 hlt
    rw [h2, h3] at h1
    omega
  choose tt h_ne_hyp_304 using (h_step_hyp_9818 K hKc).2
  let artinGaloisDef_162 : ℕ → Subfield ℂ := fun w =>
    Subfield.closure ((insert ζ s ∪ Finset.univ.image (tt w) : Finset ℂ) : Set ℂ)
  have h_le_hyp_13226 : ∀ w, E₀ ≤ artinGaloisDef_162 w := fun w =>
    Subfield.closure_mono (Finset.coe_subset.2 Finset.subset_union_left)
  have h_mem_hyp_2142 : ∀ w i, tt w i ∈ artinGaloisDef_162 w := fun w i => Subfield.subset_closure (by simp)
  let IsFinrankSumSubmoduleIffPred : (w : ℕ) → κ → (Fin w → κ) → Set A := fun w c₀ j =>
    {τ ∈ V | ∀ i, θ τ (j i) = tt w i * θ τ c₀}
  let Fs : (w : ℕ) → κ → (Fin w → κ) → Set (Set A) := fun w c₀ j =>
    {S | ∃ p ∈ IsFinrankSumSubmoduleIffPred w c₀ j, (∀ c₀ c, IsAlgebraic (artinGaloisDef_162 w) (linear_recurrence_le_lem θ c₀ p c)) ∧
      ¬ CoreArithmeticNs78 X θ sp (IsFinrankSumSubmoduleIffPred w c₀ j) p ∧ S = sp p}
  let 𝒬 : Set (Set A) := ⋃ w ∈ Set.Iic (dim X (polynomial_rings_iff_lem_218 θ) X), ⋃ c₀ : κ, ⋃ j : Fin w → κ,
    ⋃ S ∈ Fs w c₀ j, {Y | Maximal (fun Y => Subvariety X (polynomial_rings_iff_lem_218 θ) Y ∧ Y ⊆ V ∩ S) Y}
  have hfin : 𝒬.Finite := by
    refine (Set.finite_Iic _).biUnion fun w _ => ?_
    refine Set.finite_iUnion fun c₀ => Set.finite_iUnion fun j => ?_
    refine Set.Finite.biUnion ?_ fun S hS => ?_
    · exact h_step_hyp_29356 A κ X θ 𝒯 PolynomialRingsNs272 sp CoreArithmeticNs2664 ζ hM hSp h_step_hyp_30600 (artinGaloisDef_162 w) (card_eq_lem_462 _)
        (Subfield.subset_closure (by simp)) (h_step_hyp_23492 A κ X θ 𝒯 PolynomialRingsNs272 sp CoreArithmeticNs2664 ζ hM hSp h_eq_hyp_6460 _) (IsFinrankSumSubmoduleIffPred w c₀ j)
        (abs_mem_lem_118 X θ (artinGaloisDef_162 w) (polynomial_rings_prop_lem_1004 (polynomial_rings_subset_lem_64 θ (h_subset_hyp_28.trans (h_le_hyp_13226 w))) h_card_supp_le_hyp) c₀ j
          (tt w) (h_mem_hyp_2142 w))
    · obtain ⟨p, hp, -, -, rfl⟩ := hS
      have hpX : p ∈ X := matrix_linear_subset_lem_76 hV.1 hp.1
      exact (hN.2.1 _ (hN.1 _ _ hV.1 (hSp.sub _ (hSp.least p hpX).1.1).1.1)).1
  refine hfin.subset fun W hW => ?_
  obtain ⟨p, hpW, h_step_hyp_57112⟩ := hloc W hW
  have hpX : p ∈ X := matrix_linear_subset_lem_76 hW.1.1 hpW
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, θ p c₀ ≠ 0 := by
    by_contra h
    exact hM.ne p hpX (funext fun c => not_not.1 fun hc => h ⟨c, hc⟩)
  obtain ⟨j, hj⟩ := ((h_eq_hyp_6378 p hpX).2 c₀ hc₀).2 (dim X (polynomial_rings_iff_lem_218 θ) W) |>.1 (by rw [h_step_hyp_57112])
  obtain ⟨σ, h_eq_hyp_7896, h_abs_lt_hyp_28⟩ := (h_step_hyp_326 K hKc).1 _ (linear_recurrence_le_lem θ c₀ p ∘ j) (tt _) hj (h_ne_hyp_304 _)
  obtain ⟨p', hconj, -⟩ := hSp.galois_mem_lem_4 σ (h_step_hyp_28446 σ h_eq_hyp_7896) p hpX
  have h_mem_hyp_2056 : p' ∈ X := hconj.2.1
  obtain ⟨a, ha, coreArithmeticDef_1500⟩ := hconj.2.2
  have hθ : ∀ c, θ p' c = a * σ (θ p c) := fun c => by simpa using congrFun coreArithmeticDef_1500 c
  have h_step_hyp_42924 : θ p' c₀ ≠ 0 := by rw [hθ]; exact mul_ne_zero ha ((map_ne_zero σ).2 hc₀)
  have log_height_finrank_le_lem_62 : ∀ c, linear_recurrence_le_lem θ c₀ p' c = σ (linear_recurrence_le_lem θ c₀ p c) := fun c => by
    simp only [linear_recurrence_le_lem, hθ, map_div₀]
    exact mul_div_mul_left _ _ ha
  have hti : ∀ i, linear_recurrence_le_lem θ c₀ p' (j i) = tt (dim X (polynomial_rings_iff_lem_218 θ) W) i := fun i => by
    rw [log_height_finrank_le_lem_62]; exact h_abs_lt_hyp_28 i
  have h_step_hyp_1618 : core_arithmetic_eq_lem_236 X θ K p' = W := by
    rw [((h_eq_hyp_1636 A κ X θ 𝒯 PolynomialRingsNs272 sp CoreArithmeticNs2664 ζ hM hSp).2.2 σ (h_step_hyp_28446 σ h_eq_hyp_7896)).2 p p' hconj |>.2 K h_eq_hyp_7896 |>.1, h_step_hyp_57112]
  have h_mem_hyp_8 : p' ∈ W := h_step_hyp_1618 ▸ h_mem_hyp_2418 p' h_mem_hyp_2056
  have h_step_hyp_46212 : ∀ W' : Set A, core_arithmetic_eq_lem_236 X θ K p' = W' → Optimal X (polynomial_rings_iff_lem_218 θ) PolynomialRingsNs272 V W' →
      ∀ j' : Fin (dim X (polynomial_rings_iff_lem_218 θ) W') → κ, AlgebraicIndependent K (linear_recurrence_le_lem θ c₀ p' ∘ j') →
      ¬ CoreArithmeticNs78 X θ sp {τ ∈ V | ∀ i, θ τ (j' i) = linear_recurrence_le_lem θ c₀ p' (j' i) * θ τ c₀} p' := by
    rintro W' rfl h_step_hyp_51478 j' hj'
    exact h_eq_hyp_2686 A κ X θ 𝒯 PolynomialRingsNs272 sp CoreArithmeticNs2664 ζ hM hSp K hKc h_step_hyp_60910 V hVK p' h_mem_hyp_2056 h_step_hyp_51478 c₀ j' h_step_hyp_42924 hj'
  have hind : AlgebraicIndependent K (linear_recurrence_le_lem θ c₀ p' ∘ j) := by
    have : linear_recurrence_le_lem θ c₀ p' ∘ j = tt _ := funext hti
    rw [this]; exact h_ne_hyp_304 _
  have hnj := h_step_hyp_46212 W h_step_hyp_1618 hW j hind
  simp only [hti] at hnj
  have h_mem_hyp_1624 : ∀ c, linear_recurrence_le_lem θ c₀ p' c ∈ algebraicClosure (artinGaloisDef_162 (dim X (polynomial_rings_iff_lem_218 θ) W)) ℂ := by
    intro c
    refine core_arithmetic_mem_lem_456 (tt _)
      (fun k hk => core_arithmetic_prop_lem_2166 (h_le_hyp_13226 _) (h_mem_hyp_3408 k hk)) (h_mem_hyp_2142 _) (h_ne_hyp_304 _) _ fun hi => ?_
    have hle := ((h_eq_hyp_6378 p' h_mem_hyp_2056).2 c₀ h_step_hyp_42924).2 (dim X (polynomial_rings_iff_lem_218 θ) W + 1) |>.2
      ⟨Fin.cons c j, by rw [Fin.comp_cons, show linear_recurrence_le_lem θ c₀ p' ∘ j = tt _ from funext hti]; exact hi⟩
    rw [h_step_hyp_1618] at hle
    omega
  have halg : ∀ c₁ c, IsAlgebraic (artinGaloisDef_162 (dim X (polynomial_rings_iff_lem_218 θ) W)) (linear_recurrence_le_lem θ c₁ p' c) := by
    intro c₁ c
    have : linear_recurrence_le_lem θ c₁ p' c = linear_recurrence_le_lem θ c₀ p' c / linear_recurrence_le_lem θ c₀ p' c₁ :=
      (div_div_div_cancel_right₀ h_step_hyp_42924 _ _).symm
    rw [this]
    exact mem_algebraicClosure_iff.1 (div_mem (h_mem_hyp_1624 c) (h_mem_hyp_1624 c₁))
  have h_mem_hyp_1452 : p' ∈ IsFinrankSumSubmoduleIffPred (dim X (polynomial_rings_iff_lem_218 θ) W) c₀ j := by
    refine ⟨hW.2.1 h_mem_hyp_8, fun i => ?_⟩
    rw [← hti i]
    exact (div_mul_cancel₀ _ h_step_hyp_42924).symm
  have h_mem_hyp_2668 : sp p' ∈ Fs (dim X (polynomial_rings_iff_lem_218 θ) W) c₀ j := ⟨p', h_mem_hyp_1452, halg, hnj, rfl⟩
  have h_step_hyp_20798 : W ⊆ sp p' := by rw [← h_step_hyp_1618]; exact (h_eq_hyp_4188 p' h_mem_hyp_2056).1
  have h_eq_hyp_2996 := (h_eq_hyp_4188 p' h_mem_hyp_2056).2 W h_mem_hyp_8 (by rw [h_step_hyp_1618])
  have hmax : Maximal (fun Y => Subvariety X (polynomial_rings_iff_lem_218 θ) Y ∧ Y ⊆ V ∩ sp p') W := by
    refine ⟨⟨hW.1, Set.subset_inter hW.2.1 h_step_hyp_20798⟩, fun Y hY hWY => ?_⟩
    by_contra hYW
    have hlt : W ⊂ Y := lt_of_le_of_ne hWY (fun h => hYW (h ▸ le_rfl))
    have h1 := hW.2.2 Y hY.1 hlt (hY.2.trans Set.inter_subset_left)
    have h2 : sInf {n | ∃ S, PolynomialRingsNs272 S ∧ Y ⊆ S ∧ dim X (polynomial_rings_iff_lem_218 θ) S = n} ≤ dim X (polynomial_rings_iff_lem_218 θ) (sp p') :=
      Nat.sInf_le ⟨sp p', (hSp.least p' h_mem_hyp_2056).1.1, hY.2.trans Set.inter_subset_right, rfl⟩
    have h4 := (hN.2.2.2.2 W hW.1).2 Y hY.1 hlt
    rw [h_eq_hyp_2996] at h1
    unfold defect at h1
    omega
  have h_le_hyp_10614 : dim X (polynomial_rings_iff_lem_218 θ) W ≤ dim X (polynomial_rings_iff_lem_218 θ) X := hN.2.2.2.1 W X (matrix_linear_subset_lem_76 hW.1.1)
  exact Set.mem_biUnion (x := dim X (polynomial_rings_iff_lem_218 θ) W) h_le_hyp_10614
    (Set.mem_iUnion.2 ⟨c₀, Set.mem_iUnion.2 ⟨j, Set.mem_biUnion h_mem_hyp_2668 hmax⟩⟩)
