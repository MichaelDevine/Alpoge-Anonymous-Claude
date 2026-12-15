import Mathlib
import Proofs.ArtinGalois.MatrixLinearNs2372Closed2
set_option autoImplicit false

noncomputable section

namespace MatrixLinearNs2372.F

open MvPolynomial Finset

section WittSubspaceWeightsNs4

variable {κ : Type}

private theorem mvpoly_poly_eq_lem_864 {Q : MvPolynomial κ ℂ} {k : ℕ} (hQ : Q.IsHomogeneous k)
    (s : ℂ) (x : κ → ℂ) : eval (s • x) Q = s ^ k * eval x Q := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i ∈ d.support, d i = k := by
    have := hQ (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    IsPolyCoeffNatDegLePred6]
  ring

private def mvpolyPolyDef_10 (c₀ : κ) (F : MvPolynomial κ ℂ) : MvPolynomial κ ℂ :=
  ∑ i ∈ range (F.totalDegree + 1), MvPolynomial.X c₀ ^ (F.totalDegree - i) * homogeneousComponent i F

private theorem tot_deg_prop_of_mvpoly_poly_lem_10 (c₀ : κ) (F : MvPolynomial κ ℂ) :
    (mvpolyPolyDef_10 c₀ F).IsHomogeneous F.totalDegree := by
  apply IsHomogeneous.sum
  intro i hi
  have hi' : i ≤ F.totalDegree := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have := (isHomogeneous_X_pow (R := ℂ) c₀ (F.totalDegree - i)).mul
    (homogeneousComponent_isHomogeneous i F)
  rwa [Nat.sub_add_cancel hi'] at this

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_12 (c₀ : κ) (F : MvPolynomial κ ℂ) (s : ℂ) {y : κ → ℂ} (hy : y c₀ = 1) :
    eval (s • y) (mvpolyPolyDef_10 c₀ F) = s ^ F.totalDegree * eval y F := by
  have hF : eval y F = ∑ i ∈ range (F.totalDegree + 1), eval y (homogeneousComponent i F) := by
    conv_lhs => rw [← sum_homogeneousComponent F]
    rw [map_sum]
  rw [hF]
  simp only [mvpolyPolyDef_10, map_sum, map_mul, map_pow, eval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ F.totalDegree := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [mvpoly_poly_eq_lem_864 (homogeneousComponent_isHomogeneous i F), Pi.smul_apply, hy,
    smul_eq_mul, mul_one, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hi']

private theorem polynomial_rings_mem_of_mvpoly_poly_lem_214 {c₀ : κ} {P : Ideal (MvPolynomial κ ℂ)}
    (h1 : MvPolynomial.X c₀ - 1 ∈ P) {F : MvPolynomial κ ℂ} (hF : F ∈ P) : mvpolyPolyDef_10 c₀ F ∈ P := by
  have hdiff : mvpolyPolyDef_10 c₀ F - F = ∑ i ∈ range (F.totalDegree + 1),
      (MvPolynomial.X c₀ ^ (F.totalDegree - i) - 1) * homogeneousComponent i F := by
    simp only [mvpolyPolyDef_10, sub_mul, one_mul, Finset.sum_sub_distrib, sum_homogeneousComponent]
  have : mvpolyPolyDef_10 c₀ F - F ∈ P := by
    rw [hdiff]
    refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ ?_
    obtain ⟨q, hq⟩ := sub_dvd_pow_sub_pow (MvPolynomial.X c₀ : MvPolynomial κ ℂ) 1 (F.totalDegree - i)
    rw [one_pow] at hq
    rw [hq]
    exact Ideal.mul_mem_right _ _ h1
  simpa using P.add_mem this hF

end WittSubspaceWeightsNs4

section ComplexAnalyticNs64

variable {A κ : Type} {θ : A → κ → ℂ}

private theorem mvpoly_poly_coeff_iff_lem_22 {f : A → ℂ} : f ∈ polynomial_rings_iff_lem_218 θ ↔ ∃ (k : ℕ) (P : MvPolynomial κ ℂ),
    P.IsHomogeneous k ∧ (∀ m, P.coeff m ∈ (Set.univ : Set ℂ)) ∧ f = fun τ => eval (θ τ) P :=
  Iff.rfl

private theorem polynomial_rings_mem_of_mvpoly_poly_lem_238 {Q : MvPolynomial κ ℂ} {k : ℕ} (hQ : Q.IsHomogeneous k) :
    (fun τ => eval (θ τ) Q) ∈ polynomial_rings_iff_lem_218 θ :=
  mvpoly_poly_coeff_iff_lem_22.mpr ⟨k, Q, hQ, fun _ => Set.mem_univ _, rfl⟩

private theorem polynomial_rings_iff_of_mvpoly_poly_lem_88 {X : Set A} {P : Ideal (MvPolynomial κ ℂ)} {τ : A} :
    τ ∈ IsAbsMvpolyPolyEqZeroPred X θ P ↔ τ ∈ X ∧ ∀ Q ∈ P, ∀ k, Q.IsHomogeneous k → eval (θ τ) Q = 0 :=
  Iff.rfl

private theorem abs_eq_zero_lem_300 (X : Set A) {f : A → ℂ} (hf : f ∈ polynomial_rings_iff_lem_218 θ) :
    Closed2 X (polynomial_rings_iff_lem_218 θ) {τ ∈ X | f τ = 0} :=
  ⟨{f}, Set.singleton_subset_iff.mpr hf, by ext τ; simp⟩

private theorem matrix_linear_subset_lem_76 {X W : Set A} {𝓕 : Set (A → ℂ)} (hW : Closed2 X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := hW
  exact fun τ hτ => hτ.1

private theorem polynomial_rings_eq_lem_2862 {τ : A} {c₀ : κ} (h : θ τ c₀ ≠ 0) :
    θ τ = θ τ c₀ • linear_recurrence_le_lem θ c₀ τ := by
  funext c
  simp only [linear_recurrence_le_lem, Pi.smul_apply, smul_eq_mul]
  field_simp

private theorem mvpoly_poly_iff_lem_42 {τ : A} {c₀ : κ} (h : θ τ c₀ ≠ 0) : linear_recurrence_le_lem θ c₀ τ c₀ = 1 :=
  div_self h

private theorem polynomial_rings_iff_of_mvpoly_poly_lem_82 {c₀ : κ} {W : Set A} {F : MvPolynomial κ ℂ} :
    F ∈ mvpolyPolyIdealDef_66 θ c₀ W ↔ ∀ τ ∈ W, θ τ c₀ ≠ 0 → eval (linear_recurrence_le_lem θ c₀ τ) F = 0 := by
  simp only [mvpolyPolyIdealDef_66, mem_vanishingIdeal_iff, Set.mem_image, Set.mem_ofPred_eq, aeval_eq_eval]
  constructor
  · intro h τ hτ h0
    exact h _ ⟨τ, ⟨hτ, h0⟩, rfl⟩
  · rintro h _ ⟨τ, ⟨hτ, h0⟩, rfl⟩
    exact h τ hτ h0

private theorem polynomial_rings_iff_of_mvpoly_poly_lem_120 {c₀ : κ} {W : Set A} {Q : MvPolynomial κ ℂ} {k : ℕ}
    (hQ : Q.IsHomogeneous k) : Q ∈ mvpolyPolyIdealDef_66 θ c₀ W ↔ ∀ τ ∈ W, θ τ c₀ ≠ 0 → eval (θ τ) Q = 0 := by
  rw [polynomial_rings_iff_of_mvpoly_poly_lem_82]
  refine forall₂_congr fun τ _ => imp_congr_right fun h0 => ?_
  rw [polynomial_rings_eq_lem_2862 h0, mvpoly_poly_eq_lem_864 hQ, mul_eq_zero,
    or_iff_right (pow_ne_zero _ h0)]

private theorem polynomial_rings_mem_of_mvpoly_poly_lem_164 {c₀ : κ} {W : Set A} {F : MvPolynomial κ ℂ}
    (h : ∀ τ ∈ W, θ τ c₀ ≠ 0 → eval (θ τ) (mvpolyPolyDef_10 c₀ F) = 0) : F ∈ mvpolyPolyIdealDef_66 θ c₀ W := by
  rw [polynomial_rings_iff_of_mvpoly_poly_lem_82]
  intro τ hτ h0
  have := h τ hτ h0
  rw [polynomial_rings_eq_lem_2862 h0, polynomial_rings_eq_of_mvpoly_poly_lem_12 _ _ _ (mvpoly_poly_iff_lem_42 h0)] at this
  exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ h0)

private theorem mvpoly_poly_mem_lem_212 (c₀ : κ) (W : Set A) :
    (MvPolynomial.X c₀ - 1 : MvPolynomial κ ℂ) ∈ mvpolyPolyIdealDef_66 θ c₀ W := by
  rw [polynomial_rings_iff_of_mvpoly_poly_lem_82]
  intro τ _ h0
  simp [mvpoly_poly_iff_lem_42 h0]

private theorem polynomial_rings_eq_zero_lem_180 {X W : Set A} {c₀ : κ} (hW : Subvariety X (polynomial_rings_iff_lem_218 θ) W)
    (hc : ∃ τ ∈ W, θ τ c₀ ≠ 0) {f : A → ℂ} (hf : f ∈ polynomial_rings_iff_lem_218 θ)
    (h : ∀ τ ∈ W, θ τ c₀ ≠ 0 → f τ = 0) : ∀ τ ∈ W, f τ = 0 := by
  have hX := matrix_linear_subset_lem_76 hW.1
  have hc0 : (fun τ => θ τ c₀) ∈ polynomial_rings_iff_lem_218 θ := by
    simpa using polynomial_rings_mem_of_mvpoly_poly_lem_238 (θ := θ) (isHomogeneous_X ℂ c₀)
  have hcov : W ⊆ {τ ∈ X | θ τ c₀ = 0} ∪ {τ ∈ X | f τ = 0} := by
    intro τ hτ
    by_cases h0 : θ τ c₀ = 0
    · exact Or.inl ⟨hX hτ, h0⟩
    · exact Or.inr ⟨hX hτ, h τ hτ h0⟩
  rcases hW.2.2 _ _ (abs_eq_zero_lem_300 X hc0) (abs_eq_zero_lem_300 X hf) hcov with h1 | h1
  · obtain ⟨τ, hτ, h0⟩ := hc
    exact absurd (h1 hτ).2 h0
  · exact fun τ hτ => (h1 hτ).2

end ComplexAnalyticNs64

section Closure

variable {A κ : Type} {θ : A → κ → ℂ}

private theorem abs_eq_zero_lem_318 (X Y : Set A) (hYX : Y ⊆ X) (hY : Y.Nonempty)
    (hirr : ∀ f ∈ polynomial_rings_iff_lem_218 θ, ∀ f' ∈ polynomial_rings_iff_lem_218 θ, (∀ τ ∈ Y, f τ * f' τ = 0) →
      (∀ τ ∈ Y, f τ = 0) ∨ ∀ τ ∈ Y, f' τ = 0) :
    Subvariety X (polynomial_rings_iff_lem_218 θ) {τ ∈ X | ∀ f ∈ polynomial_rings_iff_lem_218 θ, (∀ y ∈ Y, f y = 0) → f τ = 0} := by
  refine ⟨⟨{f | f ∈ polynomial_rings_iff_lem_218 θ ∧ ∀ y ∈ Y, f y = 0}, fun f hf => hf.1, ?_⟩, ?_, ?_⟩
  · ext τ
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hτ, h⟩
      exact ⟨hτ, fun f hf => h f hf.1 hf.2⟩
    · rintro ⟨hτ, h⟩
      exact ⟨hτ, fun f hf h_step_hyp_53186 => h f ⟨hf, h_step_hyp_53186⟩⟩
  · obtain ⟨y, hy⟩ := hY
    exact ⟨y, hYX hy, fun f _ h => h y hy⟩
  · rintro _ _ ⟨T₁, hT₁, rfl⟩ ⟨T₂, hT₂, rfl⟩ hsub
    by_contra coeff_ne_zero_of_val_lem
    simp only [not_or, Set.not_subset] at coeff_ne_zero_of_val_lem
    obtain ⟨⟨τ₁, hτ₁, hn₁⟩, ⟨τ₂, hτ₂, hn₂⟩⟩ := coeff_ne_zero_of_val_lem
    simp only [Set.mem_ofPred_eq, not_and, not_forall] at hn₁ hn₂
    obtain ⟨f, h_prime_spectrum_val_lt_hyp, hf⟩ := hn₁ hτ₁.1
    obtain ⟨f', h_step_hyp_52272, hf'⟩ := hn₂ hτ₂.1
    have h_step_hyp_53186 : ¬ ∀ y ∈ Y, f y = 0 := fun h => hf (hτ₁.2 f (hT₁ h_prime_spectrum_val_lt_hyp) h)
    have h_mem_hyp_2726 : ¬ ∀ y ∈ Y, f' y = 0 := fun h => hf' (hτ₂.2 f' (hT₂ h_step_hyp_52272) h)
    refine (hirr f (hT₁ h_prime_spectrum_val_lt_hyp) f' (hT₂ h_step_hyp_52272) fun y hy => ?_).elim h_step_hyp_53186 h_mem_hyp_2726
    have hy' : y ∈ {τ ∈ X | ∀ f ∈ polynomial_rings_iff_lem_218 θ, (∀ y ∈ Y, f y = 0) → f τ = 0} :=
      ⟨hYX hy, fun g _ hg => hg y hy⟩
    rcases hsub hy' with h | h
    · rw [h.2 f h_prime_spectrum_val_lt_hyp, zero_mul]
    · rw [h.2 f' h_step_hyp_52272, mul_zero]

private theorem abs_eq_zero_lem_462 {X W : Set A} (hW : Closed2 X (polynomial_rings_iff_lem_218 θ) W) :
    {τ ∈ X | ∀ f ∈ polynomial_rings_iff_lem_218 θ, (∀ y ∈ W, f y = 0) → f τ = 0} = W := by
  obtain ⟨T, hT, rfl⟩ := hW
  ext τ
  constructor
  · rintro ⟨hτ, h⟩
    exact ⟨hτ, fun f hf => h f (hT hf) fun y hy => hy.2 f hf⟩
  · rintro ⟨hτ, h⟩
    exact ⟨hτ, fun f _ hf => hf τ ⟨hτ, h⟩⟩

end Closure

section Model

variable {A κ : Type} {θ : A → κ → ℂ}

private theorem mvpoly_poly_prime_exists_lem_16 {X : Set A} {𝒯 : Finset (Finset κ)} (hM : ArtinGaloisNs80 X θ 𝒯) (c₀ : κ)
    {W : Set A} (hW : Subvariety X (polynomial_rings_iff_lem_218 θ) W) (hc : ∃ τ ∈ W, θ τ c₀ ≠ 0) :
    (mvpolyPolyIdealDef_66 θ c₀ W).IsPrime ∧ IsAbsMvpolyPolyEqZeroPred X θ (mvpolyPolyIdealDef_66 θ c₀ W) = W ∧
      ∃ T ∈ 𝒯, ∏ i ∈ T, MvPolynomial.X i ∉ mvpolyPolyIdealDef_66 θ c₀ W := by
  have hX := matrix_linear_subset_lem_76 hW.1
  have h_mem_hyp_1406 : ∀ (Q : MvPolynomial κ ℂ) (k : ℕ), Q.IsHomogeneous k → Q ∈ mvpolyPolyIdealDef_66 θ c₀ W →
      ∀ τ ∈ W, eval (θ τ) Q = 0 := fun Q k hQ hQa =>
    polynomial_rings_eq_zero_lem_180 hW hc (polynomial_rings_mem_of_mvpoly_poly_lem_238 hQ) ((polynomial_rings_iff_of_mvpoly_poly_lem_120 hQ).mp hQa)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Ne, Ideal.eq_top_iff_one, polynomial_rings_iff_of_mvpoly_poly_lem_82]
    obtain ⟨τ, hτ, h0⟩ := hc
    intro h
    simpa using h τ hτ h0
  · intro F G hFG
    have h_mem_hyp_1680 : (fun τ => θ τ c₀ * eval (θ τ) (mvpolyPolyDef_10 c₀ F)) ∈ polynomial_rings_iff_lem_218 θ := by
      simpa using polynomial_rings_mem_of_mvpoly_poly_lem_238 (θ := θ) ((isHomogeneous_X ℂ c₀).mul (tot_deg_prop_of_mvpoly_poly_lem_10 c₀ F))
    have hcov : W ⊆ {τ ∈ X | θ τ c₀ * eval (θ τ) (mvpolyPolyDef_10 c₀ F) = 0} ∪
        {τ ∈ X | eval (θ τ) (mvpolyPolyDef_10 c₀ G) = 0} := by
      intro τ hτ
      by_cases h0 : θ τ c₀ = 0
      · exact Or.inl ⟨hX hτ, by rw [h0, zero_mul]⟩
      · have h := (polynomial_rings_iff_of_mvpoly_poly_lem_82.mp hFG) τ hτ h0
        rw [map_mul] at h
        rcases mul_eq_zero.mp h with h | h
        · refine Or.inl ⟨hX hτ, ?_⟩
          rw [polynomial_rings_eq_lem_2862 h0, polynomial_rings_eq_of_mvpoly_poly_lem_12 _ _ _ (mvpoly_poly_iff_lem_42 h0), h, mul_zero, mul_zero]
        · refine Or.inr ⟨hX hτ, ?_⟩
          rw [polynomial_rings_eq_lem_2862 h0, polynomial_rings_eq_of_mvpoly_poly_lem_12 _ _ _ (mvpoly_poly_iff_lem_42 h0), h, mul_zero]
    rcases hW.2.2 _ _ (abs_eq_zero_lem_300 X h_mem_hyp_1680) (abs_eq_zero_lem_300 X (polynomial_rings_mem_of_mvpoly_poly_lem_238 (tot_deg_prop_of_mvpoly_poly_lem_10 c₀ G)))
      hcov with h1 | h1
    · exact Or.inl (polynomial_rings_mem_of_mvpoly_poly_lem_164 fun τ hτ h0 => (mul_eq_zero.mp (h1 hτ).2).resolve_left h0)
    · exact Or.inr (polynomial_rings_mem_of_mvpoly_poly_lem_164 fun τ hτ _ => (h1 hτ).2)
  · obtain ⟨T, hT, h_norm_le_hyp_174⟩ := hW.1
    ext τ
    rw [polynomial_rings_iff_of_mvpoly_poly_lem_88]
    constructor
    · rintro ⟨h_step_hyp_56442, hτ⟩
      rw [h_norm_le_hyp_174]
      refine ⟨h_step_hyp_56442, fun f hf => ?_⟩
      obtain ⟨k, Q, hQ, -, rfl⟩ := mvpoly_poly_coeff_iff_lem_22.mp (hT hf)
      refine hτ Q ((polynomial_rings_iff_of_mvpoly_poly_lem_120 hQ).mpr fun τ' hτ' _ => ?_) k hQ
      rw [h_norm_le_hyp_174] at hτ'
      exact hτ'.2 _ hf
    · intro hτ
      exact ⟨hX hτ, fun Q hQa k hQ => h_mem_hyp_1406 Q k hQ hQa τ hτ⟩
  · obtain ⟨τ, hτ, h0⟩ := hc
    obtain ⟨T, hT, hχ⟩ := hM.polynomial_rings_prop_of_mvpoly_poly_lem_412 τ (hX hτ)
    refine ⟨T, hT, fun h => hχ ?_⟩
    have := (polynomial_rings_iff_of_mvpoly_poly_lem_82.mp h) τ hτ h0
    simp only [map_prod, eval_X, linear_recurrence_le_lem, Finset.prod_div_distrib, div_eq_zero_iff] at this
    rcases this with h | h
    · exact h
    · exact absurd h (by simp [h0])

private theorem mvpoly_poly_prime_exists_lem_14 [Fintype κ] {X : Set A} {𝒯 : Finset (Finset κ)} (hM : ArtinGaloisNs80 X θ 𝒯) (c₀ : κ)
    (P : Ideal (MvPolynomial κ ℂ)) (hP : mvpolyPolyIdealDef_66 θ c₀ X ≤ P) :
    (∀ x ∈ zeroLocus ℂ P, (∃ T ∈ 𝒯, ∏ i ∈ T, x i ≠ 0) →
      ∃ τ ∈ IsAbsMvpolyPolyEqZeroPred X θ P, θ τ c₀ ≠ 0 ∧ linear_recurrence_le_lem θ c₀ τ = x) ∧
    (P.IsPrime → (∃ T ∈ 𝒯, ∏ i ∈ T, MvPolynomial.X i ∉ P) →
      Subvariety X (polynomial_rings_iff_lem_218 θ) (IsAbsMvpolyPolyEqZeroPred X θ P) ∧ mvpolyPolyIdealDef_66 θ c₀ (IsAbsMvpolyPolyEqZeroPred X θ P) = P) := by
  have h1 : MvPolynomial.X c₀ - 1 ∈ P := hP (mvpoly_poly_mem_lem_212 c₀ X)
  have h_step_hyp_6472 : ∀ x ∈ zeroLocus ℂ P, (∃ T ∈ 𝒯, ∏ i ∈ T, x i ≠ 0) →
      ∃ τ ∈ IsAbsMvpolyPolyEqZeroPred X θ P, θ τ c₀ ≠ 0 ∧ linear_recurrence_le_lem θ c₀ τ = x := by
    intro x hx hT
    have witt_subspace_eq_zero_lem_174 : ∀ F ∈ P, eval x F = 0 := fun F hF => by
      simpa [aeval_eq_eval] using hx F hF
    have hxc : x c₀ = 1 := by
      have := witt_subspace_eq_zero_lem_174 _ h1
      simp only [map_sub, eval_X, map_one] at this
      exact sub_eq_zero.mp this
    have hx0 : x ≠ 0 := fun h => by simp [h] at hxc
    obtain ⟨τ, hτ, s, hs, hxs⟩ := hM.image x hx0 hT fun k Q hQ h_le_hyp_3318 =>
      witt_subspace_eq_zero_lem_174 Q (hP ((polynomial_rings_iff_of_mvpoly_poly_lem_120 hQ).mpr fun τ hτ _ => h_le_hyp_3318 τ hτ))
    have mvpoly_poly_supp_mem_lem_114 : s * θ τ c₀ = 1 := by
      rw [hxs] at hxc
      simpa using hxc
    have h0 : θ τ c₀ ≠ 0 := right_ne_zero_of_mul_eq_one mvpoly_poly_supp_mem_lem_114
    refine ⟨τ, polynomial_rings_iff_of_mvpoly_poly_lem_88.mpr ⟨hτ, fun Q hQ k hk => ?_⟩, h0, ?_⟩
    · have := witt_subspace_eq_zero_lem_174 Q hQ
      rw [hxs, mvpoly_poly_eq_lem_864 hk] at this
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hs)
    · funext c
      simp only [linear_recurrence_le_lem, hxs, Pi.smul_apply, smul_eq_mul]
      rw [div_eq_iff h0]
      linear_combination (-θ τ c) * mvpoly_poly_supp_mem_lem_114
  refine ⟨h_step_hyp_6472, fun h_prod_le_hyp_18 ⟨T, hT, hχ⟩ => ?_⟩
  have h_log_height_finrank_le_hyp : ∀ τ ∈ IsAbsMvpolyPolyEqZeroPred X θ P, θ τ c₀ ≠ 0 → ∀ F ∈ P, eval (linear_recurrence_le_lem θ c₀ τ) F = 0 := by
    intro τ hτ h0 F hF
    have := (polynomial_rings_iff_of_mvpoly_poly_lem_88.mp hτ).2 _ (polynomial_rings_mem_of_mvpoly_poly_lem_214 h1 hF) _ (tot_deg_prop_of_mvpoly_poly_lem_10 c₀ F)
    rw [polynomial_rings_eq_lem_2862 h0, polynomial_rings_eq_of_mvpoly_poly_lem_12 _ _ _ (mvpoly_poly_iff_lem_42 h0)] at this
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ h0)
  have h_integral_hyp_2 : vanishingIdeal ℂ (zeroLocus ℂ P) = P := by
    have := h_prod_le_hyp_18
    exact IsPrime.vanishingIdeal_zeroLocus P
  have h_step_hyp_45892 : mvpolyPolyIdealDef_66 θ c₀ (IsAbsMvpolyPolyEqZeroPred X θ P) = P := by
    refine le_antisymm (fun F hF => ?_) fun F hF => polynomial_rings_iff_of_mvpoly_poly_lem_82.mpr fun τ hτ h0 => h_log_height_finrank_le_hyp τ hτ h0 F hF
    have hmem : F * ∏ i ∈ T, MvPolynomial.X i ∈ vanishingIdeal ℂ (zeroLocus ℂ P) := by
      rw [mem_vanishingIdeal_iff]
      intro x hx
      rw [aeval_eq_eval, map_mul]
      by_cases hx0 : ∏ i ∈ T, x i = 0
      · simp [map_prod, hx0]
      · obtain ⟨τ, hτ, h0, rfl⟩ := h_step_hyp_6472 x hx ⟨T, hT, hx0⟩
        rw [polynomial_rings_iff_of_mvpoly_poly_lem_82.mp hF τ hτ h0, zero_mul]
    rw [h_integral_hyp_2] at hmem
    exact (h_prod_le_hyp_18.mem_or_mem hmem).resolve_right hχ
  refine ⟨?_, h_step_hyp_45892⟩
  have hclosed : Closed2 X (polynomial_rings_iff_lem_218 θ) (IsAbsMvpolyPolyEqZeroPred X θ P) := by
    refine ⟨{f | ∃ Q ∈ P, ∃ k, Q.IsHomogeneous k ∧ f = fun τ => eval (θ τ) Q}, ?_, ?_⟩
    · rintro f ⟨Q, -, k, hk, rfl⟩
      exact polynomial_rings_mem_of_mvpoly_poly_lem_238 hk
    · ext τ
      rw [polynomial_rings_iff_of_mvpoly_poly_lem_88]
      constructor
      · rintro ⟨hτ, h⟩
        refine ⟨hτ, ?_⟩
        rintro f ⟨Q, hQ, k, hk, rfl⟩
        exact h Q hQ k hk
      · rintro ⟨hτ, h⟩
        exact ⟨hτ, fun Q hQ k hk => h _ ⟨Q, hQ, k, hk, rfl⟩⟩
  have coeff_ne_zero_of_val_lem : (IsAbsMvpolyPolyEqZeroPred X θ P).Nonempty := by
    have : ∏ i ∈ T, MvPolynomial.X i ∉ vanishingIdeal ℂ (zeroLocus ℂ P) := by rwa [h_integral_hyp_2]
    simp only [mem_vanishingIdeal_iff, not_forall] at this
    obtain ⟨x, hx, h_sum_hyp_358⟩ := this
    rw [aeval_eq_eval] at h_sum_hyp_358
    simp only [map_prod, eval_X] at h_sum_hyp_358
    obtain ⟨τ, hτ, -⟩ := h_step_hyp_6472 x hx ⟨T, hT, h_sum_hyp_358⟩
    exact ⟨τ, hτ⟩
  rw [← abs_eq_zero_lem_462 hclosed]
  refine abs_eq_zero_lem_318 X _ (matrix_linear_subset_lem_76 hclosed) coeff_ne_zero_of_val_lem ?_
  intro f hf f' hf' hff'
  obtain ⟨k, F, hF, -, rfl⟩ := mvpoly_poly_coeff_iff_lem_22.mp hf
  obtain ⟨k', G, hG, -, rfl⟩ := mvpoly_poly_coeff_iff_lem_22.mp hf'
  have hFG : F * G ∈ P := by
    rw [← h_step_hyp_45892, polynomial_rings_iff_of_mvpoly_poly_lem_120 (hF.mul hG)]
    intro τ hτ _
    simpa using hff' τ hτ
  rcases h_prod_le_hyp_18.mem_or_mem hFG with h | h
  · exact Or.inl fun τ hτ => (polynomial_rings_iff_of_mvpoly_poly_lem_88.mp hτ).2 F h k hF
  · exact Or.inr fun τ hτ => (polynomial_rings_iff_of_mvpoly_poly_lem_88.mp hτ).2 G h k' hG

end Model

end MatrixLinearNs2372.F

theorem MatrixLinearNs2372.F.artin_galois_eq_lem_3040 : MatrixLinearNs2372.F.CoreArithmeticNs234 := by
  intro A κ _ X θ 𝒯 hM
  exact ⟨fun Y hYX hY hirr => MatrixLinearNs2372.F.abs_eq_zero_lem_318 X Y hYX hY hirr, fun c₀ =>
    ⟨fun W hW hc => MatrixLinearNs2372.F.mvpoly_poly_prime_exists_lem_16 hM c₀ hW hc, fun P hP => MatrixLinearNs2372.F.mvpoly_poly_prime_exists_lem_14 hM c₀ P hP⟩⟩
