import Mathlib
import Proofs.Scheme.SchemeIntermediateFieldMvpoly
set_option autoImplicit false

noncomputable section

namespace aux_sym_9078.F

open MvPolynomial Finset

section AuxNs5246

variable {κ : Type}

private theorem eval_eq_lem_43 {Q : MvPolynomial κ ℂ} {k : ℕ} (hQ : Q.IsHomogeneous k)
    (s : ℂ) (x : κ → ℂ) : eval (s • x) Q = s ^ k * eval x Q := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have aux_sym_8921 : ∑ i ∈ d.support, d i = k := by
    have := hQ (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    aux_sym_8921]
  ring

private def aux_sym_45 (c₀ : κ) (F : MvPolynomial κ ℂ) : MvPolynomial κ ℂ :=
  ∑ i ∈ range (F.totalDegree + 1), MvPolynomial.X c₀ ^ (F.totalDegree - i) * homogeneousComponent i F

private theorem aux_sym_8255 (c₀ : κ) (F : MvPolynomial κ ℂ) :
    (aux_sym_45 c₀ F).IsHomogeneous F.totalDegree := by
  apply IsHomogeneous.sum
  intro i hi
  have hi' : i ≤ F.totalDegree := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have := (isHomogeneous_X_pow (R := ℂ) c₀ (F.totalDegree - i)).mul
    (homogeneousComponent_isHomogeneous i F)
  rwa [Nat.sub_add_cancel hi'] at this

private theorem eval_eq_of_mvpoly_lem (c₀ : κ) (F : MvPolynomial κ ℂ) (s : ℂ) {y : κ → ℂ} (hy : y c₀ = 1) :
    eval (s • y) (aux_sym_45 c₀ F) = s ^ F.totalDegree * eval y F := by
  have hF : eval y F = ∑ i ∈ range (F.totalDegree + 1), eval y (homogeneousComponent i F) := by
    conv_lhs => rw [← sum_homogeneousComponent F]
    rw [map_sum]
  rw [hF]
  simp only [aux_sym_45, map_sum, map_mul, map_pow, eval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ F.totalDegree := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [eval_eq_lem_43 (homogeneousComponent_isHomogeneous i F), Pi.smul_apply, hy,
    smul_eq_mul, mul_one, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hi']

private theorem mem_of_mvpoly_ideal_lem_33 {c₀ : κ} {P : Ideal (MvPolynomial κ ℂ)}
    (h1 : MvPolynomial.X c₀ - 1 ∈ P) {F : MvPolynomial κ ℂ} (hF : F ∈ P) : aux_sym_45 c₀ F ∈ P := by
  have hdiff : aux_sym_45 c₀ F - F = ∑ i ∈ range (F.totalDegree + 1),
      (MvPolynomial.X c₀ ^ (F.totalDegree - i) - 1) * homogeneousComponent i F := by
    simp only [aux_sym_45, sub_mul, one_mul, Finset.sum_sub_distrib, sum_homogeneousComponent]
  have : aux_sym_45 c₀ F - F ∈ P := by
    rw [hdiff]
    refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ ?_
    obtain ⟨q, hq⟩ := sub_dvd_pow_sub_pow (MvPolynomial.X c₀ : MvPolynomial κ ℂ) 1 (F.totalDegree - i)
    rw [one_pow] at hq
    rw [hq]
    exact Ideal.mul_mem_right _ _ h1
  simpa using P.add_mem this hF

end AuxNs5246

section AuxStruct121

variable {A κ : Type} {θ : A → κ → ℂ}

private theorem mvpoly_complex_iff_lem_14 {f : A → ℂ} : f ∈ aux_sym_4243 θ ↔ ∃ (k : ℕ) (P : MvPolynomial κ ℂ),
    P.IsHomogeneous k ∧ (∀ m, P.coeff m ∈ (Set.univ : Set ℂ)) ∧ f = fun τ => eval (θ τ) P :=
  Iff.rfl

private theorem aux_sym_9648 {Q : MvPolynomial κ ℂ} {k : ℕ} (hQ : Q.IsHomogeneous k) :
    (fun τ => eval (θ τ) Q) ∈ aux_sym_4243 θ :=
  mvpoly_complex_iff_lem_14.mpr ⟨k, Q, hQ, fun _ => Set.mem_univ _, rfl⟩

private theorem eval_iff_of_mvpoly_ideal_lem {X : Set A} {P : Ideal (MvPolynomial κ ℂ)} {τ : A} :
    τ ∈ aux_decl_106 X θ P ↔ τ ∈ X ∧ ∀ Q ∈ P, ∀ k, Q.IsHomogeneous k → eval (θ τ) Q = 0 :=
  Iff.rfl

private theorem aux_sym_7182 (X : Set A) {f : A → ℂ} (hf : f ∈ aux_sym_4243 θ) :
    aux_sym_223 X (aux_sym_4243 θ) {τ ∈ X | f τ = 0} :=
  ⟨{f}, Set.singleton_subset_iff.mpr hf, by ext τ; simp⟩

private theorem subset_of_complex_lem_7 {X W : Set A} {𝓕 : Set (A → ℂ)} (hW : aux_sym_223 X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := hW
  exact fun τ hτ => hτ.1

private theorem aux_eq_lem_6445 {τ : A} {c₀ : κ} (h : θ τ c₀ ≠ 0) :
    θ τ = θ τ c₀ • aux_sym_138 θ c₀ τ := by
  funext c
  simp only [aux_sym_138, Pi.smul_apply, smul_eq_mul]
  field_simp

private theorem aux_eq_lem_4454 {τ : A} {c₀ : κ} (h : θ τ c₀ ≠ 0) : aux_sym_138 θ c₀ τ c₀ = 1 :=
  div_self h

private theorem eval_iff_of_mvpoly_complex_lem_7 {c₀ : κ} {W : Set A} {F : MvPolynomial κ ℂ} :
    F ∈ aux_sym_3151 θ c₀ W ↔ ∀ τ ∈ W, θ τ c₀ ≠ 0 → eval (aux_sym_138 θ c₀ τ) F = 0 := by
  simp only [aux_sym_3151, mem_vanishingIdeal_iff, Set.mem_image, Set.mem_ofPred_eq, aeval_eq_eval]
  constructor
  · intro h τ hτ h0
    exact h _ ⟨τ, ⟨hτ, h0⟩, rfl⟩
  · rintro h _ ⟨τ, ⟨hτ, h0⟩, rfl⟩
    exact h τ hτ h0

private theorem eval_iff_of_mvpoly_complex_lem_9 {c₀ : κ} {W : Set A} {Q : MvPolynomial κ ℂ} {k : ℕ}
    (hQ : Q.IsHomogeneous k) : Q ∈ aux_sym_3151 θ c₀ W ↔ ∀ τ ∈ W, θ τ c₀ ≠ 0 → eval (θ τ) Q = 0 := by
  rw [eval_iff_of_mvpoly_complex_lem_7]
  refine forall₂_congr fun τ _ => imp_congr_right fun h0 => ?_
  rw [aux_eq_lem_6445 h0, eval_eq_lem_43 hQ, mul_eq_zero,
    or_iff_right (pow_ne_zero _ h0)]

private theorem mem_of_mvpoly_complex_lem_16 {c₀ : κ} {W : Set A} {F : MvPolynomial κ ℂ}
    (h : ∀ τ ∈ W, θ τ c₀ ≠ 0 → eval (θ τ) (aux_sym_45 c₀ F) = 0) : F ∈ aux_sym_3151 θ c₀ W := by
  rw [eval_iff_of_mvpoly_complex_lem_7]
  intro τ hτ h0
  have := h τ hτ h0
  rw [aux_eq_lem_6445 h0, eval_eq_of_mvpoly_lem _ _ _ (aux_eq_lem_4454 h0)] at this
  exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ h0)

private theorem mvpoly_complex_mem_lem_4 (c₀ : κ) (W : Set A) :
    (MvPolynomial.X c₀ - 1 : MvPolynomial κ ℂ) ∈ aux_sym_3151 θ c₀ W := by
  rw [eval_iff_of_mvpoly_complex_lem_7]
  intro τ _ h0
  simp [aux_eq_lem_4454 h0]

private theorem eq_zero_of_complex_lem_46 {X W : Set A} {c₀ : κ} (hW : auxDef_14139 X (aux_sym_4243 θ) W)
    (hc : ∃ τ ∈ W, θ τ c₀ ≠ 0) {f : A → ℂ} (hf : f ∈ aux_sym_4243 θ)
    (h : ∀ τ ∈ W, θ τ c₀ ≠ 0 → f τ = 0) : ∀ τ ∈ W, f τ = 0 := by
  have hX := subset_of_complex_lem_7 hW.1
  have hc0 : (fun τ => θ τ c₀) ∈ aux_sym_4243 θ := by
    simpa using aux_sym_9648 (θ := θ) (isHomogeneous_X ℂ c₀)
  have hcov : W ⊆ {τ ∈ X | θ τ c₀ = 0} ∪ {τ ∈ X | f τ = 0} := by
    intro τ hτ
    by_cases h0 : θ τ c₀ = 0
    · exact Or.inl ⟨hX hτ, h0⟩
    · exact Or.inr ⟨hX hτ, h τ hτ h0⟩
  rcases hW.2.2 _ _ (aux_sym_7182 X hc0) (aux_sym_7182 X hf) hcov with h1 | h1
  · obtain ⟨τ, hτ, h0⟩ := hc
    exact absurd (h1 hτ).2 h0
  · exact fun τ hτ => (h1 hτ).2

end AuxStruct121

section Closure

variable {A κ : Type} {θ : A → κ → ℂ}

private theorem aux_eq_zero_lem_1449 (X Y : Set A) (hYX : Y ⊆ X) (hY : Y.Nonempty)
    (hirr : ∀ f ∈ aux_sym_4243 θ, ∀ f' ∈ aux_sym_4243 θ, (∀ τ ∈ Y, f τ * f' τ = 0) →
      (∀ τ ∈ Y, f τ = 0) ∨ ∀ τ ∈ Y, f' τ = 0) :
    auxDef_14139 X (aux_sym_4243 θ) {τ ∈ X | ∀ f ∈ aux_sym_4243 θ, (∀ y ∈ Y, f y = 0) → f τ = 0} := by
  refine ⟨⟨{f | f ∈ aux_sym_4243 θ ∧ ∀ y ∈ Y, f y = 0}, fun f hf => hf.1, ?_⟩, ?_, ?_⟩
  · ext τ
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hτ, h⟩
      exact ⟨hτ, fun f hf => h f hf.1 hf.2⟩
    · rintro ⟨hτ, h⟩
      exact ⟨hτ, fun f hf h_step_47080 => h f ⟨hf, h_step_47080⟩⟩
  · obtain ⟨y, hy⟩ := hY
    exact ⟨y, hYX hy, fun f _ h => h y hy⟩
  · rintro _ _ ⟨T₁, hT₁, rfl⟩ ⟨T₂, hT₂, rfl⟩ hsub
    by_contra aux_sym_8036
    simp only [not_or, Set.not_subset] at aux_sym_8036
    obtain ⟨⟨τ₁, hτ₁, hn₁⟩, ⟨τ₂, hτ₂, hn₂⟩⟩ := aux_sym_8036
    simp only [Set.mem_ofPred_eq, not_and, not_forall] at hn₁ hn₂
    obtain ⟨f, h_step_48527, hf⟩ := hn₁ hτ₁.1
    obtain ⟨f', h_step_46267, hf'⟩ := hn₂ hτ₂.1
    have h_step_47080 : ¬ ∀ y ∈ Y, f y = 0 := fun h => hf (hτ₁.2 f (hT₁ h_step_48527) h)
    have h_step_35434 : ¬ ∀ y ∈ Y, f' y = 0 := fun h => hf' (hτ₂.2 f' (hT₂ h_step_46267) h)
    refine (hirr f (hT₁ h_step_48527) f' (hT₂ h_step_46267) fun y hy => ?_).elim h_step_47080 h_step_35434
    have hy' : y ∈ {τ ∈ X | ∀ f ∈ aux_sym_4243 θ, (∀ y ∈ Y, f y = 0) → f τ = 0} :=
      ⟨hYX hy, fun g _ hg => hg y hy⟩
    rcases hsub hy' with h | h
    · rw [h.2 f h_step_48527, zero_mul]
    · rw [h.2 f' h_step_46267, mul_zero]

private theorem aux_eq_zero_lem_2138 {X W : Set A} (hW : aux_sym_223 X (aux_sym_4243 θ) W) :
    {τ ∈ X | ∀ f ∈ aux_sym_4243 θ, (∀ y ∈ W, f y = 0) → f τ = 0} = W := by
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

private theorem mvpoly_prod_eq_of_finset_lem {X : Set A} {𝒯 : Finset (Finset κ)} (hM : AuxNs400 X θ 𝒯) (c₀ : κ)
    {W : Set A} (hW : auxDef_14139 X (aux_sym_4243 θ) W) (hc : ∃ τ ∈ W, θ τ c₀ ≠ 0) :
    (aux_sym_3151 θ c₀ W).IsPrime ∧ aux_decl_106 X θ (aux_sym_3151 θ c₀ W) = W ∧
      ∃ T ∈ 𝒯, ∏ i ∈ T, MvPolynomial.X i ∉ aux_sym_3151 θ c₀ W := by
  have hX := subset_of_complex_lem_7 hW.1
  have h_step_17180 : ∀ (Q : MvPolynomial κ ℂ) (k : ℕ), Q.IsHomogeneous k → Q ∈ aux_sym_3151 θ c₀ W →
      ∀ τ ∈ W, eval (θ τ) Q = 0 := fun Q k hQ hQa =>
    eq_zero_of_complex_lem_46 hW hc (aux_sym_9648 hQ) ((eval_iff_of_mvpoly_complex_lem_9 hQ).mp hQa)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Ne, Ideal.eq_top_iff_one, eval_iff_of_mvpoly_complex_lem_7]
    obtain ⟨τ, hτ, h0⟩ := hc
    intro h
    simpa using h τ hτ h0
  · intro F G hFG
    have h_step_20863 : (fun τ => θ τ c₀ * eval (θ τ) (aux_sym_45 c₀ F)) ∈ aux_sym_4243 θ := by
      simpa using aux_sym_9648 (θ := θ) ((isHomogeneous_X ℂ c₀).mul (aux_sym_8255 c₀ F))
    have hcov : W ⊆ {τ ∈ X | θ τ c₀ * eval (θ τ) (aux_sym_45 c₀ F) = 0} ∪
        {τ ∈ X | eval (θ τ) (aux_sym_45 c₀ G) = 0} := by
      intro τ hτ
      by_cases h0 : θ τ c₀ = 0
      · exact Or.inl ⟨hX hτ, by rw [h0, zero_mul]⟩
      · have h := (eval_iff_of_mvpoly_complex_lem_7.mp hFG) τ hτ h0
        rw [map_mul] at h
        rcases mul_eq_zero.mp h with h | h
        · refine Or.inl ⟨hX hτ, ?_⟩
          rw [aux_eq_lem_6445 h0, eval_eq_of_mvpoly_lem _ _ _ (aux_eq_lem_4454 h0), h, mul_zero, mul_zero]
        · refine Or.inr ⟨hX hτ, ?_⟩
          rw [aux_eq_lem_6445 h0, eval_eq_of_mvpoly_lem _ _ _ (aux_eq_lem_4454 h0), h, mul_zero]
    rcases hW.2.2 _ _ (aux_sym_7182 X h_step_20863) (aux_sym_7182 X (aux_sym_9648 (aux_sym_8255 c₀ G)))
      hcov with h1 | h1
    · exact Or.inl (mem_of_mvpoly_complex_lem_16 fun τ hτ h0 => (mul_eq_zero.mp (h1 hτ).2).resolve_left h0)
    · exact Or.inr (mem_of_mvpoly_complex_lem_16 fun τ hτ _ => (h1 hτ).2)
  · obtain ⟨T, hT, h_step_54597⟩ := hW.1
    ext τ
    rw [eval_iff_of_mvpoly_ideal_lem]
    constructor
    · rintro ⟨h_step_49954, hτ⟩
      rw [h_step_54597]
      refine ⟨h_step_49954, fun f hf => ?_⟩
      obtain ⟨k, Q, hQ, -, rfl⟩ := mvpoly_complex_iff_lem_14.mp (hT hf)
      refine hτ Q ((eval_iff_of_mvpoly_complex_lem_9 hQ).mpr fun τ' hτ' _ => ?_) k hQ
      rw [h_step_54597] at hτ'
      exact hτ'.2 _ hf
    · intro hτ
      exact ⟨hX hτ, fun Q hQa k hQ => h_step_17180 Q k hQ hQa τ hτ⟩
  · obtain ⟨τ, hτ, h0⟩ := hc
    obtain ⟨T, hT, hχ⟩ := hM.aux_sym_4076 τ (hX hτ)
    refine ⟨T, hT, fun h => hχ ?_⟩
    have := (eval_iff_of_mvpoly_complex_lem_7.mp h) τ hτ h0
    simp only [map_prod, eval_X, aux_sym_138, Finset.prod_div_distrib, div_eq_zero_iff] at this
    rcases this with h | h
    · exact h
    · exact absurd h (by simp [h0])

private theorem mvpoly_complex_ne_zero_of_ideal_lem_5 [Fintype κ] {X : Set A} {𝒯 : Finset (Finset κ)} (hM : AuxNs400 X θ 𝒯) (c₀ : κ)
    (P : Ideal (MvPolynomial κ ℂ)) (hP : aux_sym_3151 θ c₀ X ≤ P) :
    (∀ x ∈ zeroLocus ℂ P, (∃ T ∈ 𝒯, ∏ i ∈ T, x i ≠ 0) →
      ∃ τ ∈ aux_decl_106 X θ P, θ τ c₀ ≠ 0 ∧ aux_sym_138 θ c₀ τ = x) ∧
    (P.IsPrime → (∃ T ∈ 𝒯, ∏ i ∈ T, MvPolynomial.X i ∉ P) →
      auxDef_14139 X (aux_sym_4243 θ) (aux_decl_106 X θ P) ∧ aux_sym_3151 θ c₀ (aux_decl_106 X θ P) = P) := by
  have h1 : MvPolynomial.X c₀ - 1 ∈ P := hP (mvpoly_complex_mem_lem_4 c₀ X)
  have h_step_5657 : ∀ x ∈ zeroLocus ℂ P, (∃ T ∈ 𝒯, ∏ i ∈ T, x i ≠ 0) →
      ∃ τ ∈ aux_decl_106 X θ P, θ τ c₀ ≠ 0 ∧ aux_sym_138 θ c₀ τ = x := by
    intro x hx hT
    have aux_sym_6647 : ∀ F ∈ P, eval x F = 0 := fun F hF => by
      simpa [aeval_eq_eval] using hx F hF
    have hxc : x c₀ = 1 := by
      have := aux_sym_6647 _ h1
      simp only [map_sub, eval_X, map_one] at this
      exact sub_eq_zero.mp this
    have hx0 : x ≠ 0 := fun h => by simp [h] at hxc
    obtain ⟨τ, hτ, s, hs, hxs⟩ := hM.image x hx0 hT fun k Q hQ h_step_12133 =>
      aux_sym_6647 Q (hP ((eval_iff_of_mvpoly_complex_lem_9 hQ).mpr fun τ hτ _ => h_step_12133 τ hτ))
    have aux_sym_9897 : s * θ τ c₀ = 1 := by
      rw [hxs] at hxc
      simpa using hxc
    have h0 : θ τ c₀ ≠ 0 := right_ne_zero_of_mul_eq_one aux_sym_9897
    refine ⟨τ, eval_iff_of_mvpoly_ideal_lem.mpr ⟨hτ, fun Q hQ k hk => ?_⟩, h0, ?_⟩
    · have := aux_sym_6647 Q hQ
      rw [hxs, eval_eq_lem_43 hk] at this
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hs)
    · funext c
      simp only [aux_sym_138, hxs, Pi.smul_apply, smul_eq_mul]
      rw [div_eq_iff h0]
      linear_combination (-θ τ c) * aux_sym_9897
  refine ⟨h_step_5657, fun h_step_50477 ⟨T, hT, hχ⟩ => ?_⟩
  have h_step_8231 : ∀ τ ∈ aux_decl_106 X θ P, θ τ c₀ ≠ 0 → ∀ F ∈ P, eval (aux_sym_138 θ c₀ τ) F = 0 := by
    intro τ hτ h0 F hF
    have := (eval_iff_of_mvpoly_ideal_lem.mp hτ).2 _ (mem_of_mvpoly_ideal_lem_33 h1 hF) _ (aux_sym_8255 c₀ F)
    rw [aux_eq_lem_6445 h0, eval_eq_of_mvpoly_lem _ _ _ (aux_eq_lem_4454 h0)] at this
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ h0)
  have h_step_3470 : vanishingIdeal ℂ (zeroLocus ℂ P) = P := by
    have := h_step_50477
    exact IsPrime.vanishingIdeal_zeroLocus P
  have h_step_40528 : aux_sym_3151 θ c₀ (aux_decl_106 X θ P) = P := by
    refine le_antisymm (fun F hF => ?_) fun F hF => eval_iff_of_mvpoly_complex_lem_7.mpr fun τ hτ h0 => h_step_8231 τ hτ h0 F hF
    have hmem : F * ∏ i ∈ T, MvPolynomial.X i ∈ vanishingIdeal ℂ (zeroLocus ℂ P) := by
      rw [mem_vanishingIdeal_iff]
      intro x hx
      rw [aeval_eq_eval, map_mul]
      by_cases hx0 : ∏ i ∈ T, x i = 0
      · simp [map_prod, hx0]
      · obtain ⟨τ, hτ, h0, rfl⟩ := h_step_5657 x hx ⟨T, hT, hx0⟩
        rw [eval_iff_of_mvpoly_complex_lem_7.mp hF τ hτ h0, zero_mul]
    rw [h_step_3470] at hmem
    exact (h_step_50477.mem_or_mem hmem).resolve_right hχ
  refine ⟨?_, h_step_40528⟩
  have hclosed : aux_sym_223 X (aux_sym_4243 θ) (aux_decl_106 X θ P) := by
    refine ⟨{f | ∃ Q ∈ P, ∃ k, Q.IsHomogeneous k ∧ f = fun τ => eval (θ τ) Q}, ?_, ?_⟩
    · rintro f ⟨Q, -, k, hk, rfl⟩
      exact aux_sym_9648 hk
    · ext τ
      rw [eval_iff_of_mvpoly_ideal_lem]
      constructor
      · rintro ⟨hτ, h⟩
        refine ⟨hτ, ?_⟩
        rintro f ⟨Q, hQ, k, hk, rfl⟩
        exact h Q hQ k hk
      · rintro ⟨hτ, h⟩
        exact ⟨hτ, fun Q hQ k hk => h _ ⟨Q, hQ, k, hk, rfl⟩⟩
  have aux_sym_8036 : (aux_decl_106 X θ P).Nonempty := by
    have : ∏ i ∈ T, MvPolynomial.X i ∉ vanishingIdeal ℂ (zeroLocus ℂ P) := by rwa [h_step_3470]
    simp only [mem_vanishingIdeal_iff, not_forall] at this
    obtain ⟨x, hx, h_step_54562⟩ := this
    rw [aeval_eq_eval] at h_step_54562
    simp only [map_prod, eval_X] at h_step_54562
    obtain ⟨τ, hτ, -⟩ := h_step_5657 x hx ⟨T, hT, h_step_54562⟩
    exact ⟨τ, hτ⟩
  rw [← aux_eq_zero_lem_2138 hclosed]
  refine aux_eq_zero_lem_1449 X _ (subset_of_complex_lem_7 hclosed) aux_sym_8036 ?_
  intro f hf f' hf' hff'
  obtain ⟨k, F, hF, -, rfl⟩ := mvpoly_complex_iff_lem_14.mp hf
  obtain ⟨k', G, hG, -, rfl⟩ := mvpoly_complex_iff_lem_14.mp hf'
  have hFG : F * G ∈ P := by
    rw [← h_step_40528, eval_iff_of_mvpoly_complex_lem_9 (hF.mul hG)]
    intro τ hτ _
    simpa using hff' τ hτ
  rcases h_step_50477.mem_or_mem hFG with h | h
  · exact Or.inl fun τ hτ => (eval_iff_of_mvpoly_ideal_lem.mp hτ).2 F h k hF
  · exact Or.inr fun τ hτ => (eval_iff_of_mvpoly_ideal_lem.mp hτ).2 G h k' hG

end Model

end aux_sym_9078.F

theorem aux_sym_9078.F.aux_lem_9893 : aux_sym_9078.F.AuxNs452 := by
  intro A κ _ X θ 𝒯 hM
  exact ⟨fun Y hYX hY hirr => aux_sym_9078.F.aux_eq_zero_lem_1449 X Y hYX hY hirr, fun c₀ =>
    ⟨fun W hW hc => aux_sym_9078.F.mvpoly_prod_eq_of_finset_lem hM c₀ hW hc, fun P hP => aux_sym_9078.F.mvpoly_complex_ne_zero_of_ideal_lem_5 hM c₀ P hP⟩⟩
