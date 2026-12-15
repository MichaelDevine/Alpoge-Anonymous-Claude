import Mathlib
import Proofs.ArtinGalois.MatrixLinearNs2372Closed2
set_option autoImplicit false

open MvPolynomial

namespace CoreArithmeticNs1418.WittSubspaceNs26
open MatrixLinearNs2372.F

lemma coeff_mem_of_mvpoly_poly_lem_40 {κ : Type} {K : Subfield ℂ} {P Q : MvPolynomial κ ℂ}
    (hP : ∀ m, P.coeff m ∈ K) (hQ : ∀ m, Q.coeff m ∈ K) (m : κ →₀ ℕ) : (P * Q).coeff m ∈ K := by
  classical
  rw [coeff_mul]
  exact sum_mem fun _ _ => mul_mem (hP _) (hQ _)

lemma coeff_prod_mem_of_mvpoly_poly_lem {κ ι : Type} {K : Subfield ℂ} (s : Finset ι)
    (f : ι → MvPolynomial κ ℂ) (hf : ∀ i ∈ s, ∀ m, (f i).coeff m ∈ K) (m : κ →₀ ℕ) :
    (∏ i ∈ s, f i).coeff m ∈ K := by
  classical
  exact Finset.prod_induction f (fun P => ∀ m, P.coeff m ∈ K)
    (fun _ _ ha hb => coeff_mem_of_mvpoly_poly_lem_40 ha hb)
    (fun n => by rw [coeff_one]; split_ifs; exacts [one_mem _, zero_mem _]) hf m

lemma mvpoly_poly_coeff_mem_lem_50 {κ : Type} (K : Subfield ℂ) (i : κ) (m : κ →₀ ℕ) :
    (X i : MvPolynomial κ ℂ).coeff m ∈ K := by
  classical
  rw [X, coeff_monomial]
  split_ifs
  exacts [one_mem _, zero_mem _]

lemma mvpoly_poly_eq_lem_336 {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) (a : ℂ) (y : κ → ℂ) :
    eval (fun i => a * y i) P = a ^ k * eval y P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdk : ∑ i ∈ d.support, d i = k := by
    rw [← hP (Finsupp.mem_support_iff.mp hd)]
    simp [Finsupp.weight_apply, Finsupp.sum]
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hdk]
  ring

lemma schemes_curves_iff_of_mvpoly_poly_lem_4 {A κ : Type} {θ : A → κ → ℂ} {c₀ : κ} {τ : A}
    {P : MvPolynomial κ ℂ} {k : ℕ} (hP : P.IsHomogeneous k) (hc₀ : θ τ c₀ ≠ 0) :
    eval (linear_recurrence_le_lem θ c₀ τ) P = 0 ↔ eval (θ τ) P = 0 := by
  have h : linear_recurrence_le_lem θ c₀ τ = fun c => (θ τ c₀)⁻¹ * θ τ c := by
    funext c
    simp [linear_recurrence_le_lem, div_eq_inv_mul]
  rw [h, mvpoly_poly_eq_lem_336 hP, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero hc₀))]

lemma schemes_curves_eq_lem_1602 {A κ : Type} {θ : A → κ → ℂ} {c₀ : κ} {τ : A} (hc₀ : θ τ c₀ ≠ 0)
    (a b : κ) : linear_recurrence_le_lem θ c₀ τ b / linear_recurrence_le_lem θ c₀ τ a = θ τ b / θ τ a :=
  div_div_div_cancel_right₀ hc₀ _ _

lemma schemes_curves_prop_lem_194 {κ : Type} {E : Subfield ℂ} {d : ℕ} {x y : κ → ℂ}
    (h : ∀ a b, y b / y a = x b / x a) (hx : PolynomialRingsDegreesNs E d x) : PolynomialRingsDegreesNs E d y := by
  obtain ⟨L, hL, hd, hmem⟩ := hx
  exact ⟨L, hL, hd, fun a b => h a b ▸ hmem a b⟩

lemma mvpoly_poly_coeff_exists_lem_36 {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {S : Set A} {p : A}
    (hS : Closed2 X (IsMvpolyPolyCoeffExistsPred32 θ AlgebraicNumbers) S) (hp : p ∈ X) (hpS : p ∉ S) :
    ∃ F : MvPolynomial κ ℂ, (∃ m, F.IsHomogeneous m) ∧ (∀ n, F.coeff n ∈ AlgebraicNumbers) ∧
      (∀ τ ∈ S, eval (θ τ) F = 0) ∧ eval (θ p) F ≠ 0 := by
  obtain ⟨T, hT, rfl⟩ := hS
  have hf : ∃ f ∈ T, f p ≠ 0 := by
    by_contra h
    exact hpS ⟨hp, fun f hf => not_not.mp fun hfp => h ⟨f, hf, hfp⟩⟩
  obtain ⟨f, h_prime_spectrum_val_lt_hyp, hfp⟩ := hf
  obtain ⟨m, F, h_eq_hyp_198, hFc, rfl⟩ := hT h_prime_spectrum_val_lt_hyp
  exact ⟨F, ⟨m, h_eq_hyp_198⟩, hFc, fun τ hτ => hτ.2 _ h_prime_spectrum_val_lt_hyp, hfp⟩

lemma schemes_curves_eq_lem_3608 : IsAlgClosed AlgebraicNumbers :=
  IsAlgClosure.isAlgClosed (R := ℚ) (K := algebraicClosure ℚ ℂ)

theorem finrank_exists_lem_66 (hK2 : CoreArithmeticNs234) (h_mvpoly_poly_eq_hyp_2 : PolynomialRingsNs1298) (hP2 : BinaryPolynomial) {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {𝒯 PolynomialRingsNs272 sp CoreArithmeticNs2664 ζ}
    (hM : ArtinGaloisNs80 X θ 𝒯) (hSp : Spec X θ PolynomialRingsNs272 sp CoreArithmeticNs2664 ζ) {n B d : ℕ} (h_eq_hyp_9468 : ∀ p ∈ X, PolynomialRingsDegreesNs ⊥ n (θ p) → ∃ N ≤ B, CoreArithmeticNs2664 (sp p) N)
    {E : Subfield ℂ} (he : ∀ (x : κ → ℂ) (c₀ : κ) (G : MvPolynomial κ ℂ), x c₀ = 1 → PolynomialRingsDegreesNs E d x → (∀ m, G.coeff m ∈ AlgebraicNumbers) →
      eval x G ≠ 0 → ∃ x' ∈ zeroLocus ℂ (IsMvpolyPolyIdealEqZeroPred2 AlgebraicNumbers x), eval x' G ≠ 0 ∧ PolynomialRingsDegreesNs ⊥ n x') {p : A} (hp : p ∈ X)
    (IsPolyCoeffNatDegLePred6 : PolynomialRingsDegreesNs E d (θ p)) : ∃ N ≤ B, CoreArithmeticNs2664 (sp p) N := by
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, θ p c₀ ≠ 0 := by
    by_contra h
    exact hM.ne p hp (funext fun c => not_not.mp fun hc => h ⟨c, hc⟩)
  set 𝒮 : Set (Set A) := {S | PolynomialRingsNs272 S ∧ (∃ N ≤ B, CoreArithmeticNs2664 S N) ∧ p ∉ S}
  have hfin : 𝒮.Finite := by
    refine ((Set.finite_le_nat (B)).biUnion fun N _ => hSp.fin N).subset ?_
    rintro S ⟨hS, ⟨N, hN, h_le_hyp_9800⟩, -⟩
    exact Set.mem_iUnion₂.mpr ⟨N, hN, hS, h_le_hyp_9800⟩
  have hF : ∀ S ∈ 𝒮, ∃ F : MvPolynomial κ ℂ, (∃ m, F.IsHomogeneous m) ∧
      (∀ n, F.coeff n ∈ AlgebraicNumbers) ∧ (∀ τ ∈ S, eval (θ τ) F = 0) ∧ eval (θ p) F ≠ 0 := by
    rintro S ⟨hS, -, hpS⟩
    obtain ⟨hsub, h_step_hyp_50860⟩ := hSp.sub S hS
    exact mvpoly_poly_coeff_exists_lem_36 (((h_mvpoly_poly_eq_hyp_2 A κ X θ).1 S hsub.1).2.1 _ h_step_hyp_50860) hp hpS
  choose! F h_eq_hyp_198 hFc h_step_hyp_10432 h_step_hyp_38824 using hF
  obtain ⟨T, h_step_hyp_48556, h_prime_mem_hyp_6⟩ := hM.polynomial_rings_prop_of_mvpoly_poly_lem_412 p hp
  set G : MvPolynomial κ ℂ := (∏ i ∈ T, MvPolynomial.X i) * ∏ S ∈ hfin.toFinset, F S with hG
  have h_cont_hyp_150 : ∀ n, G.coeff n ∈ AlgebraicNumbers :=
    coeff_mem_of_mvpoly_poly_lem_40
      (coeff_prod_mem_of_mvpoly_poly_lem _ _ fun i _ => mvpoly_poly_coeff_mem_lem_50 _ i)
      (coeff_prod_mem_of_mvpoly_poly_lem _ _ fun S hS => hFc S (hfin.mem_toFinset.mp hS))
  have h_step_hyp_17610 : ∀ y : κ → ℂ,
      eval y G = (∏ i ∈ T, y i) * ∏ S ∈ hfin.toFinset, eval y (F S) := by
    intro y
    simp [hG, map_prod]
  set x := linear_recurrence_le_lem θ c₀ p
  have hx₀ : x c₀ = 1 := div_self hc₀
  have h_step_hyp_62416 : PolynomialRingsDegreesNs E d x :=
    schemes_curves_prop_lem_194 (fun a b => schemes_curves_eq_lem_1602 hc₀ a b) IsPolyCoeffNatDegLePred6
  have h_ne_zero_hyp_1812 : eval x G ≠ 0 := by
    rw [h_step_hyp_17610]
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun S hS => ?_)
    · refine Finset.prod_ne_zero_iff.mpr fun i hi => div_ne_zero ?_ hc₀
      exact Finset.prod_ne_zero_iff.mp h_prime_mem_hyp_6 i hi
    · obtain ⟨m, hm⟩ := h_eq_hyp_198 S (hfin.mem_toFinset.mp hS)
      exact fun h => h_step_hyp_38824 S (hfin.mem_toFinset.mp hS) ((schemes_curves_iff_of_mvpoly_poly_lem_4 hm hc₀).1 h)
  obtain ⟨x', h_step_hyp_28574, h_step_hyp_54088, h_finrank_le_hyp_42⟩ := he x c₀ G hx₀ h_step_hyp_62416 h_cont_hyp_150 h_ne_zero_hyp_1812
  rw [h_step_hyp_17610] at h_step_hyp_54088
  have := schemes_curves_eq_lem_3608
  have h_step_hyp_9162 : IsMvpolyPolySubmoduleEqZeroPred θ AlgebraicNumbers X := (hSp.sub X hSp.top).2
  have hle : mvpolyPolyIdealDef_66 θ c₀ X ≤ IsMvpolyPolyIdealEqZeroPred2 AlgebraicNumbers x :=
    le_trans (vanishingIdeal_anti_mono (Set.image_mono fun τ hτ => ⟨hτ.1.1, hτ.2⟩))
      (le_of_eq (((hP2 A κ X θ 𝒯 hM).2 h_step_hyp_9162 AlgebraicNumbers inferInstance p hp).2 c₀ hc₀).1)
  obtain ⟨p', h_step_hyp_39568, h_step_hyp_38328, h_step_hyp_24148⟩ :=
    (((hK2 A κ X θ 𝒯 hM).2 c₀).2 _ hle).1 x' h_step_hyp_28574 ⟨T, h_step_hyp_48556, left_ne_zero_of_mul h_step_hyp_54088⟩
  have h_mem_hyp_2056 : p' ∈ X := h_step_hyp_39568.1
  have h_mem_hyp_284 : p' ∈ sp p := by
    obtain ⟨⟨h_step_hyp_20756, h_step_hyp_34960⟩, -⟩ := hSp.least p hp
    obtain ⟨hsub, h_step_hyp_50860⟩ := hSp.sub _ h_step_hyp_20756
    obtain ⟨T', hT', h_step_hyp_51482⟩ := ((h_mvpoly_poly_eq_hyp_2 A κ X θ).1 _ hsub.1).2.1 _ h_step_hyp_50860
    rw [h_step_hyp_51482] at h_step_hyp_34960 ⊢
    refine ⟨h_mem_hyp_2056, fun f hf => ?_⟩
    obtain ⟨m, P, h_step_hyp_40060, hPc, rfl⟩ := hT' hf
    have hPx : eval x P = 0 := (schemes_curves_iff_of_mvpoly_poly_lem_4 h_step_hyp_40060 hc₀).2 (h_step_hyp_34960.2 _ hf)
    exact h_step_hyp_39568.2 P (Ideal.subset_span ⟨hPc, hPx⟩) m h_step_hyp_40060
  have h_step_hyp_30492 : PolynomialRingsDegreesNs ⊥ n (θ p') :=
    schemes_curves_prop_lem_194 (fun a b => by rw [← h_step_hyp_24148, schemes_curves_eq_lem_1602 h_step_hyp_38328]) h_finrank_le_hyp_42
  obtain ⟨N, hN, h_step_hyp_42544⟩ := h_eq_hyp_9468 p' h_mem_hyp_2056 h_step_hyp_30492
  have h_mem_hyp_562 : p ∈ sp p' := by
    by_contra hpn
    have hmem : sp p' ∈ 𝒮 := ⟨(hSp.least p' h_mem_hyp_2056).1.1, ⟨N, hN, h_step_hyp_42544⟩, hpn⟩
    obtain ⟨m, hm⟩ := h_eq_hyp_198 _ hmem
    have hz : eval x' (F (sp p')) = 0 := by
      rw [← h_step_hyp_24148]
      exact (schemes_curves_iff_of_mvpoly_poly_lem_4 hm h_step_hyp_38328).2 (h_step_hyp_10432 _ hmem p' (hSp.least p' h_mem_hyp_2056).1.2)
    exact right_ne_zero_of_mul h_step_hyp_54088 (Finset.prod_eq_zero (hfin.mem_toFinset.mpr hmem) hz)
  have mvpoly_poly_submodule_exists_lem_6 : sp p' = sp p :=
    le_antisymm ((hSp.least p' h_mem_hyp_2056).2 ⟨(hSp.least p hp).1.1, h_mem_hyp_284⟩)
      ((hSp.least p hp).2 ⟨(hSp.least p' h_mem_hyp_2056).1.1, h_mem_hyp_562⟩)
  exact ⟨N, hN, mvpoly_poly_submodule_exists_lem_6 ▸ h_step_hyp_42544⟩

end CoreArithmeticNs1418.WittSubspaceNs26
