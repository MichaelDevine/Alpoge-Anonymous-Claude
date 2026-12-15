import Mathlib
import Proofs.ArtinGalois.MatrixLinearNs2372Closed2
set_option autoImplicit false

namespace MatrixLinearNs2372.F
open MvPolynomial

section
variable {κ : Type}

private theorem mvpoly_poly_eq_lem_864 {F : MvPolynomial κ ℂ} {k : ℕ} (hF : F.IsHomogeneous k)
    (s : ℂ) (y : κ → ℂ) : eval (s • y) F = s ^ k * eval y F := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hk : ∑ i ∈ d.support, d i = k := by
    rw [← hF (mem_support_iff.mp hd), Finsupp.weight_apply]
    simp_rw [smul_eq_mul, Finsupp.sum, Pi.one_apply, mul_one]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    hk]
  ring

private theorem coeff_mem_of_mvpoly_poly_lem_42 (q : MvPolynomial κ ℤ) (m : κ →₀ ℕ) :
    (map (Int.castRingHom ℂ) q).coeff m ∈ Set.range ((↑) : ℤ → ℂ) := by
  rw [coeff_map]
  exact ⟨_, rfl⟩

private theorem matrix_linear_eq_zero_of_mvpoly_poly_lem_46 {K : Set ℂ} {x : κ → ℂ} {Q : MvPolynomial κ ℂ}
    (hQ : Q ∈ IsMvpolyPolyIdealEqZeroPred2 K x) : eval x Q = 0 := by
  have hle : IsMvpolyPolyIdealEqZeroPred2 K x ≤ RingHom.ker (eval x) :=
    Ideal.span_le.mpr fun P hP => RingHom.mem_ker.mpr hP.2
  exact RingHom.mem_ker.mp (hle hQ)

private theorem matrix_linear_le_lem_2190 (K : Subfield ℂ) (hK : IsAlgClosed K) :
    AlgebraicNumbers ≤ K := by
  intro z hz
  have h_step_hyp_31988 : z ∈ algebraicClosure ℚ ℂ := hz
  have h_mem_hyp_3330 : IsIntegral K z := (mem_algebraicClosure_iff'.mp h_step_hyp_31988).tower_top
  obtain ⟨y, hy⟩ := minpoly.mem_range_of_degree_eq_one K z
    (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible h_mem_hyp_3330))
  rw [← hy]
  exact y.2

end

section
variable {A κ : Type} {X : Set A} {θ : A → κ → ℂ}

private theorem mvpoly_poly_ne_zero_lem_198 {c₀ : κ} {τ : A} (h : θ τ c₀ ≠ 0) : θ τ = θ τ c₀ • linear_recurrence_le_lem θ c₀ τ := by
  funext c
  simp [linear_recurrence_le_lem, mul_div_cancel₀ _ h]

private theorem matrix_linear_eq_zero_of_mvpoly_poly_lem_104 {c₀ : κ} {τ : A} (h : θ τ c₀ ≠ 0) {F : MvPolynomial κ ℂ} {k : ℕ}
    (hF : F.IsHomogeneous k) (hτ : eval (θ τ) F = 0) : eval (linear_recurrence_le_lem θ c₀ τ) F = 0 := by
  rw [mvpoly_poly_ne_zero_lem_198 h, mvpoly_poly_eq_lem_864 hF] at hτ
  exact (mul_eq_zero.mp hτ).resolve_left (pow_ne_zero _ h)

private theorem matrix_linear_eq_zero_of_mvpoly_poly_lem_84 {c₀ : κ} {τ : A} (h : θ τ c₀ ≠ 0) {F : MvPolynomial κ ℂ}
    {k : ℕ} (hF : F.IsHomogeneous k) (hτ : eval (linear_recurrence_le_lem θ c₀ τ) F = 0) : eval (θ τ) F = 0 := by
  rw [mvpoly_poly_ne_zero_lem_198 h, mvpoly_poly_eq_lem_864 hF, hτ, mul_zero]

end

section
variable {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)}

private theorem IdealPrimeStruct24 (hK2 : CoreArithmeticNs234) (hG : MvpolyPolyIdealStruct104) (hM : ArtinGaloisNs80 X θ 𝒯) {W : Set A}
    {K : Set ℂ} (hW : Subvariety X (polynomial_rings_iff_lem_218 θ) W) (hKc : K.Countable) : ∃ p ∈ W, W ⊆ core_arithmetic_eq_lem_236 X θ K p := by
  have h_eq_hyp_8822 : W ⊆ X := by
    obtain ⟨⟨T₀, -, h_step_hyp_38784⟩, -⟩ := hW
    rw [h_step_hyp_38784]
    exact fun τ h => h.1
  obtain ⟨τ₀, h_step_hyp_15398⟩ := hW.2.1
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp (hM.ne τ₀ (h_eq_hyp_8822 h_step_hyp_15398))
  obtain ⟨hB, hC⟩ := (hK2 A κ X θ 𝒯 hM).2 c₀
  obtain ⟨hprime, h_step_hyp_52662, T, hT, h_step_hyp_15638⟩ := hB W hW ⟨τ₀, h_step_hyp_15398, hc₀⟩
  obtain ⟨x, hx, hgen⟩ := hG κ (mvpolyPolyIdealDef_66 θ c₀ W) (K ∪ Set.range ((↑) : ℤ → ℂ)) hprime
    (hKc.union (Set.countable_range _))
  have h_step_hyp_16180 : ∏ i ∈ T, x i ≠ 0 := by
    intro h0
    refine h_step_hyp_15638 (hgen _ (fun m => Or.inr ?_) ?_)
    · have mvpoly_poly_coeff_eq_lem_106 : (∏ i ∈ T, MvPolynomial.X i : MvPolynomial κ ℂ) =
          map (Int.castRingHom ℂ) (∏ i ∈ T, MvPolynomial.X i) := by
        simp [map_prod]
      rw [mvpoly_poly_coeff_eq_lem_106]
      exact coeff_mem_of_mvpoly_poly_lem_42 _ m
    · simp only [map_prod, eval_X]
      exact h0
  have h_le_hyp_4652 : mvpolyPolyIdealDef_66 θ c₀ X ≤ mvpolyPolyIdealDef_66 θ c₀ W :=
    vanishingIdeal_anti_mono (Set.image_mono fun τ h => ⟨h_eq_hyp_8822 h.1, h.2⟩)
  obtain ⟨p, hp, hpc, hpx⟩ := (hC _ h_le_hyp_4652).1 x hx ⟨T, hT, h_step_hyp_16180⟩
  rw [h_step_hyp_52662] at hp
  refine ⟨p, hp, fun σ hσ => ⟨h_eq_hyp_8822 hσ, ?_⟩⟩
  rintro f ⟨k, F, hF, h_step_hyp_24142, rfl⟩ hfp
  have h_ne_zero_hyp_1302 : eval x F = 0 := hpx ▸ matrix_linear_eq_zero_of_mvpoly_poly_lem_104 hpc hF hfp
  rw [← h_step_hyp_52662] at hσ
  exact hσ.2 F (hgen F (fun m => Or.inl (h_step_hyp_24142 m)) h_ne_zero_hyp_1302) k hF

private theorem matrix_linear_prop_lem_518 (hK1 : CoreArithmeticNs124) (hK2 : CoreArithmeticNs234) (h_le_hyp_3118 : ArtinGaloisStruct496) (hP1 : PolynomialRingsNs244)
    (hM : ArtinGaloisNs80 X θ 𝒯) (hX : IsMvpolyPolySubmoduleEqZeroPred θ AlgebraicNumbers X) (K : Subfield ℂ) (hK : IsAlgClosed K) {p : A}
    (hp : p ∈ X) {c₀ : κ} (hc₀ : θ p c₀ ≠ 0) :
    Subvariety X (polynomial_rings_iff_lem_218 θ) (core_arithmetic_eq_lem_236 X θ K p) ∧ mvpolyPolyIdealDef_66 θ c₀ (core_arithmetic_eq_lem_236 X θ K p) = IsMvpolyPolyIdealEqZeroPred2 K (linear_recurrence_le_lem θ c₀ p) ∧
      ∀ r, r ≤ dim X (polynomial_rings_iff_lem_218 θ) (core_arithmetic_eq_lem_236 X θ K p) ↔
        ∃ j : Fin r → κ, AlgebraicIndependent K (linear_recurrence_le_lem θ c₀ p ∘ j) := by
  have hprime : (IsMvpolyPolyIdealEqZeroPred2 K (linear_recurrence_le_lem θ c₀ p)).IsPrime := (hP1 κ K (linear_recurrence_le_lem θ c₀ p)).1 hK
  have matrix_linear_le_lem_796 : linear_recurrence_le_lem θ c₀ p c₀ = 1 := div_self hc₀
  have hsub : (MvPolynomial.X c₀ - 1 : MvPolynomial κ ℂ) ∈ IsMvpolyPolyIdealEqZeroPred2 K (linear_recurrence_le_lem θ c₀ p) := by
    refine Ideal.subset_span ⟨fun m => ?_, by simp [matrix_linear_le_lem_796]⟩
    have mvpoly_poly_coeff_eq_lem_106 : (MvPolynomial.X c₀ - 1 : MvPolynomial κ ℂ) =
        map (Int.castRingHom ℂ) (MvPolynomial.X c₀ - 1) := by
      simp
    obtain ⟨n, hn⟩ := mvpoly_poly_coeff_eq_lem_106 ▸ coeff_mem_of_mvpoly_poly_lem_42 (MvPolynomial.X c₀ - 1) m
    rw [← hn]
    exact intCast_mem K n
  have h_step_hyp_23232 : IsAbsMvpolyPolyEqZeroPred X θ (IsMvpolyPolyIdealEqZeroPred2 K (linear_recurrence_le_lem θ c₀ p)) = core_arithmetic_eq_lem_236 X θ K p := by
    ext τ
    constructor
    · rintro ⟨hτ, hQ⟩
      refine ⟨hτ, ?_⟩
      rintro f ⟨k, F, hF, h_step_hyp_24142, rfl⟩ hfp
      exact hQ F (Ideal.subset_span ⟨h_step_hyp_24142, matrix_linear_eq_zero_of_mvpoly_poly_lem_104 hc₀ hF hfp⟩) k hF
    · rintro ⟨hτ, hloc⟩
      refine ⟨hτ, fun Q hQ k h_coeff_mem_hyp_6 => ?_⟩
      refine Submodule.span_induction (p := fun Q _ => eval (θ τ) Q = 0) ?_ ?_ ?_ ?_
        ((hP1 κ K (linear_recurrence_le_lem θ c₀ p)).2.1 Q hQ k h_coeff_mem_hyp_6)
      · rintro F ⟨hF, h_step_hyp_24142, h_ne_zero_hyp_1302⟩
        exact hloc (fun σ => eval (θ σ) F) ⟨k, F, hF, h_step_hyp_24142, rfl⟩ (matrix_linear_eq_zero_of_mvpoly_poly_lem_84 hc₀ hF h_ne_zero_hyp_1302)
      · simp
      · intro a b _ _ ha hb
        simp [ha, hb]
      · intro a b _ hb
        simp [smul_eval, hb]
  have hT : ∃ T ∈ 𝒯, ∏ i ∈ T, (MvPolynomial.X i : MvPolynomial κ ℂ) ∉ IsMvpolyPolyIdealEqZeroPred2 K (linear_recurrence_le_lem θ c₀ p) := by
    obtain ⟨T, hT, h_ne_zero_hyp_318⟩ := hM.polynomial_rings_prop_of_mvpoly_poly_lem_412 p hp
    refine ⟨T, hT, fun hmem => ?_⟩
    have h0 := matrix_linear_eq_zero_of_mvpoly_poly_lem_46 hmem
    simp only [map_prod, eval_X] at h0
    obtain ⟨i, hi, hxi⟩ := Finset.prod_eq_zero_iff.mp h0
    have h_step_hyp_50174 : θ p i / θ p c₀ = 0 := hxi
    exact Finset.prod_ne_zero_iff.mp h_ne_zero_hyp_318 i hi ((div_eq_zero_iff.mp h_step_hyp_50174).resolve_right hc₀)
  have h_log_le_hyp_1170 : mvpolyPolyIdealDef_66 θ c₀ X ≤ IsMvpolyPolyIdealEqZeroPred2 K (linear_recurrence_le_lem θ c₀ p) := by
    intro Q hQ
    have h_eq_hyp_7032 : ∀ τ ∈ X, θ τ c₀ ≠ 0 → eval (linear_recurrence_le_lem θ c₀ τ) Q = 0 := fun τ hτ h_eq_hyp_2388 =>
      (mem_vanishingIdeal_iff.mp hQ) _ ⟨τ, ⟨hτ, h_eq_hyp_2388⟩, rfl⟩
    let H : MvPolynomial κ ℂ := MvPolynomial.X c₀ * ∑ i ∈ Finset.range (Q.totalDegree + 1),
      homogeneousComponent i Q * MvPolynomial.X c₀ ^ (Q.totalDegree - i)
    have hH : H.IsHomogeneous (Q.totalDegree + 1) := by
      rw [add_comm]
      refine (isHomogeneous_X ℂ c₀).mul (IsHomogeneous.sum _ _ _ fun i hi => ?_)
      have hi' : i + (Q.totalDegree - i) = Q.totalDegree :=
        Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      simpa [hi'] using (homogeneousComponent_isHomogeneous i Q).mul
        (isHomogeneous_X_pow (R := ℂ) c₀ (Q.totalDegree - i))
    have h_matrix_mem_hyp_2 : ∀ y : κ → ℂ, y c₀ = 1 → eval y H = eval y Q := by
      intro y hy
      conv_rhs => rw [← sum_homogeneousComponent Q]
      simp [H, hy]
    have h_cont_hyp_184 : ∀ τ ∈ X, eval (θ τ) H = 0 := by
      intro τ hτ
      by_cases h_eq_hyp_2388 : θ τ c₀ = 0
      · simp [H, h_eq_hyp_2388]
      · exact matrix_linear_eq_zero_of_mvpoly_poly_lem_84 h_eq_hyp_2388 hH
          ((h_matrix_mem_hyp_2 (linear_recurrence_le_lem θ c₀ τ) (div_self h_eq_hyp_2388)).trans (h_eq_hyp_7032 τ hτ h_eq_hyp_2388))
    have h_mem_hyp_2484 : H ∈ IsMvpolyPolyIdealEqZeroPred2 K (linear_recurrence_le_lem θ c₀ p) := by
      refine Submodule.span_induction (p := fun F _ => F ∈ IsMvpolyPolyIdealEqZeroPred2 K (linear_recurrence_le_lem θ c₀ p)) ?_ ?_ ?_ ?_
        (hX (Q.totalDegree + 1) H hH h_cont_hyp_184)
      · rintro F ⟨hF, h_step_hyp_14300, h_mem_hyp_3392⟩
        exact Ideal.subset_span ⟨fun m => matrix_linear_le_lem_2190 K hK (h_step_hyp_14300 m),
          matrix_linear_eq_zero_of_mvpoly_poly_lem_104 hc₀ hF (h_mem_hyp_3392 p hp)⟩
      · exact zero_mem _
      · intro a b _ _ ha hb
        exact add_mem ha hb
      · intro a b _ hb
        rw [smul_eq_C_mul]
        exact Ideal.mul_mem_left _ _ hb
    have artin_galois_eq_lem_782 : Ideal.Quotient.mk (IsMvpolyPolyIdealEqZeroPred2 K (linear_recurrence_le_lem θ c₀ p)) (MvPolynomial.X c₀) = 1 := by
      rw [Ideal.Quotient.eq.mpr hsub, map_one]
    have h_ideal_hyp_20 : Ideal.Quotient.mk (IsMvpolyPolyIdealEqZeroPred2 K (linear_recurrence_le_lem θ c₀ p)) H =
        Ideal.Quotient.mk (IsMvpolyPolyIdealEqZeroPred2 K (linear_recurrence_le_lem θ c₀ p)) Q := by
      conv_rhs => rw [← sum_homogeneousComponent Q]
      simp [H, artin_galois_eq_lem_782]
    rw [← Ideal.Quotient.eq_zero_iff_mem] at h_mem_hyp_2484 ⊢
    rw [← h_ideal_hyp_20]
    exact h_mem_hyp_2484
  obtain ⟨-, hC⟩ := (hK2 A κ X θ 𝒯 hM).2 c₀
  obtain ⟨artin_galois_eq_lem_4258, h_step_hyp_45892⟩ := (hC _ h_log_le_hyp_1170).2 hprime hT
  rw [h_step_hyp_23232] at artin_galois_eq_lem_4258 h_step_hyp_45892
  refine ⟨artin_galois_eq_lem_4258, h_step_hyp_45892, fun r => ?_⟩
  rw [(h_le_hyp_3118 A κ X θ 𝒯 hM).2 _ c₀ artin_galois_eq_lem_4258 ⟨p, ⟨hp, fun _ _ h => h⟩, hc₀⟩, h_step_hyp_45892,
    (hK1 κ _ hprime).1 r]
  exact exists_congr fun j => (hP1 κ K (linear_recurrence_le_lem θ c₀ p)).2.2 r j

end
end MatrixLinearNs2372.F

theorem MatrixLinearNs2372.F.matrix_linear_eq_lem_11892 : MatrixLinearNs2372.F.CoreArithmeticNs124 → MatrixLinearNs2372.F.CoreArithmeticNs234 → MatrixLinearNs2372.F.ArtinGaloisStruct496 → MatrixLinearNs2372.F.PolynomialRingsNs244 → MatrixLinearNs2372.F.MvpolyPolyIdealStruct104 → MatrixLinearNs2372.F.BinaryPolynomial := by
  intro hK1 hK2 h_le_hyp_3118 hP1 hG A κ _ X θ 𝒯 hM
  refine ⟨fun W K hW hKc => IdealPrimeStruct24 hK2 hG hM hW hKc, fun hX K hK p hp => ?_⟩
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp (hM.ne p hp)
  exact ⟨(matrix_linear_prop_lem_518 hK1 hK2 h_le_hyp_3118 hP1 hM hX K hK hp hc₀).1, fun c₁ hc₁ =>
    (matrix_linear_prop_lem_518 hK1 hK2 h_le_hyp_3118 hP1 hM hX K hK hp hc₁).2⟩
