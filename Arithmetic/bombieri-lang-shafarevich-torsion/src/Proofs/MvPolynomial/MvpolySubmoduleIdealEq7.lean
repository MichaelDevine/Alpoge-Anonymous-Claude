import Mathlib
import Proofs.Scheme.SchemeIntermediateFieldMvpoly
set_option autoImplicit false

namespace aux_sym_9078.F
open MvPolynomial

section
variable {κ : Type}

private theorem eval_eq_lem_43 {F : MvPolynomial κ ℂ} {k : ℕ} (hF : F.IsHomogeneous k)
    (s : ℂ) (y : κ → ℂ) : eval (s • y) F = s ^ k * eval y F := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hk : ∑ i ∈ d.support, d i = k := by
    rw [← hF (mem_support_iff.mp hd), Finsupp.weight_apply]
    simp_rw [smul_eq_mul, Finsupp.sum, Pi.one_apply, mul_one]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    hk]
  ring

private theorem complex_coeff_mem_of_mvpoly_lem (q : MvPolynomial κ ℤ) (m : κ →₀ ℕ) :
    (map (Int.castRingHom ℂ) q).coeff m ∈ Set.range ((↑) : ℤ → ℂ) := by
  rw [coeff_map]
  exact ⟨_, rfl⟩

private theorem eval_eq_zero_of_mvpoly_complex_lem_11 {K : Set ℂ} {x : κ → ℂ} {Q : MvPolynomial κ ℂ}
    (hQ : Q ∈ mvpolyIdealComplexDef_8 K x) : eval x Q = 0 := by
  have hle : mvpolyIdealComplexDef_8 K x ≤ RingHom.ker (eval x) :=
    Ideal.span_le.mpr fun P hP => RingHom.mem_ker.mpr hP.2
  exact RingHom.mem_ker.mp (hle hQ)

private theorem le_of_subfield_complex_lem_5 (K : Subfield ℂ) (hK : IsAlgClosed K) :
    aux_sym_4014 ≤ K := by
  intro z hz
  have h_step_28206 : z ∈ algebraicClosure ℚ ℂ := hz
  have h_step_43403 : IsIntegral K z := (mem_algebraicClosure_iff'.mp h_step_28206).tower_top
  obtain ⟨y, hy⟩ := minpoly.mem_range_of_degree_eq_one K z
    (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible h_step_43403))
  rw [← hy]
  exact y.2

end

section
variable {A κ : Type} {X : Set A} {θ : A → κ → ℂ}

private theorem aux_eq_lem_10760 {c₀ : κ} {τ : A} (h : θ τ c₀ ≠ 0) : θ τ = θ τ c₀ • aux_sym_138 θ c₀ τ := by
  funext c
  simp [aux_sym_138, mul_div_cancel₀ _ h]

private theorem eval_eq_zero_of_mvpoly_complex_lem_26 {c₀ : κ} {τ : A} (h : θ τ c₀ ≠ 0) {F : MvPolynomial κ ℂ} {k : ℕ}
    (hF : F.IsHomogeneous k) (hτ : eval (θ τ) F = 0) : eval (aux_sym_138 θ c₀ τ) F = 0 := by
  rw [aux_eq_lem_10760 h, eval_eq_lem_43 hF] at hτ
  exact (mul_eq_zero.mp hτ).resolve_left (pow_ne_zero _ h)

private theorem eval_eq_zero_of_mvpoly_complex_lem_21 {c₀ : κ} {τ : A} (h : θ τ c₀ ≠ 0) {F : MvPolynomial κ ℂ}
    {k : ℕ} (hF : F.IsHomogeneous k) (hτ : eval (aux_sym_138 θ c₀ τ) F = 0) : eval (θ τ) F = 0 := by
  rw [aux_eq_lem_10760 h, eval_eq_lem_43 hF, hτ, mul_zero]

end

section
variable {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)}

private theorem aux_lem_15065 (hK2 : AuxNs452) (hG : mvpolyIdealComplexDef_41) (hM : AuxNs400 X θ 𝒯) {W : Set A}
    {K : Set ℂ} (hW : auxDef_14139 X (aux_sym_4243 θ) W) (hKc : K.Countable) : ∃ p ∈ W, W ⊆ aux_decl_367 X θ K p := by
  have h_step_50407 : W ⊆ X := by
    obtain ⟨⟨T₀, -, h_step_34266⟩, -⟩ := hW
    rw [h_step_34266]
    exact fun τ h => h.1
  obtain ⟨τ₀, h_step_13602⟩ := hW.2.1
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp (hM.ne τ₀ (h_step_50407 h_step_13602))
  obtain ⟨hB, hC⟩ := (hK2 A κ X θ 𝒯 hM).2 c₀
  obtain ⟨hprime, h_step_46627, T, hT, h_step_13802⟩ := hB W hW ⟨τ₀, h_step_13602, hc₀⟩
  obtain ⟨x, hx, hgen⟩ := hG κ (aux_sym_3151 θ c₀ W) (K ∪ Set.range ((↑) : ℤ → ℂ)) hprime
    (hKc.union (Set.countable_range _))
  have h_step_14262 : ∏ i ∈ T, x i ≠ 0 := by
    intro h0
    refine h_step_13802 (hgen _ (fun m => Or.inr ?_) ?_)
    · have aux_sym_5060 : (∏ i ∈ T, MvPolynomial.X i : MvPolynomial κ ℂ) =
          map (Int.castRingHom ℂ) (∏ i ∈ T, MvPolynomial.X i) := by
        simp [map_prod]
      rw [aux_sym_5060]
      exact complex_coeff_mem_of_mvpoly_lem _ m
    · simp only [map_prod, eval_X]
      exact h0
  have h_step_16836 : aux_sym_3151 θ c₀ X ≤ aux_sym_3151 θ c₀ W :=
    vanishingIdeal_anti_mono (Set.image_mono fun τ h => ⟨h_step_50407 h.1, h.2⟩)
  obtain ⟨p, hp, hpc, hpx⟩ := (hC _ h_step_16836).1 x hx ⟨T, hT, h_step_14262⟩
  rw [h_step_46627] at hp
  refine ⟨p, hp, fun σ hσ => ⟨h_step_50407 hσ, ?_⟩⟩
  rintro f ⟨k, F, hF, h_step_21389, rfl⟩ hfp
  have h_step_36299 : eval x F = 0 := hpx ▸ eval_eq_zero_of_mvpoly_complex_lem_26 hpc hF hfp
  rw [← h_step_46627] at hσ
  exact hσ.2 F (hgen F (fun m => Or.inl (h_step_21389 m)) h_step_36299) k hF

private theorem iff_of_subfield_complex_lem (hK1 : AuxNs249) (hK2 : AuxNs452) (h_step_11496 : aux_sym_8323) (hP1 : aux_sym_918)
    (hM : AuxNs400 X θ 𝒯) (hX : mvpolyComplexCoeffDef_7 θ aux_sym_4014 X) (K : Subfield ℂ) (hK : IsAlgClosed K) {p : A}
    (hp : p ∈ X) {c₀ : κ} (hc₀ : θ p c₀ ≠ 0) :
    auxDef_14139 X (aux_sym_4243 θ) (aux_decl_367 X θ K p) ∧ aux_sym_3151 θ c₀ (aux_decl_367 X θ K p) = mvpolyIdealComplexDef_8 K (aux_sym_138 θ c₀ p) ∧
      ∀ r, r ≤ dim X (aux_sym_4243 θ) (aux_decl_367 X θ K p) ↔
        ∃ j : Fin r → κ, AlgebraicIndependent K (aux_sym_138 θ c₀ p ∘ j) := by
  have hprime : (mvpolyIdealComplexDef_8 K (aux_sym_138 θ c₀ p)).IsPrime := (hP1 κ K (aux_sym_138 θ c₀ p)).1 hK
  have aux_sym_3753 : aux_sym_138 θ c₀ p c₀ = 1 := div_self hc₀
  have hsub : (MvPolynomial.X c₀ - 1 : MvPolynomial κ ℂ) ∈ mvpolyIdealComplexDef_8 K (aux_sym_138 θ c₀ p) := by
    refine Ideal.subset_span ⟨fun m => ?_, by simp [aux_sym_3753]⟩
    have aux_sym_5060 : (MvPolynomial.X c₀ - 1 : MvPolynomial κ ℂ) =
        map (Int.castRingHom ℂ) (MvPolynomial.X c₀ - 1) := by
      simp
    obtain ⟨n, hn⟩ := aux_sym_5060 ▸ complex_coeff_mem_of_mvpoly_lem (MvPolynomial.X c₀ - 1) m
    rw [← hn]
    exact intCast_mem K n
  have h_step_20555 : aux_decl_106 X θ (mvpolyIdealComplexDef_8 K (aux_sym_138 θ c₀ p)) = aux_decl_367 X θ K p := by
    ext τ
    constructor
    · rintro ⟨hτ, hQ⟩
      refine ⟨hτ, ?_⟩
      rintro f ⟨k, F, hF, h_step_21389, rfl⟩ hfp
      exact hQ F (Ideal.subset_span ⟨h_step_21389, eval_eq_zero_of_mvpoly_complex_lem_26 hc₀ hF hfp⟩) k hF
    · rintro ⟨hτ, hloc⟩
      refine ⟨hτ, fun Q hQ k h_step_17065 => ?_⟩
      refine Submodule.span_induction (p := fun Q _ => eval (θ τ) Q = 0) ?_ ?_ ?_ ?_
        ((hP1 κ K (aux_sym_138 θ c₀ p)).2.1 Q hQ k h_step_17065)
      · rintro F ⟨hF, h_step_21389, h_step_36299⟩
        exact hloc (fun σ => eval (θ σ) F) ⟨k, F, hF, h_step_21389, rfl⟩ (eval_eq_zero_of_mvpoly_complex_lem_21 hc₀ hF h_step_36299)
      · simp
      · intro a b _ _ ha hb
        simp [ha, hb]
      · intro a b _ hb
        simp [smul_eval, hb]
  have hT : ∃ T ∈ 𝒯, ∏ i ∈ T, (MvPolynomial.X i : MvPolynomial κ ℂ) ∉ mvpolyIdealComplexDef_8 K (aux_sym_138 θ c₀ p) := by
    obtain ⟨T, hT, h_step_9666⟩ := hM.aux_sym_4076 p hp
    refine ⟨T, hT, fun hmem => ?_⟩
    have h0 := eval_eq_zero_of_mvpoly_complex_lem_11 hmem
    simp only [map_prod, eval_X] at h0
    obtain ⟨i, hi, hxi⟩ := Finset.prod_eq_zero_iff.mp h0
    have h_step_44406 : θ p i / θ p c₀ = 0 := hxi
    exact Finset.prod_ne_zero_iff.mp h_step_9666 i hi ((div_eq_zero_iff.mp h_step_44406).resolve_right hc₀)
  have h_step_53387 : aux_sym_3151 θ c₀ X ≤ mvpolyIdealComplexDef_8 K (aux_sym_138 θ c₀ p) := by
    intro Q hQ
    have h_step_40344 : ∀ τ ∈ X, θ τ c₀ ≠ 0 → eval (aux_sym_138 θ c₀ τ) Q = 0 := fun τ hτ h_step_13612 =>
      (mem_vanishingIdeal_iff.mp hQ) _ ⟨τ, ⟨hτ, h_step_13612⟩, rfl⟩
    let H : MvPolynomial κ ℂ := MvPolynomial.X c₀ * ∑ i ∈ Finset.range (Q.totalDegree + 1),
      homogeneousComponent i Q * MvPolynomial.X c₀ ^ (Q.totalDegree - i)
    have hH : H.IsHomogeneous (Q.totalDegree + 1) := by
      rw [add_comm]
      refine (isHomogeneous_X ℂ c₀).mul (IsHomogeneous.sum _ _ _ fun i hi => ?_)
      have hi' : i + (Q.totalDegree - i) = Q.totalDegree :=
        Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      simpa [hi'] using (homogeneousComponent_isHomogeneous i Q).mul
        (isHomogeneous_X_pow (R := ℂ) c₀ (Q.totalDegree - i))
    have h_step_26561 : ∀ y : κ → ℂ, y c₀ = 1 → eval y H = eval y Q := by
      intro y hy
      conv_rhs => rw [← sum_homogeneousComponent Q]
      simp [H, hy]
    have h_step_37984 : ∀ τ ∈ X, eval (θ τ) H = 0 := by
      intro τ hτ
      by_cases h_step_13612 : θ τ c₀ = 0
      · simp [H, h_step_13612]
      · exact eval_eq_zero_of_mvpoly_complex_lem_21 h_step_13612 hH
          ((h_step_26561 (aux_sym_138 θ c₀ τ) (div_self h_step_13612)).trans (h_step_40344 τ hτ h_step_13612))
    have h_step_32088 : H ∈ mvpolyIdealComplexDef_8 K (aux_sym_138 θ c₀ p) := by
      refine Submodule.span_induction (p := fun F _ => F ∈ mvpolyIdealComplexDef_8 K (aux_sym_138 θ c₀ p)) ?_ ?_ ?_ ?_
        (hX (Q.totalDegree + 1) H hH h_step_37984)
      · rintro F ⟨hF, h_step_12602, h_step_44191⟩
        exact Ideal.subset_span ⟨fun m => le_of_subfield_complex_lem_5 K hK (h_step_12602 m),
          eval_eq_zero_of_mvpoly_complex_lem_26 hc₀ hF (h_step_44191 p hp)⟩
      · exact zero_mem _
      · intro a b _ _ ha hb
        exact add_mem ha hb
      · intro a b _ hb
        rw [smul_eq_C_mul]
        exact Ideal.mul_mem_left _ _ hb
    have aux_sym_1068 : Ideal.Quotient.mk (mvpolyIdealComplexDef_8 K (aux_sym_138 θ c₀ p)) (MvPolynomial.X c₀) = 1 := by
      rw [Ideal.Quotient.eq.mpr hsub, map_one]
    have h_step_5900 : Ideal.Quotient.mk (mvpolyIdealComplexDef_8 K (aux_sym_138 θ c₀ p)) H =
        Ideal.Quotient.mk (mvpolyIdealComplexDef_8 K (aux_sym_138 θ c₀ p)) Q := by
      conv_rhs => rw [← sum_homogeneousComponent Q]
      simp [H, aux_sym_1068]
    rw [← Ideal.Quotient.eq_zero_iff_mem] at h_step_32088 ⊢
    rw [← h_step_5900]
    exact h_step_32088
  obtain ⟨-, hC⟩ := (hK2 A κ X θ 𝒯 hM).2 c₀
  obtain ⟨aux_sym_4750, h_step_40528⟩ := (hC _ h_step_53387).2 hprime hT
  rw [h_step_20555] at aux_sym_4750 h_step_40528
  refine ⟨aux_sym_4750, h_step_40528, fun r => ?_⟩
  rw [(h_step_11496 A κ X θ 𝒯 hM).2 _ c₀ aux_sym_4750 ⟨p, ⟨hp, fun _ _ h => h⟩, hc₀⟩, h_step_40528,
    (hK1 κ _ hprime).1 r]
  exact exists_congr fun j => (hP1 κ K (aux_sym_138 θ c₀ p)).2.2 r j

end
end aux_sym_9078.F

theorem aux_sym_9078.F.aux_lem_28185 : aux_sym_9078.F.AuxNs249 → aux_sym_9078.F.AuxNs452 → aux_sym_9078.F.aux_sym_8323 → aux_sym_9078.F.aux_sym_918 → aux_sym_9078.F.mvpolyIdealComplexDef_41 → aux_sym_9078.F.aux_sym_3199 := by
  intro hK1 hK2 h_step_11496 hP1 hG A κ _ X θ 𝒯 hM
  refine ⟨fun W K hW hKc => aux_lem_15065 hK2 hG hM hW hKc, fun hX K hK p hp => ?_⟩
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp (hM.ne p hp)
  exact ⟨(iff_of_subfield_complex_lem hK1 hK2 h_step_11496 hP1 hM hX K hK hp hc₀).1, fun c₁ hc₁ =>
    (iff_of_subfield_complex_lem hK1 hK2 h_step_11496 hP1 hM hX K hK hp hc₁).2⟩
