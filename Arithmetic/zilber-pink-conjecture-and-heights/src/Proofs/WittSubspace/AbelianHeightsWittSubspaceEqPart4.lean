module
public import Proofs.PolynomialRings.AbelianHeightsMatrix232

@[expose] public section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

private theorem witt_subspace_eq_of_mvpoly_poly_lem_328 {σ L : Type} [Field L] (i : L →+* ℂ)
    (f : σ → (Fin g → ℂ) → ℂ) (P : MvPolynomial σ L) (z : Fin g → ℂ) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) f P z = eval₂ i (fun c => f c z) P := by
  have h := map_eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) f
    (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z) P
  have hc : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) = i := RingHom.ext fun _ => rfl
  rw [hc] at h
  exact h

private theorem schemes_curves_iff_of_mvpoly_poly_lem_10 {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (CoreArithmeticNs3768 g M) L) :
    P ∈ mvpolyPolyIdealDef_176 L i τ M ↔ ∀ z, eval₂ i (fun c => matrixDef_362 M τ z c) P = 0 := by
  unfold mvpolyPolyIdealDef_176
  rw [RingHom.mem_ker]
  constructor
  · intro h z
    have hz := congrFun h z
    rw [witt_subspace_eq_of_mvpoly_poly_lem_328] at hz
    exact hz
  · intro h
    funext z
    rw [witt_subspace_eq_of_mvpoly_poly_lem_328]
    exact h z

private theorem witt_subspace_ne_zero_of_mvpoly_poly_lem_10 {L : Type} [Field L] {i : L →+* ℂ}
    {τ : Matrix (Fin g) (Fin g) ℂ} {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F} (hρ : IsMvpolyPolyPropPred40 L i τ M F ρ)
    (P : MvPolynomial (CoreArithmeticNs3768 g M) L) (z : Fin g → ℂ)
    (hz : eval₂ i (fun c => matrixDef_362 M τ z c) P ≠ 0) : ρ P ≠ 0 := by
  intro h
  have hmem : P ∈ RingHom.ker ρ := RingHom.mem_ker.mpr h
  rw [hρ, schemes_curves_iff_of_mvpoly_poly_lem_10] at hmem
  exact hz (hmem z)

private theorem witt_subspace_eq_of_mvpoly_poly_lem_410 {L : Type} [Field L] (i : L →+* ℂ)
    (y : CoreArithmeticNs3768 g M → L) (v : CoreArithmeticNs3768 g M → ℂ)
    (P : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) L) :
    eval₂ i v (mvpolyPolyMvpolyDef_166 y P) = eval₂ i (Sum.elim (i ∘ y) v) P := by
  unfold mvpolyPolyMvpolyDef_166
  rw [aeval_eq_bind₁, ← coe_eval₂Hom, eval₂Hom_bind₁, coe_eval₂Hom]
  congr 1
  funext c
  cases c <;> simp

private theorem witt_subspace_eq_of_mvpoly_poly_lem_290 {σ τ L : Type} [CommSemiring L] (i : L →+* ℂ) (κ : ℂ)
    (u : σ → ℂ) (v : τ → ℂ) (P : MvPolynomial (σ ⊕ τ) L) (d : ℕ)
    (hP : P.IsWeightedHomogeneous (Sum.elim (fun _ => 1) fun _ => 0) d) :
    eval₂ i (Sum.elim (κ • u) v) P = κ ^ d * eval₂ i (Sum.elim u v) P := by
  classical
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [eval₂_sum, eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw := hP (mem_support_iff.mp hm)
  rw [eval₂_monomial, eval₂_monomial, Finsupp.prod, Finsupp.prod]
  have key : ∀ x, Sum.elim (κ • u) v x ^ m x =
      κ ^ (m x * Sum.elim (fun _ => 1) (fun _ => 0) x) * Sum.elim u v x ^ m x := by
    intro x
    cases x with
    | inl a => simp [mul_pow]
    | inr b => simp
  rw [Finset.prod_congr rfl fun x _ => key x, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  have hsum : ∑ x ∈ m.support, m x * Sum.elim (fun _ => 1) (fun _ => 0) x = d := by
    rw [← hw, Finsupp.weight_apply, Finsupp.sum]
    simp [smul_eq_mul]
  rw [hsum]
  ring

private theorem witt_subspace_prop_of_mvpoly_poly_lem_162 {L : Type} [Field L] (y : CoreArithmeticNs3768 g M → L)
    (P : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) L) (e : ℕ)
    (hP : P.IsWeightedHomogeneous (mvpolyPolyDef_188 g M) e) :
    (mvpolyPolyMvpolyDef_166 y P).IsHomogeneous e := by
  classical
  unfold mvpolyPolyMvpolyDef_166
  rw [P.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun m hm => ?_
  have hw := hP (mem_support_iff.mp hm)
  rw [aeval_monomial, Finsupp.prod]
  have mvpoly_poly_tot_deg_le_lem_206 : (∏ x ∈ m.support, (Sum.elim (fun c => C (y c)) X x :
      MvPolynomial (CoreArithmeticNs3768 g M) L) ^ m x).IsHomogeneous
        (∑ x ∈ m.support, mvpolyPolyDef_188 g M x * m x) := by
    refine IsHomogeneous.prod _ _ _ fun x _ => ?_
    cases x with
    | inl c => simpa [mvpolyPolyDef_188] using (isHomogeneous_C _ (y c)).pow (m (Sum.inl c))
    | inr c => simpa [mvpolyPolyDef_188] using (isHomogeneous_X L c).pow (m (Sum.inr c))
  have hsum : ∑ x ∈ m.support, mvpolyPolyDef_188 g M x * m x = e := by
    rw [← hw, Finsupp.weight_apply, Finsupp.sum]
    simp [smul_eq_mul, mul_comm]
  rw [hsum] at mvpoly_poly_tot_deg_le_lem_206
  simpa [algebraMap_eq] using mvpoly_poly_tot_deg_le_lem_206.C_mul (P.coeff m)

private theorem witt_subspace_exists_of_supp_lem {σ L : Type} [Field L] (i : L →+* ℂ) (A : MvPolynomial σ ℂ)
    (hA : ∀ m, A.coeff m ∈ i.range) : ∃ A' : MvPolynomial σ L, A'.map i = A := by
  classical
  have h : A ∈ Set.range (MvPolynomial.map i) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro a ha
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.mp ha
    exact RingHom.mem_range.mp (hA m)
  exact h

private theorem weighted_homog_prop_of_mvpoly_poly_lem_26 {σ L : Type} [Field L] (i : L →+* ℂ) {w : σ → ℕ}
    {n : ℕ} {P : MvPolynomial σ L} (h : (P.map i).IsWeightedHomogeneous w n) :
    P.IsWeightedHomogeneous w n := by
  intro m hm
  apply h
  rw [coeff_map]
  exact (map_ne_zero i).mpr hm

private theorem witt_subspace_exists_of_matrix_lem {T : Finset (CoreArithmeticNs3768 g M)}
    (τ : Matrix (Fin g) (Fin g) ℂ) (hT : IsMvpolyPolyAbsLtPred M T)
    (h : eval (matrixDef_484 M τ) (mvpolyPolyProdDef_52 T) ≠ 0) : ∃ c, matrixDef_668 M τ c ≠ 0 := by
  have h0 : ((fun _ => 0, fun _ => 0) : (Fin g → ℕ) × (Fin g → ℕ)) ∈
      {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} :=
    fun _ => ⟨Nat.zero_lt_two, Nat.zero_lt_two⟩
  obtain ⟨c, hc, -⟩ := hT.2.2.2 h0
  refine ⟨c, ?_⟩
  simp only [mvpolyPolyProdDef_52, map_prod, eval_X] at h
  exact (Finset.prod_ne_zero_iff.mp h) c hc

theorem witt_subspace_eq_lem_614 : IsPolynomialRingsExistsPred250 := by
  intro h_step_hyp_10822 h_eq_hyp_5880 hMod h_eq_hyp_1110 h_step_hyp_44922 h_step_hyp_41788 h_step_hyp_28710 h_step_hyp_48066 hcyc schemes_curves_eq_lem_3492 h_step_hyp_49800 h_norm_hyp_100 _ g
  obtain ⟨M₁, hM₁, h_step_hyp_5490⟩ := h_step_hyp_10822 g
  obtain ⟨M₂, hM₂, h_step_hyp_6816⟩ := h_step_hyp_41788 g
  obtain ⟨M₃, h_eq_hyp_1848, h_step_hyp_31582⟩ := h_step_hyp_49800 g
  refine ⟨M₁ * M₂ * M₃ * 4, Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hM₁ hM₂) h_eq_hyp_1848) (by norm_num),
    fun M hM hdvd => ?_⟩
  have h1 : M₁ ∣ M := Dvd.dvd.trans ⟨M₂ * M₃ * 4, by ring⟩ hdvd
  have h2 : M₂ ∣ M := Dvd.dvd.trans ⟨M₁ * M₃ * 4, by ring⟩ hdvd
  have h3 : M₃ ∣ M := Dvd.dvd.trans ⟨M₁ * M₂ * 4, by ring⟩ hdvd
  have h4 : 4 ∣ M := Dvd.dvd.trans ⟨M₁ * M₂ * M₃, by ring⟩ hdvd
  intro τ hτ L _ _ i y hy hζ F _ _ ρ hρ
  obtain ⟨I, hI⟩ := h_step_hyp_31582 M hM h3 τ hτ 0
  obtain ⟨T, hT, h_ne_zero_hyp_318⟩ := h_norm_hyp_100 g M hM h4 τ hτ
  obtain ⟨b, hb⟩ := witt_subspace_exists_of_matrix_lem τ hT h_ne_zero_hyp_318
  obtain ⟨A, B, d, e, hAK, hBK, hA, hB, coreArithmeticDef_2274, z₁, h_step_hyp_42790, h_step_hyp_59616⟩ := h_step_hyp_5490 M hM h1 τ hτ I b hb ⟨0, hI⟩
  have hrhs : (2 * Real.pi * Complex.I) ^ g * eval (matrixDef_232 M τ z₁) A *
      matrixDef_668 M τ b ^ 2 * matrixDef_362 M τ z₁ (I none) ^ (g + 1) ≠ 0 := by
    rw [← coreArithmeticDef_2274 τ hτ z₁]
    exact mul_ne_zero h_step_hyp_42790 h_step_hyp_59616
  have h_step_hyp_17798 : eval (matrixDef_232 M τ z₁) A ≠ 0 := by
    intro h
    apply hrhs
    rw [h]
    simp
  have hc₀ : matrixDef_362 M τ z₁ (I none) ≠ 0 := by
    intro h
    apply hrhs
    rw [h]
    simp
  obtain ⟨⟨ζ', hζ'⟩, -⟩ := hcyc M hM L i i hζ
  obtain ⟨IsCoreArithmeticLePred128, rfl⟩ := witt_subspace_exists_of_supp_lem i A fun m => h_step_hyp_48066 M L i ζ' hζ' _ (hAK m)
  obtain ⟨MatrixLinearStruct158, rfl⟩ := witt_subspace_exists_of_supp_lem i B fun m => h_step_hyp_48066 M L i ζ' hζ' _ (hBK m)
  have h_le_hyp_11758 : WittSubspaceLawsNs IsCoreArithmeticLePred128 d e :=
    ⟨weighted_homog_prop_of_mvpoly_poly_lem_26 i hA.1, weighted_homog_prop_of_mvpoly_poly_lem_26 i hA.2⟩
  have h_step_hyp_30772 : WittSubspaceLawsNs MatrixLinearStruct158 d e :=
    ⟨weighted_homog_prop_of_mvpoly_poly_lem_26 i hB.1, weighted_homog_prop_of_mvpoly_poly_lem_26 i hB.2⟩
  obtain ⟨inf_place_fld_8, h_le_hyp_8596⟩ := hy
  have hsub : ∀ (z : Fin g → ℂ) (P : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) L),
      P.IsWeightedHomogeneous (polynomialRingsDef_1158 g M) d →
      eval (matrixDef_232 M τ z) (P.map i) =
        inf_place_fld_8 ^ d * eval₂ i (fun c => matrixDef_362 M τ z c) (mvpolyPolyMvpolyDef_166 y P) := by
    intro z P hP
    rw [eval_map, witt_subspace_eq_of_mvpoly_poly_lem_410, ← witt_subspace_eq_of_mvpoly_poly_lem_290 i inf_place_fld_8 _ _ P d hP]
    unfold matrixDef_232
    rw [h_le_hyp_8596]
  have h_le_hyp_9082 : ρ (mvpolyPolyMvpolyDef_166 y IsCoreArithmeticLePred128) ≠ 0 := by
    refine witt_subspace_ne_zero_of_mvpoly_poly_lem_10 hρ _ z₁ fun h => h_step_hyp_17798 ?_
    rw [hsub z₁ IsCoreArithmeticLePred128 h_le_hyp_11758.1, h, mul_zero]
  have h_eq_hyp_7468 : ρ (mvpolyPolyMvpolyDef_166 y MatrixLinearStruct158) ≠ 0 := by
    refine witt_subspace_ne_zero_of_mvpoly_poly_lem_10 hρ _ z₁ fun h => h_step_hyp_42790 ?_
    rw [hsub z₁ MatrixLinearStruct158 h_step_hyp_30772.1, h, mul_zero]
  have h_step_hyp_23836 : ρ (X (I none)) ≠ 0 :=
    witt_subspace_ne_zero_of_mvpoly_poly_lem_10 hρ _ z₁ (by rwa [eval₂_X])
  obtain ⟨z₀, hz₀⟩ := h_step_hyp_28710 g M τ hM hτ (IsMatrixLinearLtPred38 hM)
  have h_lt_hyp_894 : ρ (X (IsMatrixLinearLtPred38 hM)) ≠ 0 :=
    witt_subspace_ne_zero_of_mvpoly_poly_lem_10 hρ _ z₀ (by rwa [eval₂_X])
  have hyb : y b ≠ 0 := by
    intro h
    apply hb
    rw [h_le_hyp_8596]
    simp [h]
  have hgen := h_step_hyp_6816 M hM h2 τ hτ L i y ⟨inf_place_fld_8, h_le_hyp_8596⟩ hζ
  obtain ⟨x, hx, h_step_hyp_16180⟩ := h_step_hyp_44922 g M hM τ hτ L i F ρ hρ h_lt_hyp_894 hgen I ⟨z₁, h_step_hyp_59616⟩
  obtain ⟨m₀, matrix_eq_lem_588, hmf⟩ := hMod g M hM L y F ρ b (mvpolyPolyMvpolyDef_166 y IsCoreArithmeticLePred128)
    (mvpolyPolyMvpolyDef_166 y MatrixLinearStruct158) e x (witt_subspace_prop_of_mvpoly_poly_lem_162 y IsCoreArithmeticLePred128 e h_le_hyp_11758.2)
    (witt_subspace_prop_of_mvpoly_poly_lem_162 y MatrixLinearStruct158 e h_step_hyp_30772.2) h_le_hyp_9082 h_eq_hyp_7468 hyb h_lt_hyp_894 h_step_hyp_16180
  refine ⟨m₀, fun s k hk matrix_linear_exists_of_surj_lem σ hσ τ' κ hτ' det_exists_lem_30 h_step_hyp_34084 => ?_⟩
  obtain ⟨φ, hφ⟩ := schemes_curves_eq_lem_3492 L i s
  have h_surj_hyp_32 : (φ : ℂ →+* ℂ).comp i = s := RingHom.ext hφ
  have h_step_hyp_21298 : φ (IsPolynomialRingsLtPred52 M 1) = IsPolynomialRingsLtPred52 M k := by
    rw [← hζ', hφ, matrix_linear_exists_of_surj_lem ζ' hζ']
  have h_step_hyp_57022 := h_eq_hyp_5880 g M hM φ k hk h_step_hyp_21298 σ hσ I b (IsCoreArithmeticLePred128.map i) (MatrixLinearStruct158.map i) hAK hBK coreArithmeticDef_2274 τ' hτ'
  simp only [map_map, h_surj_hyp_32] at h_step_hyp_57022
  have hε : ∀ c : CoreArithmeticNs3768 g M, IsSumLtPred22 M k c ≠ 0 := fun _ => Complex.exp_ne_zero _
  have hκ : κ ≠ 0 := by
    obtain ⟨T', hT', h_eq_hyp_780⟩ := h_norm_hyp_100 g M hM h4 τ' hτ'
    obtain ⟨c', hc'⟩ := witt_subspace_exists_of_matrix_lem τ' hT' h_eq_hyp_780
    intro h
    have hc := congrFun h_step_hyp_34084 (σ.symm c')
    simp only [h, zero_smul, Pi.zero_apply, Equiv.apply_symm_apply] at hc
    exact mul_ne_zero (hε _) hc' hc
  exact h_eq_hyp_1110 g M hM L y F ρ m₀ I b IsCoreArithmeticLePred128 MatrixLinearStruct158 d e s τ' σ (IsSumLtPred22 M k) κ h_le_hyp_11758 h_step_hyp_30772 hyb hκ h_le_hyp_9082 h_step_hyp_23836
    (fun j => by rw [matrix_eq_lem_588 j]; exact hx j) hmf hτ' hε det_exists_lem_30 h_step_hyp_34084 h_step_hyp_57022

end Arithmetic2.AbelianHeights
