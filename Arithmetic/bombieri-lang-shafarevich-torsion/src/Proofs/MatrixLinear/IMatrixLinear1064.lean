import Mathlib
import Proofs.MatrixLinear.IMatrixLinear730
import Proofs.PolynomialRings.ConvexMeasureNs502PolynomialRingsEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.I

open scoped MatrixGroups

namespace MatrixLinearNs1636

theorem matrix_linear_prop_lem_1064 (P : (Fin 3 → ℚ) → Prop) (matrix_linear_le_lem_250 : ∀ p q, P p → P q → P (p + q))
    (supp_deg_mem_lem : ∀ (t : ℚ) p, P p → P (t • p)) (h0 : P ![1, 0, 0]) (h1 : P ![0, 1, 0])
    (h2 : P ![0, 0, 1]) : ∀ p, P p := by
  intro p
  have e : p = p 0 • ![1, 0, 0] + p 1 • ![0, 1, 0] + p 2 • ![0, 0, 1] := by
    ext j; fin_cases j <;> simp
  rw [e]
  exact matrix_linear_le_lem_250 _ _ (matrix_linear_le_lem_250 _ _ (supp_deg_mem_lem _ _ h0) (supp_deg_mem_lem _ _ h1)) (supp_deg_mem_lem _ _ h2)

theorem matrix_linear_eq_zero_lem_1138 (p : Fin 3 → ℚ) : matrix_linear_le_of_matrix_lem_2 p 0 = 0 := by
  ext j; fin_cases j <;> simp [matrix_linear_le_of_matrix_lem_2]

theorem matrix_linear_eq_zero_lem_1302 (p : Fin 3 → ℚ) : matrix_linear_le_of_matrix_lem_2 0 p = 0 := by
  ext j; fin_cases j <;> simp [matrix_linear_le_of_matrix_lem_2]

theorem matrix_linear_lt_lem_24 : matrix_linear_le_of_matrix_lem_2 ![1, 0, 0] ![0, 1, 0] = ![1, 0, 0] := by
  ext j; fin_cases j <;> simp [matrix_linear_le_of_matrix_lem_2]

theorem matrix_linear_lt_lem_120 : (1 / 2 : ℚ) • matrix_linear_le_of_matrix_lem_2 ![1, 0, 0] ![0, 0, 1] = ![0, 1, 0] := by
  ext j; fin_cases j <;> simp [matrix_linear_le_of_matrix_lem_2]

theorem matrix_linear_lt_lem_324 : (-1 : ℚ) • matrix_linear_le_of_matrix_lem_2 ![0, 0, 1] ![0, 1, 0] = ![0, 0, 1] := by
  ext j; fin_cases j <;> simp [matrix_linear_le_of_matrix_lem_2]

theorem matrix_linear_ne_zero_lem_366 : (-1 / 2 : ℚ) • matrix_linear_le_of_matrix_lem_2 ![0, 0, 1] ![1, 0, 0] = ![0, 1, 0] := by
  ext j; fin_cases j <;> simp [matrix_linear_le_of_matrix_lem_2]

theorem matrix_linear_prop_lem_2242 (P : (Fin 3 → ℚ) → Prop) (matrix_linear_le_lem_250 : ∀ p q, P p → P q → P (p + q))
    (supp_deg_mem_lem : ∀ (t : ℚ) p, P p → P (t • p)) (h_step_hyp_47926 : ∀ r p, P p → P (matrix_linear_le_of_matrix_lem_2 r p)) (p : Fin 3 → ℚ)
    (hp : P p) (coeff_ne_zero_of_val_lem : p ≠ 0) : ∀ q, P q := by
  have he0 : P ![1, 0, 0] := by
    by_cases h2 : p 2 = 0
    · by_cases h1 : p 1 = 0
      · have h0 : p 0 ≠ 0 := by
          intro h0; apply coeff_ne_zero_of_val_lem; ext j; fin_cases j <;> simp [h0, h1, h2]
        have e : ((p 0)⁻¹ : ℚ) • p = ![1, 0, 0] := by
          ext j; fin_cases j <;> simp [h0, h1, h2]
        rw [← e]; exact supp_deg_mem_lem _ _ hp
      · have e : ((p 1)⁻¹ : ℚ) • matrix_linear_le_of_matrix_lem_2 ![1, 0, 0] p = ![1, 0, 0] := by
          ext j; fin_cases j <;> simp [matrix_linear_le_of_matrix_lem_2, h1, h2]
        rw [← e]; exact supp_deg_mem_lem _ _ (h_step_hyp_47926 _ _ hp)
    · have e : ((2 * p 2)⁻¹ : ℚ) • matrix_linear_le_of_matrix_lem_2 ![1, 0, 0] (matrix_linear_le_of_matrix_lem_2 ![1, 0, 0] p) = ![1, 0, 0] := by
        ext j; fin_cases j <;> simp [matrix_linear_le_of_matrix_lem_2]; field_simp
      rw [← e]; exact supp_deg_mem_lem _ _ (h_step_hyp_47926 _ _ (h_step_hyp_47926 _ _ hp))
  have he1 : P ![0, 1, 0] := by
    rw [← matrix_linear_ne_zero_lem_366]; exact supp_deg_mem_lem _ _ (h_step_hyp_47926 _ _ he0)
  have matrix_linear_eq_lem_6442 : P ![0, 0, 1] := by
    rw [← matrix_linear_lt_lem_324]; exact supp_deg_mem_lem _ _ (h_step_hyp_47926 _ _ he1)
  exact matrix_linear_prop_lem_1064 P matrix_linear_le_lem_250 supp_deg_mem_lem he0 he1 matrix_linear_eq_lem_6442

theorem matrix_linear_eq_lem_8418 : IsSubmoduleNePred := by
  intro J matrix_eq_zero_lem_168 coeff_ne_zero_of_val_lem
  obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot coeff_ne_zero_of_val_lem
  rw [eq_top_iff]
  intro q _
  exact matrix_linear_prop_lem_2242 (· ∈ J) (fun _ _ => J.add_mem) (fun t _ h => J.smul_mem t h) matrix_eq_zero_lem_168 p hp hp0 q

end MatrixLinearNs1636

theorem mvpoly_poly_matrix_ne_zero_lem : IsSubmoduleNePred := MatrixLinearNs1636.matrix_linear_eq_lem_8418

end PolynomialRingsNs360.I

namespace PolynomialRingsNs360.I

open scoped MatrixGroups

namespace MatrixLinearNs1636

theorem mvpoly_poly_deriv_lt_lem_20 {σ : Type} (b : σ) (Q : MvPolynomial σ ℂ) (h : MvPolynomial.pderiv b Q ≠ 0) :
    (MvPolynomial.pderiv b Q).totalDegree < Q.totalDegree := by
  classical
  have hsup : ∀ m ∈ (MvPolynomial.pderiv b Q).support,
      (m.sum fun _ e => e) + 1 ≤ Q.totalDegree := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
    have hm' : m + Finsupp.single b 1 ∈ Q.support := by
      rw [MvPolynomial.mem_support_iff]
      intro h0
      apply hm
      rw [h0, zero_mul]
    have := MvPolynomial.le_totalDegree hm'
    rwa [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl] at this
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp h
  have h1 : 1 ≤ Q.totalDegree :=
    le_trans (Nat.le_add_left 1 _) (hsup m (MvPolynomial.mem_support_iff.mpr hm))
  have h2 : (MvPolynomial.pderiv b Q).totalDegree ≤ Q.totalDegree - 1 := by
    unfold MvPolynomial.totalDegree
    apply Finset.sup_le
    intro m' hm'
    have := hsup m' hm'
    unfold MvPolynomial.totalDegree at this
    omega
  omega

theorem mvpoly_poly_coeff_eq_lem_12 {σ : Type} (Q : MvPolynomial σ ℂ)
    (h : ∀ b, MvPolynomial.pderiv b Q = 0) : Q = MvPolynomial.C (Q.coeff 0) := by
  classical
  ext m
  rw [MvPolynomial.coeff_C]
  split_ifs with hm
  · rw [← hm]
  · obtain ⟨b, hb⟩ : ∃ b, m b ≠ 0 := by
      by_contra hh
      apply hm
      ext x
      by_contra hx
      exact hh ⟨x, fun h0 => hx (by rw [h0]; rfl)⟩
    have hle : Finsupp.single b 1 ≤ m := by
      intro x
      by_cases hx : x = b
      · subst hx; simp only [Finsupp.single_eq_same]; omega
      · simp [Ne.symm hx]
    have e := MvPolynomial.coeff_pderiv (i := b) Q (m - Finsupp.single b 1)
    rw [h b, MvPolynomial.coeff_zero, tsub_add_cancel_of_le hle] at e
    exact (mul_eq_zero.mp e.symm).resolve_right (Nat.cast_add_one_ne_zero _)

theorem matrix_linear_eq_zero_of_mvpoly_poly_lem_48 {σ : Type} (I : Set (MvPolynomial σ ℂ))
    (hd : ∀ Q ∈ I, ∀ b, MvPolynomial.pderiv b Q ∈ I)
    (hc : ∀ c : ℂ, MvPolynomial.C c ∈ I → c = 0) : ∀ Q ∈ I, Q = 0 := by
  intro Q
  induction IsPolyCoeffNatDegLePred6 : Q.totalDegree using Nat.strong_induction_on generalizing Q with
  | _ d ih =>
    intro hQ
    have hp : ∀ b, MvPolynomial.pderiv b Q = 0 := by
      intro b
      by_contra coeff_ne_zero_of_val_lem
      exact coeff_ne_zero_of_val_lem (ih _ (IsPolyCoeffNatDegLePred6 ▸ mvpoly_poly_deriv_lt_lem_20 b Q coeff_ne_zero_of_val_lem) _ rfl (hd Q hQ b))
    have e := mvpoly_poly_coeff_eq_lem_12 Q hp
    have hQ' : MvPolynomial.C (Q.coeff 0) ∈ I := e ▸ hQ
    rw [e, hc _ hQ', map_zero]

theorem matrix_linear_eq_lem_8356 (h_step_hyp_14808 : IsMatrixLinearMemPred24) : IsMatrixLinearExistsPred334 := by
  intro n X hsurj hN
  classical
  obtain ⟨h0, matrix_linear_le_lem_250, supp_deg_mem_lem, h_step_hyp_62458⟩ := h_step_hyp_14808 n X.α0 X.S0
  have polynomial_rings_prop_lem_452 : ∀ a b : X.S0, a ≠ b → ∀ p, ∃ ξ ∈ IsAbsMemPred X.α0 X.S0, ξ a = 0 ∧ ξ b = p := by
    intro a b hab
    obtain ⟨h_step_hyp_62758, h_ne_zero_hyp_416, h_step_hyp_18374, h_step_hyp_21706⟩ := hN a.1 a.2 b.1 b.2 (fun h => hab (Subtype.ext h))
    have h_step_hyp_53770 : h_step_hyp_62758 a = 0 := h_step_hyp_18374
    have h_ne_zero_hyp_1126 : h_step_hyp_62758 b ≠ 0 := h_step_hyp_21706
    refine matrix_linear_prop_lem_2242 (fun q => ∃ ξ ∈ IsAbsMemPred X.α0 X.S0, ξ a = 0 ∧ ξ b = q) ?_ ?_ ?_ (h_step_hyp_62758 b)
      ⟨h_step_hyp_62758, h_ne_zero_hyp_416, h_step_hyp_53770, rfl⟩ h_ne_zero_hyp_1126
    · rintro p q ⟨ξ, hξ, ha, hb⟩ ⟨val_fld_48, h_step_hyp_30254, ha', hb'⟩
      exact ⟨ξ + val_fld_48, matrix_linear_le_lem_250 _ hξ _ h_step_hyp_30254, by simp [ha, ha'], by simp [hb, hb']⟩
    · rintro t p ⟨ξ, hξ, ha, hb⟩
      exact ⟨t • ξ, supp_deg_mem_lem t _ hξ, by simp [ha], by simp [hb]⟩
    · rintro r p ⟨ξ, hξ, ha, hb⟩
      obtain ⟨η, hη, h_step_hyp_23556⟩ := hsurj b.1 b.2 r
      have h_step_hyp_12832 : η b = r := h_step_hyp_23556
      refine ⟨matrixDef_452 η ξ, h_step_hyp_62458 _ hη _ hξ, ?_, ?_⟩
      · simp only [matrixDef_452, ha, matrix_linear_eq_zero_lem_1138]
      · simp only [matrixDef_452, hb, h_step_hyp_12832]
  have convexMeasureDef_712 : ∀ (A : Finset X.S0) (b : X.S0), b ∉ A → ∀ p, ∃ ξ ∈ IsAbsMemPred X.α0 X.S0,
      ξ b = p ∧ ∀ a ∈ A, ξ a = 0 := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro b _ p
      obtain ⟨ξ, hξ, h⟩ := hsurj b.1 b.2 p
      exact ⟨ξ, hξ, h, by simp⟩
    | @insert a A h_le_hyp_12114 ih =>
      intro b hb
      have hba : b ≠ a := fun h => hb (h ▸ Finset.mem_insert_self _ _)
      have h_mvpoly_poly_mem_hyp_4 : b ∉ A := fun h => hb (Finset.mem_insert_of_mem h)
      have key : ∀ r s, ∃ ξ ∈ IsAbsMemPred X.α0 X.S0, ξ b = matrix_linear_le_of_matrix_lem_2 r s ∧ ∀ x ∈ insert a A, ξ x = 0 := by
        intro r s
        obtain ⟨η, hη, h_step_hyp_23556, h_step_hyp_22602⟩ := ih b h_mvpoly_poly_mem_hyp_4 r
        obtain ⟨ζ, hζ, h_norm_lt_hyp_52, h_mem_hyp_2364⟩ := polynomial_rings_prop_lem_452 a b (Ne.symm hba) s
        refine ⟨matrixDef_452 η ζ, h_step_hyp_62458 _ hη _ hζ, by simp only [matrixDef_452, h_step_hyp_23556, h_mem_hyp_2364], ?_⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with hx | hx
        · subst hx; simp only [matrixDef_452, h_norm_lt_hyp_52, matrix_linear_eq_zero_lem_1138]
        · simp only [matrixDef_452, h_step_hyp_22602 x hx, matrix_linear_eq_zero_lem_1302]
      refine matrix_linear_prop_lem_1064 (fun q => ∃ ξ ∈ IsAbsMemPred X.α0 X.S0, ξ b = q ∧ ∀ x ∈ insert a A, ξ x = 0)
        ?_ ?_ ?_ ?_ ?_
      · rintro p q ⟨ξ, hξ, hb1, hb2⟩ ⟨val_fld_48, h_step_hyp_30254, h_le_hyp_7696, hb2'⟩
        exact ⟨ξ + val_fld_48, matrix_linear_le_lem_250 _ hξ _ h_step_hyp_30254, by simp [hb1, h_le_hyp_7696],
          fun x hx => by simp [hb2 x hx, hb2' x hx]⟩
      · rintro t p ⟨ξ, hξ, hb1, hb2⟩
        exact ⟨t • ξ, supp_deg_mem_lem t _ hξ, by simp [hb1], fun x hx => by simp [hb2 x hx]⟩
      · obtain ⟨ξ, hξ, hb1, hb2⟩ := key ![1, 0, 0] ![0, 1, 0]
        exact ⟨ξ, hξ, hb1.trans matrix_linear_lt_lem_24, hb2⟩
      · obtain ⟨ξ, hξ, hb1, hb2⟩ := key ![1, 0, 0] ![0, 0, 1]
        exact ⟨(1 / 2 : ℚ) • ξ, supp_deg_mem_lem _ _ hξ, by rw [Pi.smul_apply, hb1, matrix_linear_lt_lem_120],
          fun x hx => by rw [Pi.smul_apply, hb2 x hx, smul_zero]⟩
      · obtain ⟨ξ, hξ, hb1, hb2⟩ := key ![0, 0, 1] ![0, 1, 0]
        exact ⟨(-1 : ℚ) • ξ, supp_deg_mem_lem _ _ hξ, by rw [Pi.smul_apply, hb1, matrix_linear_lt_lem_324],
          fun x hx => by rw [Pi.smul_apply, hb2 x hx, smul_zero]⟩
  have diff_deriv_eq_lem_12 : ∀ b : X.S0, ∃ ξ ∈ IsAbsMemPred X.α0 X.S0, deriv_sum_eq_of_coeff_lem ξ = MvPolynomial.pderiv b := by
    intro b
    obtain ⟨ξ, hξ, hb, hz⟩ := convexMeasureDef_712 (Finset.univ.erase b) b (by simp) ![1, 0, 0]
    refine ⟨ξ, hξ, ?_⟩
    apply MvPolynomial.derivation_ext
    intro x
    rw [deriv_sum_eq_of_coeff_lem, MvPolynomial.mkDerivation_X]
    by_cases hx : x = b
    · subst hx
      rw [hb, MvPolynomial.pderiv_X_self]
      simp [mvpolyPolyDef_1004]
    · rw [hz x (by simp [hx]), MvPolynomial.pderiv_X_of_ne hx]
      simp [mvpolyPolyDef_1004]
  have hd : ∀ Q ∈ IsMvpolyPolyAbsEqZeroPred6 X.α0 X.S0, ∀ b, MvPolynomial.pderiv b Q ∈ IsMvpolyPolyAbsEqZeroPred6 X.α0 X.S0 := by
    intro Q hQ b
    obtain ⟨ξ, hξ, he⟩ := diff_deriv_eq_lem_12 b
    rw [← he]
    exact hξ Q hQ
  have hc : ∀ c : ℂ, MvPolynomial.C c ∈ IsMvpolyPolyAbsEqZeroPred6 X.α0 X.S0 → c = 0 := by
    intro c hc
    have := hc Complex.I (by show (0 : ℝ) < Complex.I.im; simp)
    simpa using this
  intro Q hQ
  exact matrix_linear_eq_zero_of_mvpoly_poly_lem_48 _ hd hc Q hQ

theorem matrix_linear_eq_lem_9110 (h_step_hyp_14808 : IsMatrixLinearMemPred24) : IsMatrixLinearExistsPred434 := by
  intro n X hsurj i hi k hk _ det_exists_lem_30
  classical
  obtain ⟨_, matrix_linear_le_lem_250, supp_deg_mem_lem, h_step_hyp_62458⟩ := h_step_hyp_14808 n X.α0 X.S0
  have hsub : ∀ ξ ∈ IsAbsMemPred X.α0 X.S0, ∀ val_fld_48 ∈ IsAbsMemPred X.α0 X.S0, ξ - val_fld_48 ∈ IsAbsMemPred X.α0 X.S0 := by
    intro ξ hξ val_fld_48 h_step_hyp_30254
    have := matrix_linear_le_lem_250 ξ hξ _ (supp_deg_mem_lem (-1) val_fld_48 h_step_hyp_30254)
    rwa [neg_one_smul, ← sub_eq_add_neg] at this
  choose F hFg hFi using fun p => hsurj i hi p
  have key : ∀ ξ ∈ IsAbsMemPred X.α0 X.S0, F (ξ ⟨i, hi⟩) ⟨k, hk⟩ = ξ ⟨k, hk⟩ := by
    intro ξ hξ
    have hd := hsub _ (hFg (ξ ⟨i, hi⟩)) ξ hξ
    have := det_exists_lem_30 _ hd (by rw [Pi.sub_apply, hFi, sub_self])
    rwa [Pi.sub_apply, sub_eq_zero] at this
  let L : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) :=
    { toFun := fun p => F p ⟨k, hk⟩
      map_add' := fun p q => by
        have := key _ (matrix_linear_le_lem_250 _ (hFg p) _ (hFg q))
        simp only [Pi.add_apply, hFi] at this
        exact this
      map_smul' := fun t p => by
        have := key _ (supp_deg_mem_lem t _ (hFg p))
        simp only [Pi.smul_apply, hFi] at this
        exact this }
  have hL : ∀ p, L p = F p ⟨k, hk⟩ := fun _ => rfl
  have h_surj_hyp_68 : Function.Surjective L := by
    intro q
    obtain ⟨ξ, hξ, h_step_hyp_54060⟩ := hsurj k hk q
    exact ⟨ξ ⟨i, hi⟩, by rw [hL, key ξ hξ, h_step_hyp_54060]⟩
  have h_inj_hyp_92 : Function.Injective L := LinearMap.injective_iff_surjective.mpr h_surj_hyp_68
  have hbij : Function.Bijective L := ⟨h_inj_hyp_92, h_surj_hyp_68⟩
  refine ⟨LinearEquiv.ofBijective L hbij, fun p r => ?_, fun ξ hξ => ?_⟩
  · simp only [LinearEquiv.ofBijective_apply, hL]
    have := key _ (h_step_hyp_62458 _ (hFg p) _ (hFg r))
    simp only [matrixDef_452, hFi] at this
    exact this
  · simp only [LinearEquiv.ofBijective_apply, hL]
    exact (key ξ hξ).symm

end MatrixLinearNs1636

theorem matrix_linear_eq_lem_13546 : IsMatrixLinearExistsPred334 := MatrixLinearNs1636.matrix_linear_eq_lem_8356 polynomial_rings_eq_lem_1172

theorem matrix_linear_eq_lem_2132 : IsMatrixLinearExistsPred434 := MatrixLinearNs1636.matrix_linear_eq_lem_9110 polynomial_rings_eq_lem_1172

end PolynomialRingsNs360.I
