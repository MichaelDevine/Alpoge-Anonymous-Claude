import Mathlib
import Proofs.PolynomialRings.EPolynomialRingsLe
import Proofs.PolynomialRings.GCoeffSumMem

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.E

namespace PolynomialRingsDerivNs

open MvPolynomial AbelianHeightsNs446.G

section Deriv

variable {n : ℕ}

theorem supp_mem_of_mvpoly_poly_lem_24 {j : Fin n} {g : MvPolynomial (Fin n) ℤ} {d : Fin n →₀ ℕ}
    (hd : d ∈ (pderiv j g).support) : d + Finsupp.single j 1 ∈ g.support := by
  rw [mem_support_iff, coeff_pderiv] at hd
  rw [mem_support_iff]
  intro h
  apply hd
  rw [h, zero_mul]

theorem deriv_subset_of_mvpoly_poly_lem_4 (j : Fin n) (g : MvPolynomial (Fin n) ℤ) :
    (pderiv j g).vars ⊆ g.vars := by
  intro i hi
  rw [mem_vars_iff_mem_support] at hi ⊢
  obtain ⟨d, hd, coreArithmeticDef_2274⟩ := hi
  refine ⟨d + Finsupp.single j 1, supp_mem_of_mvpoly_poly_lem_24 hd, ?_⟩
  rw [Finsupp.mem_support_iff] at coreArithmeticDef_2274 ⊢
  rw [Finsupp.add_apply]
  omega

theorem polynomial_rings_eq_lem_1582 (d : Fin n →₀ ℕ) (j : Fin n) (k : ℕ) :
    ((d + Finsupp.single j k).sum fun _ e => e) = (d.sum fun _ e => e) + k := by
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

theorem deriv_tot_deg_le_of_mvpoly_poly_lem_30 (j : Fin n) (g : MvPolynomial (Fin n) ℤ) :
    (pderiv j g).totalDegree ≤ g.totalDegree - 1 := by
  refine Finset.sup_le fun d hd => ?_
  have h := le_totalDegree (supp_mem_of_mvpoly_poly_lem_24 hd)
  rw [polynomial_rings_eq_lem_1582] at h
  omega

theorem deriv_tot_deg_eq_of_mvpoly_poly_lem {j : Fin n} {g : MvPolynomial (Fin n) ℤ} (hg : IsMvpolyPolyCoeffNeZeroPred6 j g)
    (h1 : 1 ≤ g.totalDegree) :
    IsMvpolyPolyCoeffNeZeroPred6 j (pderiv j g) ∧ (pderiv j g).totalDegree = g.totalDegree - 1 := by
  obtain ⟨core_arithmetic_eq_lem_15176, hc⟩ := hg
  have hc' : (pderiv j g).coeff (Finsupp.single j (g.totalDegree - 1)) ≠ 0 := by
    rw [coeff_pderiv, ← Finsupp.single_add, Nat.sub_add_cancel h1]
    refine mul_ne_zero hc ?_
    rw [Finsupp.single_eq_same]
    omega
  have IsPolyCoeffNatDegLePred6 : (pderiv j g).totalDegree = g.totalDegree - 1 := by
    refine le_antisymm (deriv_tot_deg_le_of_mvpoly_poly_lem_30 j g) ?_
    have h := le_totalDegree (mem_support_iff.mpr hc')
    rwa [Finsupp.sum_single_index rfl] at h
  refine ⟨⟨(deriv_subset_of_mvpoly_poly_lem_4 j g).trans core_arithmetic_eq_lem_15176, ?_⟩, IsPolyCoeffNatDegLePred6⟩
  rw [IsPolyCoeffNatDegLePred6]
  exact hc'

theorem deriv_tot_deg_le_of_mvpoly_poly_lem_34 {j : Fin n} {g : MvPolynomial (Fin n) ℤ} (hg : IsMvpolyPolyCoeffNeZeroPred6 j g) :
    ∀ k, k ≤ g.totalDegree →
      IsMvpolyPolyCoeffNeZeroPred6 j ((⇑(pderiv j))^[k] g) ∧ ((⇑(pderiv j))^[k] g).totalDegree = g.totalDegree - k
  | 0, _ => ⟨hg, rfl⟩
  | k + 1, hk => by
    obtain ⟨h1, h2⟩ := deriv_tot_deg_le_of_mvpoly_poly_lem_34 hg k (by omega)
    rw [Function.iterate_succ_apply']
    obtain ⟨h3, h4⟩ := deriv_tot_deg_eq_of_mvpoly_poly_lem h1 (by omega)
    exact ⟨h3, by omega⟩

theorem deriv_tot_deg_le_of_mvpoly_poly_lem_36 (j : Fin n) (g : MvPolynomial (Fin n) ℤ) : ∀ k,
    mvpolyPolySuppDef_6 ((⇑(pderiv j))^[k] g) ≤ g.totalDegree ^ k * mvpolyPolySuppDef_6 g ∧
      ((⇑(pderiv j))^[k] g).totalDegree ≤ g.totalDegree
  | 0 => by simp
  | k + 1 => by
    obtain ⟨h1, h2⟩ := deriv_tot_deg_le_of_mvpoly_poly_lem_36 j g k
    rw [Function.iterate_succ_apply']
    obtain ⟨h3, h4⟩ := deriv_supp_coeff_mem_lem (Fin n) j ((⇑(pderiv j))^[k] g)
    refine ⟨h3.trans ?_, h4.trans h2⟩
    calc ((⇑(pderiv j))^[k] g).totalDegree * mvpolyPolySuppDef_6 ((⇑(pderiv j))^[k] g)
        ≤ g.totalDegree * (g.totalDegree ^ k * mvpolyPolySuppDef_6 g) := Nat.mul_le_mul h2 h1
      _ = g.totalDegree ^ (k + 1) * mvpolyPolySuppDef_6 g := by ring

end Deriv

theorem polynomial_rings_le_lem_14 (T : ℕ) (h : 2 ≤ T) : T + 1 + 1 ≤ 2 ^ T := by
  obtain ⟨s, rfl⟩ : ∃ s, T = s + 1 := ⟨T - 1, by omega⟩
  have := @Nat.lt_two_pow_self s
  rw [pow_succ]
  omega

theorem polynomial_rings_le_lem_736 (δ : ℕ) (hδ : 1024 ≤ δ) : 1024 ≤ δ ^ 20000 :=
  hδ.trans (Nat.le_self_pow (by norm_num) δ)

theorem polynomial_rings_le_lem_566 (δ : ℕ) (hδ : 1024 ≤ δ) :
    (δ ^ 20000) ^ (δ ^ 20000) * (2 ^ (δ ^ 20000) * (δ ^ 20000 + 1 + 1) ^ (δ ^ 20000)) ≤
      2 ^ (δ ^ 50000) := by
  have hT := polynomial_rings_le_lem_736 δ hδ
  have h2 := polynomial_rings_le_lem_14 (δ ^ 20000) (by omega)
  have h_step_hyp_29764 : δ ^ 20000 * δ ^ 20000 = δ ^ 40000 := by rw [← pow_add]
  have h1 : δ ^ 20000 ≤ δ ^ 40000 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 3 * δ ^ 40000 ≤ δ ^ 50000 :=
    calc 3 * δ ^ 40000 ≤ δ * δ ^ 40000 := Nat.mul_le_mul_right _ (by omega)
      _ = δ ^ (40000 + 1) := (pow_succ' δ 40000).symm
      _ ≤ δ ^ 50000 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc (δ ^ 20000) ^ (δ ^ 20000) * (2 ^ (δ ^ 20000) * (δ ^ 20000 + 1 + 1) ^ (δ ^ 20000))
      ≤ (2 ^ (δ ^ 20000)) ^ (δ ^ 20000) * (2 ^ (δ ^ 20000) * (2 ^ (δ ^ 20000)) ^ (δ ^ 20000)) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
          (Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left h2 _))
    _ = 2 ^ (δ ^ 20000 * δ ^ 20000 + (δ ^ 20000 + δ ^ 20000 * δ ^ 20000)) := by
        rw [pow_add, pow_add, pow_mul]
    _ ≤ 2 ^ (δ ^ 50000) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem polynomial_rings_le_lem_318 (δ : ℕ) (hδ : 1024 ≤ δ) :
    2 ^ δ * (δ ^ 20000 + 1 + 1) ^ δ ≤ 2 ^ (δ ^ 50000) := by
  have hT := polynomial_rings_le_lem_736 δ hδ
  have h2 := polynomial_rings_le_lem_14 (δ ^ 20000) (by omega)
  have e1 : δ ^ 20000 * δ = δ ^ (20000 + 1) := (pow_succ δ 20000).symm
  have h4 : δ ≤ δ ^ (20000 + 1) := Nat.le_self_pow (by norm_num) δ
  have h5 : 2 * δ ^ (20000 + 1) ≤ δ ^ 50000 :=
    calc 2 * δ ^ (20000 + 1) ≤ δ * δ ^ (20000 + 1) := Nat.mul_le_mul_right _ (by omega)
      _ = δ ^ (20000 + 1 + 1) := (pow_succ' δ _).symm
      _ ≤ δ ^ 50000 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc 2 ^ δ * (δ ^ 20000 + 1 + 1) ^ δ ≤ 2 ^ δ * (2 ^ (δ ^ 20000)) ^ δ :=
        Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left h2 _)
    _ = 2 ^ (δ + δ ^ 20000 * δ) := by rw [pow_add, pow_mul]
    _ ≤ 2 ^ (δ ^ 50000) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem polynomial_rings_le_lem_280 (δ : ℕ) (hδ : 1024 ≤ δ) :
    2 ^ δ * (δ ^ 20000 + 1 + 1) ≤ 2 ^ (δ ^ 50000) := by
  have hT := polynomial_rings_le_lem_736 δ hδ
  have h2 := polynomial_rings_le_lem_14 (δ ^ 20000) (by omega)
  have h5 : δ * δ ^ 20000 ≤ δ ^ 50000 :=
    calc δ * δ ^ 20000 = δ ^ (20000 + 1) := (pow_succ' δ _).symm
      _ ≤ δ ^ 50000 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have core_arithmetic_eq_lem_23628 : 2 * δ ^ 20000 ≤ δ * δ ^ 20000 := Nat.mul_le_mul_right _ (by omega)
  have h7 : δ ≤ δ ^ 20000 := Nat.le_self_pow (by norm_num) δ
  calc 2 ^ δ * (δ ^ 20000 + 1 + 1) ≤ 2 ^ δ * 2 ^ (δ ^ 20000) := Nat.mul_le_mul le_rfl h2
    _ = 2 ^ (δ + δ ^ 20000) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ (δ ^ 50000) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1272 {F : Type} [Field F] (h1b : IsMvpolyPolyTotDegLePred10) (j : Fin 10) (c : Fin 10 → ℕ) (b : ℕ)
    (hb : ∀ i, c i ≤ b) (ξ : Fin 10 → F) (P : MvPolynomial (Fin 10) ℤ) :
    aeval (fun i => aeval ξ (IsMvpolyPolyLtPred6 j c i)) (bind₁ (wittSubspaceDef_454 j c) P) = aeval ξ P := by
  rw [aeval_bind₁]
  have hf : (fun i => aeval (fun i => aeval ξ (IsMvpolyPolyLtPred6 j c i)) (wittSubspaceDef_454 j c i)) = ξ := by
    funext i
    have e := (h1b 10 j c b hb (X i)).2.2.2.2.2.1
    rw [bind₁_X_right] at e
    exact (aeval_bind₁ ξ (IsMvpolyPolyLtPred6 j c) (wittSubspaceDef_454 j c i)).symm.trans (by rw [e, aeval_X])
  rw [hf]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_64 {σ : Type} (f : σ → MvPolynomial (Fin 10) ℤ) (φ : MvPolynomial σ ℤ)
    (hφ : φ.IsHomogeneous 1) (hf : ∀ i, (f i).IsHomogeneous 1) : (bind₁ f φ).IsHomogeneous 1 := by
  have h := hφ.eval₂ (algebraMap ℤ (MvPolynomial (Fin 10) ℤ)) f
    (fun r => by rw [algebraMap_eq]; exact isHomogeneous_C _ r) hf
  rw [one_mul] at h
  exact h

theorem matrix_linear_eq_lem_5782 (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) : (wittSubspaceDef_454 j c i).IsHomogeneous 1 := by
  unfold wittSubspaceDef_454
  split_ifs
  · have h := (isHomogeneous_C (Fin 10) (c i : ℤ)).mul (isHomogeneous_X ℤ j)
    rw [zero_add] at h
    exact (isHomogeneous_X ℤ i).add h
  · exact isHomogeneous_X ℤ i

theorem matrix_linear_prop_lem_222 (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) :
    (IsMvpolyPolyLtPred6 j c i).IsHomogeneous 1 := by
  unfold IsMvpolyPolyLtPred6
  split_ifs
  · have h := (isHomogeneous_C (Fin 10) (c i : ℤ)).mul (isHomogeneous_X ℤ j)
    rw [zero_add] at h
    exact (isHomogeneous_X ℤ i).sub h
  · exact isHomogeneous_X ℤ i

theorem mvpoly_poly_eq_lem_330 (i : Fin 10) : mvpolyPolySuppDef_6 (X i : MvPolynomial (Fin 10) ℤ) = 1 := by
  rw [X, ArtinGaloisCoreNs6.mvpoly_poly_supp_le_lem_116]
  rfl

theorem polynomial_rings_prop_lem_46 {F : Type} [Field F] [CharZero F] (δ : ℕ) (ξ : Fin 10 → F) :
    ArtinGaloisNs1996 0 δ ξ := by
  intro G hG core_arithmetic_eq_lem_15176 _
  have hd : G.totalDegree = 0 := by
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun s hs => ?_)
    have hs0 : s = 0 := by
      ext i
      by_contra h
      have hi : i ∈ G.vars := (mem_vars_iff_mem_support i).2 ⟨s, hs, Finsupp.mem_support_iff.mpr h⟩
      have := core_arithmetic_eq_lem_15176 hi
      simp [IsPolynomialRingsLtPred94] at this
    rw [hs0]
    simp
  have hG' := totalDegree_eq_zero_iff_eq_C.mp hd
  have hc : G.coeff 0 ≠ 0 := fun h => hG (by rw [hG', h, map_zero])
  rw [hG', aeval_C]
  simpa using hc

theorem matrix_linear_eq_lem_192 (h_step_hyp_62540 : IsMvpolyPolyTotDegExistsPred6) (h1b : IsMvpolyPolyTotDegLePred10) {F : Type} [Field F] [CharZero F] (x : Fin 10 → F)
    (z δ : ℕ) (hz : z + 1 ≤ 10) (hδ : 1024 ≤ δ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ)
    (hS : IsMvpolyPolyPropPred234 x (z + 1) δ ξ lam mu m) (hm : ∀ j : Fin 10, z + 1 ≤ j.val → mvpolyPolySuppDef_6 (m j) ≤ 2 ^ δ)
    (hl : ∀ i, mvpolyPolySuppDef_6 (lam i) ≤ 2 ^ δ ∧ mvpolyPolySuppDef_6 (mu i) ≤ 2 ^ δ) (hng : ¬ ArtinGaloisNs1996 (z + 1) δ ξ) :
    ∃ (val_fld_48 : Fin 10 → F) (h_step_hyp_60558 mu' m' : Fin 10 → MvPolynomial (Fin 10) ℤ),
      IsMvpolyPolyPropPred234 x z (δ ^ 50000) val_fld_48 h_step_hyp_60558 mu' m' ∧
        (∀ j : Fin 10, z ≤ j.val → mvpolyPolySuppDef_6 (m' j) ≤ 2 ^ (δ ^ 50000)) ∧
        ∀ i, mvpolyPolySuppDef_6 (h_step_hyp_60558 i) ≤ 2 ^ (δ ^ 50000) ∧ mvpolyPolySuppDef_6 (mu' i) ≤ 2 ^ (δ ^ 50000) := by
  classical
  obtain ⟨-, ⟨hlh, h_le_hyp_5840, hlm, hml⟩, hx, h_eq_hyp_6180, h_mem_hyp_1406⟩ := hS
  unfold ArtinGaloisNs1996 at hng
  push_neg at hng
  obtain ⟨G, h_ne_zero_hyp_1506, h_step_hyp_25874, ⟨h_eq_hyp_7670, h_step_hyp_55716⟩, hGξ⟩ := hng
  have hT : ConvexMeasureNs86 δ = δ ^ 20000 := by unfold ConvexMeasureNs86; rfl
  rw [hT] at h_eq_hyp_7670 h_step_hyp_55716
  have h_eq_hyp_1684 := polynomial_rings_le_lem_736 δ hδ
  obtain ⟨ideal_zmod_eventually_lem, hj0⟩ : ∃ ideal_zmod_eventually_lem : Fin 10, ideal_zmod_eventually_lem.val = z := ⟨⟨z, by omega⟩, rfl⟩
  have h_eq_hyp_696 : G.vars ⊆ IsPolynomialRingsLePred ideal_zmod_eventually_lem := by
    intro i hi
    have h := h_step_hyp_25874 hi
    simp only [IsPolynomialRingsLtPred94, IsPolynomialRingsLePred, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    rw [Fin.le_def]
    omega
  obtain ⟨c, hcb, -, -, hlead⟩ := h_step_hyp_62540 10 ideal_zmod_eventually_lem G h_ne_zero_hyp_1506 h_eq_hyp_696 ℚ 1 0 (Or.inl one_ne_zero)
  have h_le_hyp_12374 : ∀ i, c i ≤ δ ^ 20000 + 1 := fun i => (hcb i).trans (by omega)
  have E := h1b 10 ideal_zmod_eventually_lem c (δ ^ 20000 + 1) h_le_hyp_12374
  obtain ⟨val_fld_48, h_step_hyp_30254⟩ : ∃ val_fld_48 : Fin 10 → F, val_fld_48 = fun i => aeval ξ (IsMvpolyPolyLtPred6 ideal_zmod_eventually_lem c i) := ⟨_, rfl⟩
  have zmodDef_48 : ∀ P, aeval val_fld_48 (bind₁ (wittSubspaceDef_454 ideal_zmod_eventually_lem c) P) = aeval ξ P := by
    intro P
    rw [h_step_hyp_30254]
    exact polynomial_rings_eq_of_mvpoly_poly_lem_1272 h1b ideal_zmod_eventually_lem c _ h_le_hyp_12374 ξ P
  set H := bind₁ (wittSubspaceDef_454 ideal_zmod_eventually_lem c) G with h_step_hyp_47006
  have h_tot_deg_hyp_2 : H.totalDegree = G.totalDegree := (E G).1
  have h_le_hyp_10888 : mvpolyPolySuppDef_6 H ≤ 2 ^ (δ ^ 20000) * (δ ^ 20000 + 1 + 1) ^ (δ ^ 20000) :=
    (E G).2.2.1.trans (Nat.mul_le_mul h_step_hyp_55716 (Nat.pow_le_pow_right (by omega) h_eq_hyp_7670))
  have h_ne_zero_hyp_280 : aeval val_fld_48 H = 0 := by rw [zmodDef_48]; exact hGξ
  have h_step_hyp_56208 : aeval val_fld_48 ((⇑(pderiv ideal_zmod_eventually_lem))^[H.totalDegree] H) ≠ 0 := by
    obtain ⟨⟨-, hc⟩, hd⟩ := deriv_tot_deg_le_of_mvpoly_poly_lem_34 hlead H.totalDegree le_rfl
    rw [Nat.sub_self] at hd
    rw [hd, Finsupp.single_zero] at hc
    rw [totalDegree_eq_zero_iff_eq_C.mp hd, aeval_C]
    simpa using hc
  have hex : ∃ k, aeval val_fld_48 ((⇑(pderiv ideal_zmod_eventually_lem))^[k] H) ≠ 0 := ⟨_, h_step_hyp_56208⟩
  have h_eq_hyp_1716 := Nat.find_spec hex
  have h_tot_deg_le_hyp_66 : Nat.find hex ≤ H.totalDegree := Nat.find_min' hex h_step_hyp_56208
  have h_ne_zero_hyp_1920 : Nat.find hex ≠ 0 := by
    intro h
    rw [h] at h_eq_hyp_1716
    exact h_eq_hyp_1716 h_ne_zero_hyp_280
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := ⟨Nat.find hex - 1, by omega⟩
  have primeZmodDef_58 : ¬ (aeval val_fld_48 ((⇑(pderiv ideal_zmod_eventually_lem))^[k] H) ≠ 0) := Nat.find_min hex (by omega)
  push_neg at primeZmodDef_58
  rw [hk, Function.iterate_succ_apply'] at h_eq_hyp_1716
  obtain ⟨h_eq_hyp_8506, hdk⟩ := deriv_tot_deg_le_of_mvpoly_poly_lem_34 hlead k (by omega)
  have h_step_hyp_18604 : mvpolyPolySuppDef_6 ((⇑(pderiv ideal_zmod_eventually_lem))^[k] H) ≤ 2 ^ (δ ^ 50000) := by
    refine ((deriv_tot_deg_le_of_mvpoly_poly_lem_36 ideal_zmod_eventually_lem H k).1.trans ?_).trans (polynomial_rings_le_lem_566 δ hδ)
    refine Nat.mul_le_mul ?_ h_le_hyp_10888
    exact (Nat.pow_le_pow_left (by omega) k).trans (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨m', hm'⟩ : ∃ m' : Fin 10 → MvPolynomial (Fin 10) ℤ,
      m' = fun j => if j = ideal_zmod_eventually_lem then (⇑(pderiv ideal_zmod_eventually_lem))^[k] H else bind₁ (wittSubspaceDef_454 ideal_zmod_eventually_lem c) (m j) :=
    ⟨_, rfl⟩
  have h_ne_zero_hyp_428 : m' ideal_zmod_eventually_lem = (⇑(pderiv ideal_zmod_eventually_lem))^[k] H := by rw [hm']; simp
  have h_le_hyp_5130 : ∀ j, j ≠ ideal_zmod_eventually_lem → m' j = bind₁ (wittSubspaceDef_454 ideal_zmod_eventually_lem c) (m j) := by
    intro j hj
    rw [hm']
    simp [hj]
  have hlt : ∀ j : Fin 10, z ≤ j.val → j ≠ ideal_zmod_eventually_lem → ideal_zmod_eventually_lem < j ∧ z + 1 ≤ j.val := by
    intro j hj coeff_ne_zero_of_val_lem
    have : j.val ≠ z := fun h => coeff_ne_zero_of_val_lem (Fin.ext (h.trans hj0.symm))
    exact ⟨by rw [Fin.lt_def]; omega, by omega⟩
  have h_le_hyp_10266 : δ ≤ δ ^ 50000 := Nat.le_self_pow (by norm_num) δ
  have h_le_hyp_6890 : δ ^ 20000 ≤ δ ^ 50000 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hsq : 2 ^ (δ ^ 50000) ≤ 2 ^ ((δ ^ 50000) ^ 2) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.le_self_pow (by norm_num) _)
  have hmn : ∀ j : Fin 10, z ≤ j.val → mvpolyPolySuppDef_6 (m' j) ≤ 2 ^ (δ ^ 50000) := by
    intro j hj
    by_cases coeff_ne_zero_of_val_lem : j = ideal_zmod_eventually_lem
    · rw [coeff_ne_zero_of_val_lem, h_ne_zero_hyp_428]
      exact h_step_hyp_18604
    · rw [h_le_hyp_5130 j coeff_ne_zero_of_val_lem]
      obtain ⟨-, hdj, -⟩ := h_eq_hyp_6180 j (hlt j hj coeff_ne_zero_of_val_lem).2
      refine ((E (m j)).2.2.1.trans ?_).trans (polynomial_rings_le_lem_318 δ hδ)
      exact Nat.mul_le_mul (hm j (hlt j hj coeff_ne_zero_of_val_lem).2) (Nat.pow_le_pow_right (by omega) hdj)
  have hln : ∀ i, mvpolyPolySuppDef_6 (bind₁ (wittSubspaceDef_454 ideal_zmod_eventually_lem c) (lam i)) ≤ 2 ^ (δ ^ 50000) ∧
      mvpolyPolySuppDef_6 (bind₁ mu (IsMvpolyPolyLtPred6 ideal_zmod_eventually_lem c i)) ≤ 2 ^ (δ ^ 50000) := by
    intro i
    constructor
    · refine ((E (lam i)).2.2.1.trans ?_).trans (polynomial_rings_le_lem_280 δ hδ)
      refine Nat.mul_le_mul (hl i).1 ?_
      exact (Nat.pow_le_pow_right (by omega) (hlh i).1.totalDegree_le).trans (pow_one _).le
    · have e1 : (IsMvpolyPolyLtPred6 ideal_zmod_eventually_lem c i).totalDegree = 1 := by
        have h := (E (X i)).2.1
        rwa [bind₁_X_right, totalDegree_X] at h
      have e2 : mvpolyPolySuppDef_6 (IsMvpolyPolyLtPred6 ideal_zmod_eventually_lem c i) ≤ δ ^ 20000 + 1 + 1 := by
        have h := (E (X i)).2.2.2.1
        rwa [bind₁_X_right, totalDegree_X, mvpoly_poly_eq_lem_330, one_mul, pow_one] at h
      have hsub := (supp_coeff_sum_mem_lem_48 (Fin 10) (Fin 10) (IsMvpolyPolyLtPred6 ideal_zmod_eventually_lem c i) mu).1 (2 ^ δ)
        Nat.one_le_two_pow (fun k => (hl k).2)
      rw [e1, pow_one] at hsub
      refine (hsub.trans ?_).trans (polynomial_rings_le_lem_280 δ hδ)
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul le_rfl e2
  refine ⟨val_fld_48, fun i => bind₁ (wittSubspaceDef_454 ideal_zmod_eventually_lem c) (lam i), fun i => bind₁ mu (IsMvpolyPolyLtPred6 ideal_zmod_eventually_lem c i), m', ?_,
    hmn, hln⟩
  unfold IsMvpolyPolyPropPred234 IsMvpolyPolyMvpolyLePred CoreArithmeticNs1322
  refine ⟨by omega, ⟨fun i => ⟨polynomial_rings_prop_of_mvpoly_poly_lem_64 _ _ (hlh i).1 (matrix_linear_eq_lem_5782 ideal_zmod_eventually_lem c), (hln i).1.trans hsq⟩,
    fun i => ⟨polynomial_rings_prop_of_mvpoly_poly_lem_64 _ _ (matrix_linear_prop_lem_222 ideal_zmod_eventually_lem c i) (fun k => (h_le_hyp_5840 k).1), (hln i).2.trans hsq⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i
    rw [bind₁_bind₁]
    have e : (fun k' => bind₁ (fun k => bind₁ (wittSubspaceDef_454 ideal_zmod_eventually_lem c) (lam k)) (mu k')) = wittSubspaceDef_454 ideal_zmod_eventually_lem c := by
      funext k'
      rw [← bind₁_bind₁, hlm k', bind₁_X_right]
    rw [e]
    have e2 := (E (X i)).2.2.2.2.1
    rwa [bind₁_X_right] at e2
  · intro i
    rw [bind₁_bind₁]
    have e : (fun k' => bind₁ (fun k => bind₁ mu (IsMvpolyPolyLtPred6 ideal_zmod_eventually_lem c k)) (wittSubspaceDef_454 ideal_zmod_eventually_lem c k')) = mu := by
      funext k'
      have e2 := (E (X k')).2.2.2.2.2.1
      rw [bind₁_X_right] at e2
      rw [← bind₁_bind₁, e2, bind₁_X_right]
    rw [e, hml i]
  · intro i
    rw [zmodDef_48]
    exact hx i
  · intro j hj
    refine ⟨?_, ?_, (hmn j hj).trans hsq⟩
    · by_cases coeff_ne_zero_of_val_lem : j = ideal_zmod_eventually_lem
      · rw [coeff_ne_zero_of_val_lem, h_ne_zero_hyp_428]
        exact ⟨h_eq_hyp_8506, by omega⟩
      · rw [h_le_hyp_5130 j coeff_ne_zero_of_val_lem]
        obtain ⟨⟨hL, hpos⟩, -, -⟩ := h_eq_hyp_6180 j (hlt j hj coeff_ne_zero_of_val_lem).2
        exact ⟨((E (m j)).2.2.2.2.2.2 j (hlt j hj coeff_ne_zero_of_val_lem).1).1 hL, by rw [(E (m j)).1]; exact hpos⟩
    · by_cases coeff_ne_zero_of_val_lem : j = ideal_zmod_eventually_lem
      · rw [coeff_ne_zero_of_val_lem, h_ne_zero_hyp_428, hdk]
        omega
      · rw [h_le_hyp_5130 j coeff_ne_zero_of_val_lem, (E (m j)).1]
        exact (h_eq_hyp_6180 j (hlt j hj coeff_ne_zero_of_val_lem).2).2.1.trans h_le_hyp_10266
  · intro j hj
    by_cases coeff_ne_zero_of_val_lem : j = ideal_zmod_eventually_lem
    · rw [coeff_ne_zero_of_val_lem, h_ne_zero_hyp_428]
      exact ⟨primeZmodDef_58, h_eq_hyp_1716⟩
    · rw [h_le_hyp_5130 j coeff_ne_zero_of_val_lem, ((E (m j)).2.2.2.2.2.2 j (hlt j hj coeff_ne_zero_of_val_lem).1).2, zmodDef_48, zmodDef_48]
      exact h_mem_hyp_1406 j (hlt j hj coeff_ne_zero_of_val_lem).2

theorem core_arithmetic_prop_lem_28 (h_step_hyp_62540 : IsMvpolyPolyTotDegExistsPred6) (h1b : IsMvpolyPolyTotDegLePred10) {F : Type} [Field F] [CharZero F] (x : Fin 10 → F)
    (K : ℕ) (hK : 1024 ≤ K) :
    ∀ z : ℕ, z ≤ 10 → ∀ δ : ℕ, K ≤ δ → δ ≤ K ^ (50000 ^ (10 - z)) →
      ∀ (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ),
        IsMvpolyPolyPropPred234 x z δ ξ lam mu m → (∀ j : Fin 10, z ≤ j.val → mvpolyPolySuppDef_6 (m j) ≤ 2 ^ δ) →
        (∀ i, mvpolyPolySuppDef_6 (lam i) ≤ 2 ^ δ ∧ mvpolyPolySuppDef_6 (mu i) ≤ 2 ^ δ) →
        ∃ z δ : ℕ, K ≤ δ ∧ δ ≤ K ^ (50000 ^ 10) ∧
          ∃ (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ),
            IsMvpolyPolyPropPred234 x z δ ξ lam mu m ∧ ArtinGaloisNs1996 z δ ξ ∧
              (∀ j : Fin 10, z ≤ j.val → mvpolyPolySuppDef_6 (m j) ≤ 2 ^ δ) ∧
              ∀ i, mvpolyPolySuppDef_6 (lam i) ≤ 2 ^ δ ∧ mvpolyPolySuppDef_6 (mu i) ≤ 2 ^ δ := by
  intro z
  induction z with
  | zero =>
    intro _ δ h_le_hyp_11792 hδ ξ lam mu m hS hm hl
    rw [Nat.sub_zero] at hδ
    exact ⟨0, δ, h_le_hyp_11792, hδ, ξ, lam, mu, m, hS, polynomial_rings_prop_lem_46 δ ξ, hm, hl⟩
  | succ z ih =>
    intro hz δ h_le_hyp_11792 hδ ξ lam mu m hS hm hl
    by_cases hg : ArtinGaloisNs1996 (z + 1) δ ξ
    · exact ⟨z + 1, δ, h_le_hyp_11792, hδ.trans (Nat.pow_le_pow_right (by omega)
        (Nat.pow_le_pow_right (by norm_num) (by omega))), ξ, lam, mu, m, hS, hg, hm, hl⟩
    · obtain ⟨val_fld_48, h_step_hyp_60558, mu', m', hS', hm', hl'⟩ :=
        matrix_linear_eq_lem_192 h_step_hyp_62540 h1b x z δ hz (hK.trans h_le_hyp_11792) ξ lam mu m hS hm hl hg
      refine ih (by omega) (δ ^ 50000) (h_le_hyp_11792.trans (Nat.le_self_pow (by norm_num) δ)) ?_
        val_fld_48 h_step_hyp_60558 mu' m' hS' hm' hl'
      have e : 10 - z = 10 - (z + 1) + 1 := by omega
      calc δ ^ 50000 ≤ (K ^ (50000 ^ (10 - (z + 1)))) ^ 50000 := Nat.pow_le_pow_left hδ _
        _ = K ^ (50000 ^ (10 - z)) := by
          rw [e, pow_succ (50000 : ℕ) (10 - (z + 1)), pow_mul]

end PolynomialRingsDerivNs

open MvPolynomial AbelianHeightsNs446.G

theorem polynomial_rings_le_lem_1062 (h_step_hyp_62540 : IsMvpolyPolyTotDegExistsPred6) (h1b : IsMvpolyPolyTotDegLePred10) : EuclideanPlaneR2 := by
  intro F _ _ x K hK
  have hsq : 1 ≤ 2 ^ (K ^ 2) := Nat.one_le_two_pow
  have hK1 : 1 ≤ 2 ^ K := Nat.one_le_two_pow
  refine PolynomialRingsDerivNs.core_arithmetic_prop_lem_28 h_step_hyp_62540 h1b x K hK 10 le_rfl K le_rfl ?_ x (fun i => X i) (fun i => X i)
    (fun _ => 0) ?_ ?_ ?_
  · rw [Nat.sub_self, pow_zero, pow_one]
  · unfold IsMvpolyPolyPropPred234 IsMvpolyPolyMvpolyLePred CoreArithmeticNs1322
    refine ⟨le_rfl, ⟨fun i => ⟨isHomogeneous_X ℤ i, ?_⟩, fun i => ⟨isHomogeneous_X ℤ i, ?_⟩,
      fun i => bind₁_X_right _ _, fun i => bind₁_X_right _ _⟩, fun i => aeval_X _ _,
      fun j hj => absurd hj (by have := j.isLt; omega),
      fun j hj => absurd hj (by have := j.isLt; omega)⟩
    · rw [PolynomialRingsDerivNs.mvpoly_poly_eq_lem_330]; exact hsq
    · rw [PolynomialRingsDerivNs.mvpoly_poly_eq_lem_330]; exact hsq
  · intro j hj
    exact absurd hj (by have := j.isLt; omega)
  · intro i
    rw [PolynomialRingsDerivNs.mvpoly_poly_eq_lem_330]
    exact ⟨hK1, hK1⟩

end AbelianHeightsNs446.E
