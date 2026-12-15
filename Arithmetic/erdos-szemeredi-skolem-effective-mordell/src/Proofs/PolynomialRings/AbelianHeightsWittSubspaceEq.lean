module
public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyTotPart2
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.CurveReduction.EffectiveForm

private theorem witt_subspace_eq_lem_1580 {σ : Type} (z : σ → ℤ) (p : MvPolynomial σ ℤ) :
    aeval (fun i => (z i : ℚ)) p = (eval z p : ℚ) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem tot_deg_le_of_mvpoly_poly_lem_354 {σ S : Type} [CommRing S] (f : ℤ →+* S)
    (p : MvPolynomial σ ℤ) : (map f p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset f p)

private theorem card_supp_le_of_mvpoly_poly_lem_30 {σ : Type} [Fintype σ] {P : MvPolynomial σ ℤ} {d : ℕ}
    (hP : P.totalDegree ≤ d) : P.support.card ≤ (d + 1) ^ Fintype.card σ := by
  classical
  have hmaps : ∀ m ∈ P.support,
      (fun i => m i) ∈ Fintype.piFinset fun _ : σ => Finset.range (d + 1) := by
    intro m hm
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range, Nat.lt_succ_iff]
    refine le_trans ?_ ((le_totalDegree hm).trans hP)
    by_cases hi : m i = 0
    · rw [hi]; exact Nat.zero_le _
    · exact Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr hi)
  calc P.support.card ≤ (Fintype.piFinset fun _ : σ => Finset.range (d + 1)).card :=
        Finset.card_le_card_of_injOn (fun m => fun i => m i) (fun m hm => hmaps m hm)
          (fun m _ m' _ h => Finsupp.ext fun i => congrFun h i)
    _ = (d + 1) ^ Fintype.card σ := by simp [Fintype.card_piFinset]

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_160 {σ : Type} [Fintype σ] {P : MvPolynomial σ ℤ} {d c n g : ℕ}
    (hcard : Fintype.card σ ≤ n) (IsPolyCoeffNatDegLePred6 : P.totalDegree ≤ d) (hc : ∀ a, |P.coeff a| ≤ c)
    (matrix_linear_eq_lem_5466 : d ≤ g) (hnorm : c * (d + 1) ^ n ≤ 2 ^ g) : Bounded2 g P := by
  refine ⟨IsPolyCoeffNatDegLePred6.trans matrix_linear_eq_lem_5466, ?_⟩
  calc ∑ a ∈ P.support, (P.coeff a).natAbs ≤ ∑ _a ∈ P.support, c :=
        Finset.sum_le_sum fun a _ => by
          have h := hc a
          rw [← Int.natCast_natAbs] at h
          exact_mod_cast h
    _ = P.support.card * c := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (d + 1) ^ n * c := Nat.mul_le_mul_right _
        ((card_supp_le_of_mvpoly_poly_lem_30 IsPolyCoeffNatDegLePred6).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hcard))
    _ ≤ 2 ^ g := by rw [Nat.mul_comm]; exact hnorm

private theorem mvpoly_poly_le_lem_176 (m d n : ℕ) : m * (d + 1) ^ n ≤ 2 ^ (m + d * n) := by
  rw [pow_add, pow_mul]
  exact Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left Nat.lt_two_pow_self _)

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_898 {σ : Type} {g g' k : ℕ} {P Q : MvPolynomial σ ℤ}
    (hP : Bounded2 g P) (hQ : Bounded2 g' Q) : Bounded2 (k * g + g') (P ^ k * Q) :=
  (combinatorics_graph_eq_lem_6106 σ σ (k * g) g' (P ^ k) Q).2.2.2.2.2.2.1
    ((combinatorics_graph_eq_lem_6106 σ σ g g P P).2.2.2.2.2.2.2.1 hP k) hQ

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_220 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  (combinatorics_graph_eq_lem_6106 σ σ g g' P P).1 h hP

theorem polynomial_rings_eq_lem_730 : IsPolynomialRingsEqPred1154 := by
  intro G₁ G₂ T MatrixLinearNs730 h_step_hyp_11906 h_step_hyp_55808 h_mem_hyp_1476 h_step_hyp_4168 ι κ _ _ _ ρ D N hρ h_tot_deg_le_hyp_78 h_step_hyp_3686 z hz hDz
  obtain ⟨h_card_le_hyp_66, h_card_hyp_152, h_le_hyp_10892⟩ := hρ
  obtain ⟨g₀, hg₀⟩ : ∃ g, g = polynomialRingsDef_432 N := ⟨_, rfl⟩
  obtain ⟨s₁, hs₁⟩ : ∃ s, s = polynomialRingsDef_1238 (G₁ g₀) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = T s₁ * (N + 1) := ⟨_, rfl⟩
  obtain ⟨g₂, hg₂⟩ : ∃ g, g = (a + 1) * (s₁ + 1) * (g₀ + 1) + 2 := ⟨_, rfl⟩
  have hsize : polynomialRingsDef_1206 G₁ G₂ T N = s₁ + G₂ g₂ ^ N * 2 ^ s₁ := by
    subst hg₀ hs₁ ha hg₂; rfl
  rw [hsize]
  have h_le_hyp_12988 : N ≤ g₀ := by rw [hg₀, polynomialRingsDef_432]; nlinarith
  have h_le_hyp_1792 : 2 * N + 1 ≤ g₀ := by rw [hg₀, polynomialRingsDef_432]; nlinarith
  have h_le_hyp_1990 : g₀ ≤ g₂ := by
    rw [hg₂]; nlinarith [Nat.zero_le (a * s₁ * g₀), Nat.zero_le (a * g₀), Nat.zero_le (s₁ * g₀)]
  have h_step_hyp_60406 : N * (N + 1) ^ N ≤ 2 ^ g₀ :=
    (mvpoly_poly_le_lem_176 N N N).trans
      (Nat.pow_le_pow_right two_pos (by rw [hg₀, polynomialRingsDef_432]; nlinarith))
  have h_le_hyp_6126 : G₁ g₀ ≤ s₁ := by
    rw [hs₁, polynomialRingsDef_1238]; exact Nat.le_add_left_of_le (Nat.le_mul_of_pos_left _ two_pos)
  have h_le_hyp_2112 : s₁ + s₁ * N ≤ g₂ := by
    have h1 : s₁ * (N + 1) ≤ (s₁ + 1) * (g₀ + 1) :=
      Nat.mul_le_mul (Nat.le_succ _) (Nat.succ_le_succ h_le_hyp_12988)
    have h2 : (s₁ + 1) * (g₀ + 1) ≤ (a + 1) * (s₁ + 1) * (g₀ + 1) := by
      rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    rw [hg₂]; nlinarith
  have h_le_hyp_5108 : a * G₁ g₀ + g₀ ≤ g₂ := by
    have := Nat.mul_le_mul_left a h_le_hyp_6126
    rw [hg₂]
    nlinarith [Nat.zero_le (a * s₁ * g₀), Nat.zero_le (a * g₀), Nat.zero_le (s₁ * g₀)]
  have h_eq_hyp_7468 : ∀ j, Bounded2 g₀ (ρ j) := fun j =>
    polynomial_rings_prop_of_mvpoly_poly_lem_160 h_card_le_hyp_66 (h_le_hyp_10892 j).1 (h_le_hyp_10892 j).2 h_le_hyp_12988 h_step_hyp_60406
  have h_step_hyp_40508 : Bounded2 g₀ D := polynomial_rings_prop_of_mvpoly_poly_lem_160 h_card_le_hyp_66 h_tot_deg_le_hyp_78 h_step_hyp_3686 h_le_hyp_12988 h_step_hyp_60406
  obtain ⟨𝒟, h_step_hyp_23820, h_step_hyp_48846⟩ := h_step_hyp_11906 ι ℚ g₀ (Set.range ρ) D (fun i => (z i : ℚ))
    (h_card_le_hyp_66.trans h_le_hyp_12988) (by rintro _ ⟨j, rfl⟩; exact h_eq_hyp_7468 j) h_step_hyp_40508
    (by rintro _ ⟨j, rfl⟩; rw [witt_subspace_eq_lem_1580, hz j, Int.cast_zero])
    (by rw [witt_subspace_eq_lem_1580]; exact_mod_cast hDz)
  obtain ⟨V₀, h_step_hyp_60852, h_step_hyp_30408, h_step_hyp_58768⟩ := h_step_hyp_55808 ι 𝒟 (G₁ g₀) h_step_hyp_23820
  rw [← hs₁] at h_step_hyp_60852
  have h_mem_hyp_1406 : ∀ (S : Type) [Field S] (x : ι → S), (∀ i, aeval x (V₀.eqn i) = 0) →
      aeval x V₀.Δ ≠ 0 → ∀ j, aeval x (ρ j) = 0 := by
    intro S _ x hx hΔ j
    have hrel : IsWittMvpolyPolyEqZeroPred2 (Set.range 𝒟.rel) x := by
      rintro _ ⟨l, rfl⟩
      have hle : Ideal.span (Set.range V₀.eqn) ≤
          RingHom.ker (aeval x : MvPolynomial ι ℤ →ₐ[ℤ] S) := by
        rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact RingHom.mem_ker.mpr (hx i)
      exact RingHom.mem_ker.mp (hle (by rw [h_step_hyp_58768]; exact Ideal.subset_span ⟨l, rfl⟩))
    exact h_step_hyp_48846.inside S x hrel (by rwa [← h_step_hyp_30408]) _ ⟨j, rfl⟩
  have h_eq_hyp_4600 : ∀ j, ∃ y : V₀.dependent → MvPolynomial ι ℚ,
      map (Int.castRingHom ℚ) (V₀.Δ ^ a * ρ j) =
        ∑ i, map (Int.castRingHom ℚ) (V₀.eqn i) * y i := by
    intro j
    obtain ⟨c, -, hc⟩ := h_mem_hyp_1476 ι V₀ s₁ h_step_hyp_60852 ℚ (map (Int.castRingHom ℚ) (ρ j)) (by
      intro S _ _ x hx hΔ
      rw [← algebraMap_int_eq, aeval_map_algebraMap]
      exact h_mem_hyp_1406 S x hx hΔ j)
    set e := T s₁ * ((map (Int.castRingHom ℚ) (ρ j)).totalDegree + 1) with h_step_hyp_55846
    have he : e ≤ a := by
      rw [h_step_hyp_55846, ha]
      exact Nat.mul_le_mul_left _ (Nat.succ_le_succ ((tot_deg_le_of_mvpoly_poly_lem_354 _ _).trans (h_le_hyp_10892 j).1))
    have deriv_coeff_nat_deg_le_lem_6 : map (Int.castRingHom ℚ) V₀.Δ ^ a =
        map (Int.castRingHom ℚ) V₀.Δ ^ (a - e) * map (Int.castRingHom ℚ) V₀.Δ ^ e := by
      rw [← pow_add, Nat.sub_add_cancel he]
    refine ⟨fun i => map (Int.castRingHom ℚ) V₀.Δ ^ (a - e) * c i, ?_⟩
    rw [map_mul, map_pow, deriv_coeff_nat_deg_le_lem_6, mul_assoc, hc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h_card_le_hyp_356 : Fintype.card ι + Fintype.card Unit + Fintype.card V₀.dependent ≤ g₂ := by
    rw [Fintype.card_unit, Fintype.card_coe]
    have := V₀.dependent.card_le_univ
    omega
  have h_step_hyp_59746 : ∀ i, Bounded2 g₂ (V₀.eqn i) := fun i =>
    polynomial_rings_prop_of_mvpoly_poly_lem_160 h_card_le_hyp_66 (h_step_hyp_60852.2.1 i).1 (h_step_hyp_60852.2.1 i).2 (by omega)
      ((mvpoly_poly_le_lem_176 s₁ s₁ N).trans (Nat.pow_le_pow_right two_pos h_le_hyp_2112))
  have h_le_hyp_3448 : ∀ j, Bounded2 g₂ (V₀.Δ ^ a * ρ j) := fun j => by
    rw [h_step_hyp_30408]; exact polynomial_rings_prop_of_mvpoly_poly_lem_220 h_le_hyp_5108 (polynomial_rings_prop_of_mvpoly_poly_lem_898 h_step_hyp_23820.val_fld_5412 (h_eq_hyp_7468 j))
  have h_exists_hyp_20 : ∀ j, ∃ (M : ℕ) (y : V₀.dependent → MvPolynomial ι ℤ), 0 < M ∧ M ≤ G₂ g₂ ∧
      ∑ i, V₀.eqn i * y i = M • (V₀.Δ ^ a * ρ j) := by
    intro j
    obtain ⟨y, hy⟩ := h_eq_hyp_4600 j
    obtain ⟨M, x, prop_fld_1538, hM, -, hx⟩ := h_step_hyp_4168 g₂ ι Unit V₀.dependent
      (Matrix.of fun _ i => V₀.eqn i) (fun _ => V₀.Δ ^ a * ρ j)
      ⟨h_card_le_hyp_356, fun _ i => h_step_hyp_59746 i⟩ (fun _ => h_le_hyp_3448 j) ⟨y, funext fun _ => by
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
          Function.comp_apply]
        exact hy.symm⟩
    refine ⟨M, x, prop_fld_1538, hM, ?_⟩
    have := congrFun hx ()
    simpa only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply] using this
  choose M y prop_fld_1538 hM hy using h_exists_hyp_20
  have h_abs_le_hyp_186 : (∏ j, M j) * s₁ ≤ s₁ + G₂ g₂ ^ N * 2 ^ s₁ := by
    by_cases hG : G₂ g₂ = 0
    · have h1 : ∏ j, M j = 1 := Finset.prod_eq_one fun j _ => by
        have := prop_fld_1538 j; have := hM j; omega
      rw [h1]; omega
    · have h1 : ∏ j, M j ≤ G₂ g₂ ^ N :=
        calc ∏ j, M j ≤ ∏ _j : κ, G₂ g₂ :=
              Finset.prod_le_prod fun j _ => hM j
          _ = G₂ g₂ ^ Fintype.card κ := by rw [Finset.prod_const, Finset.card_univ]
          _ ≤ G₂ g₂ ^ N := Nat.pow_le_pow_right (Nat.pos_of_ne_zero hG) h_card_hyp_152
      calc (∏ j, M j) * s₁ ≤ G₂ g₂ ^ N * 2 ^ s₁ :=
            Nat.mul_le_mul h1 Nat.lt_two_pow_self.le
        _ ≤ s₁ + G₂ g₂ ^ N * 2 ^ s₁ := Nat.le_add_left _ _
  have h_step_hyp_22928 : ∀ i, eval z (V₀.eqn i) = 0 := by
    intro i
    have hle : Ideal.span (Set.range 𝒟.rel) ≤
        RingHom.ker (aeval (fun l => (z l : ℚ)) : MvPolynomial ι ℤ →ₐ[ℤ] ℚ) := by
      rw [Ideal.span_le]; rintro _ ⟨l, rfl⟩; exact RingHom.mem_ker.mpr (h_step_hyp_48846.zero _ ⟨l, rfl⟩)
    have h := RingHom.mem_ker.mp (hle (by rw [← h_step_hyp_58768]; exact Ideal.subset_span ⟨i, rfl⟩))
    rw [witt_subspace_eq_lem_1580] at h
    exact_mod_cast h
  have h_abs_hyp_52 : eval z V₀.Δ ≠ 0 := by
    have h := h_step_hyp_48846.ne_zero
    rw [← h_step_hyp_30408, witt_subspace_eq_lem_1580] at h
    exact_mod_cast h
  refine ⟨⟨V₀.dependent, V₀.eqn, C ((∏ j, M j : ℕ) : ℤ) * V₀.Δ,
    V₀.matrix_det_dvd_fld.trans (dvd_mul_left _ _)⟩, ?_, h_step_hyp_22928, ?_, ?_⟩
  · refine ⟨h_step_hyp_60852.1.trans (Nat.le_add_right _ _), fun i => ⟨(h_step_hyp_60852.2.1 i).1.trans
      (Nat.le_add_right _ _), fun m => le_trans ((h_step_hyp_60852.2.1 i).2 m)
        (by exact_mod_cast Nat.le_add_right s₁ _)⟩, ?_, ?_⟩
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact h_step_hyp_60852.2.2.1.trans (Nat.le_add_right _ _)
    · intro m
      dsimp only
      rw [coeff_C_mul, abs_mul, Nat.abs_cast]
      calc ((∏ j, M j : ℕ) : ℤ) * |V₀.Δ.coeff m| ≤ ((∏ j, M j : ℕ) : ℤ) * (s₁ : ℤ) :=
            mul_le_mul_of_nonneg_left (h_step_hyp_60852.2.2.2 m) (Nat.cast_nonneg _)
        _ ≤ _ := by exact_mod_cast h_abs_le_hyp_186
  · dsimp only
    rw [eval_mul, eval_C]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ => (prop_fld_1538 j).ne'))
      h_abs_hyp_52
  · intro R _ x hx hΔ
    dsimp only at hx hΔ
    rw [map_mul, aeval_C, algebraMap_int_eq, eq_intCast, Int.cast_natCast] at hΔ
    obtain ⟨h_val_hyp_196, h_step_hyp_57612⟩ := IsUnit.mul_iff.mp hΔ
    have h_det_hyp_42 : ∀ j, IsUnit (M j : R) := fun j =>
      isUnit_of_dvd_unit (Nat.cast_dvd_cast (Finset.dvd_prod_of_mem M (Finset.mem_univ j))) h_val_hyp_196
    refine ⟨fun j => ?_, isUnit_of_dvd_unit (map_dvd (aeval x) (by rw [h_step_hyp_30408]; exact h_step_hyp_48846.dvd)) h_step_hyp_57612⟩
    have h := congrArg (aeval x) (hy j)
    simp only [map_sum, map_mul, map_pow, hx, zero_mul, Finset.sum_const_zero,
      nsmul_eq_mul, map_natCast] at h
    rw [← mul_assoc] at h
    exact ((h_det_hyp_42 j).mul (h_step_hyp_57612.pow a)).mul_right_eq_zero.mp h.symm

end Arithmetic2.AbelianHeights
