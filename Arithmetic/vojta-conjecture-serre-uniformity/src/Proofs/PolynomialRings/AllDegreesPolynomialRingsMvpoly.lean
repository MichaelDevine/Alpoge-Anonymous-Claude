import Proofs.CoreArithmetic.AllDegreesMvpolyPolyCoeff
import Proofs.PolynomialRings.AllDegreesFormPolynomialRingsMvpoly

namespace Arithmetic2.IntegralPoints.AllDegrees
open NumberField Polynomial PlacedTensorLiouville Arithmetic2.D WittSubspaceNs70
open AllDegreesForm

theorem polynomial_rings_prop_of_mvpoly_poly_lem_780 {cd cp : ℕ → ℕ → ℕ} {B : ℕ} (hD : IsPolynomialRingsEqPred554 cd) (hS : IsMvpolyPolyPrimeExistsPred62 cp)
    (hA : IsWittMvpolyPolyLtPred18) {a N : ℕ} {F : Type} [Field F] [NumberField F]
    (hC : ∀ J : ℝ, B * fieldTerm F ≤ J → IsWittSubspaceNeZeroPred20 F (Fin 5) (Fin 2) 2 1 (polynomialRingsDef_192 a N) B J) (ha : 1 ≤ a) (hN : 2 ≤ N)
    {G : (MvPolynomial (Fin 2) (𝓞 F))[X]} {α β : 𝓞 F} {lam : MvPolynomial (Fin 2) (𝓞 F)} {Λ L h : ℝ} {m₀ : 𝓞 F}
    {z : Fin 5 → 𝓞 F} (hID : MvpolyPolyStruct398 a N Λ G α β lam) (hΛ : Λ ≤ L) (val_fld_5668 : 1 ≤ L)
    (h_step_hyp_29500 : PolynomialRingsNs2298 a N L G h m₀ z)
    (hh : 4 * ((polynomialRingsDef_192 a N : ℝ) * ((cd a N : ℝ) + cp a N + 1) * ((B : ℝ) + 1)) * L ≤ h)
    (h_finrank_le_hyp_52 : B * fieldTerm F ≤ 2 * h) : False := by
  have core_arithmetic_le_lem_1142 := polynomial_rings_le_lem_1336 a N
  have h_le_hyp_9958 : 16 * a ≤ polynomialRingsDef_192 a N := by
    have h1 : 1 ≤ N ^ 4 := Nat.one_le_pow _ _ (by omega)
    have h2 : a ≤ a ^ 2 := Nat.le_self_pow (by norm_num) a
    unfold polynomialRingsDef_192
    nlinarith
  have hwk : a * N ^ 2 + 1 ≤ polynomialRingsDef_192 a N := by
    have h1 : N ^ 2 ≤ N ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h2 : a ≤ a ^ 2 := Nat.le_self_pow (by norm_num) a
    unfold polynomialRingsDef_192
    nlinarith
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hD0 : (0 : ℝ) ≤ (cd a N : ℝ) + cp a N := by positivity
  obtain ⟨matrix_eq_zero_lem_168, h_step_hyp_63388, h_step_hyp_30772, hca, hγ, h_matrix_hyp_10⟩ := core_arithmetic_le_lem_2414 (w := a * N ^ 2 + 1) (h := h) (L := L)
    (B := (B : ℝ)) (D := (cd a N : ℝ) + cp a N) ha h_le_hyp_9958 core_arithmetic_le_lem_1142 hwk hB0 hD0 val_fld_5668 hh
  obtain ⟨J, h_disjoint_hyp_26⟩ : ∃ J : ℝ, J = 8 * a * h := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (h + L) / J := ⟨_, rfl⟩
  rw [← h_disjoint_hyp_26] at matrix_eq_zero_lem_168 h_step_hyp_30772 h_matrix_hyp_10 hca hγ
  rw [← hc] at hca hγ
  have hc0 : 0 ≤ c := by rw [hc]; exact div_nonneg (by linarith) matrix_eq_zero_lem_168.le
  have h_step_hyp_17692 : c * J = h + L := by rw [hc]; exact div_mul_cancel₀ _ matrix_eq_zero_lem_168.ne'
  have h_le_hyp_1322 : B * fieldTerm F ≤ J := by
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have infPlaceFinPlaceDiscrDef : 0 ≤ h := by linarith
    rw [h_disjoint_hyp_26]
    nlinarith
  obtain ⟨E₁, h_step_hyp_23638, h_step_hyp_19306, h_step_hyp_37262⟩ := hD a N F G α β lam Λ hID
  obtain ⟨E₂, h_step_hyp_29610, h_step_hyp_36774, h_step_hyp_30524⟩ := hS a N F G L h m₀ z (hID.toWittSubspaceNs84.mono hΛ) h_step_hyp_29500
  have h_step_hyp_10860 := hC J h_le_hyp_1322
  have hz : ∀ l, logHeightFinrankDef_2 (z l) ≤ c * wt a l * J ∧ c * wt a l ≤ 1 / 4 := fun l => by
    refine ⟨?_, ?_⟩
    · calc logHeightFinrankDef_2 (z l) ≤ wt a l * (h + L) := h_step_hyp_29500.size l
        _ = c * wt a l * J := by rw [← h_step_hyp_17692]; ring
    · have := mul_le_mul_of_nonneg_left (core_arithmetic_le_lem_4040 ha l) hc0
      linarith
  have hρ : ∀ i, IsMvpolyPolySubmoduleLePred6 (polynomialRingsDef_192 a N) B J (rho G m₀ i) ∧ MvPolynomial.eval z (rho G m₀ i) = 0 :=
    fun i => ⟨⟨(h_step_hyp_29500.rel i).1, fun m => le_trans (mul_le_mul_of_nonneg_left ((h_step_hyp_29500.rel i).2.1 m) hB0) h_step_hyp_30772⟩,
      (h_step_hyp_29500.rel i).2.2⟩
  have h_step_hyp_14294 : ∀ j < 1, (fun _ => polynomial_rings_ne_zero_lem_12 a N + 1) j ≤ polynomialRingsDef_192 a N ∧ z ((fun _ => (0 : Fin 5)) j) ≠ 0 ∧
      0 ≤ (fun _ => c * polynomial_rings_ne_zero_lem_12 a N) j ∧ (fun _ => c * polynomial_rings_ne_zero_lem_12 a N) j + 1 / (polynomialRingsDef_192 a N : ℝ) ≤
        ((fun _ => polynomial_rings_ne_zero_lem_12 a N + 1) j : ℕ) * (logNorm (z ((fun _ => (0 : Fin 5)) j)) / J) := fun j _ => by
    refine ⟨core_arithmetic_le_lem_1142, h_step_hyp_29500.ne.2, by positivity, le_trans hγ ?_⟩
    gcongr
    exact h_step_hyp_29500.norm
  have hMk : logNorm (E₁ * E₂) ≤ polynomialRingsDef_192 a N * J := by
    have h1 := finrank_le_lem_330 (E₁ * E₂)
    have h2 := Arithmetic2.F.CombinatoricsGraphNs386.combinatorics_graph_le_lem_412 E₁ E₂
    have h4 : 1 + Λ ≤ 1 + L := by linarith
    have h3 : (cd a N : ℝ) * (1 + Λ) ≤ cd a N * (1 + L) := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)
    push_cast at h_matrix_hyp_10 h_step_hyp_36774
    linarith
  obtain ⟨p, hp, σ, hu, hkp, h_step_hyp_14332⟩ := h_step_hyp_10860 z (rho G m₀) (fun _ => 0) (fun _ => polynomial_rings_ne_zero_lem_12 a N + 1)
    (fun l => c * wt a l) (fun _ => c * polynomial_rings_ne_zero_lem_12 a N) (E₁ * E₂) hz hρ h_step_hyp_14294 (mul_ne_zero h_step_hyp_23638 h_step_hyp_29610) hMk
  rw [map_mul, IsUnit.mul_iff] at hu
  have h_ne_zero_hyp_1494 := h_step_hyp_37262 p σ hu.1 hkp
  obtain ⟨h_step_hyp_46990, matrix_linear_le_lem_662, hxz, hx0, hm0⟩ := h_step_hyp_30524 p σ hu.2
  obtain ⟨Q, h_step_hyp_9322, h_mem_hyp_2872, h_step_hyp_63258, h_step_hyp_48448⟩ := hA a N p hkp (G.map (MvPolynomial.map σ)) (σ m₀) (fun l => σ (z l))
    _ _ _ h_step_hyp_46990 h_ne_zero_hyp_1494 matrix_linear_le_lem_662 hxz hx0 hm0 fun q => mvpoly_poly_eq_zero_lem_172 σ m₀ z q (h_step_hyp_29500.rel q).2.2
  apply h_step_hyp_48448
  apply h_step_hyp_14332 Q
  simp only [mvpoly_poly_eq_lem_1212] at h_step_hyp_63258
  exact witt_subspace_prop_of_witt_mvpoly_lem_60 h_step_hyp_9322 (witt_subspace_mem_lem_522 hc0 h_mem_hyp_2872) h_step_hyp_63258

theorem sum_eq_of_inj_zmod_lem {cm matrix_linear_prop_of_prime_lem_26 cd cp : ℕ → ℕ → ℕ} {B a N : ℕ} (hM : IsMvpolyPolyExistsPred242 cm) (hQ : IsMvpolyPolyInfPlaceExistsPred4 matrix_linear_prop_of_prime_lem_26)
    (hD : IsPolynomialRingsEqPred554 cd) (hS : IsMvpolyPolyPrimeExistsPred62 cp) (hA : IsWittMvpolyPolyLtPred18) {F : Type} [Field F] [NumberField F]
    (hC : ∀ J : ℝ, B * fieldTerm F ≤ J → IsWittSubspaceNeZeroPred20 F (Fin 5) (Fin 2) 2 1 (polynomialRingsDef_192 a N) B J) {G : (ArtinGaloisNs1316 F)[X]} {α β : F}
    {lam : ArtinGaloisNs1316 F} (h_step_hyp_12456 : Data2 a N G α β lam) {s t : F} (hst : G.eval₂ (MvPolynomial.eval ![1, t]) s = 0) :
    AbcStatement.ht t ≤ polynomialRingsDef_430 cm matrix_linear_prop_of_prime_lem_26 cd cp (fun _ => B) a N * (polynomialRingsDef_362 G α β lam + fieldTerm F) := by
  by_contra hlt
  rw [not_le, mul_add] at hlt
  have h_step_hyp_51584 := polynomial_rings_le_lem_272 a N
  have hBC : B + 1 ≤ polynomialRingsDef_430 cm matrix_linear_prop_of_prime_lem_26 cd cp (fun _ => B) a N := by
    unfold AllDegreesForm.polynomialRingsDef_430
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hfe := (finrank_le_lem_206 (F := F))
  have h_step_hyp_60666 := mvpoly_poly_le_lem_134 G α β lam
  obtain ⟨X, hX⟩ : ∃ X, X = polynomialRingsDef_362 G α β lam + finrankLogDef_14 F := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = ((matrix_linear_prop_of_prime_lem_26 a N : ℝ) + 1) * ((cm a N : ℝ) + 1) * X := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (polynomialRingsDef_192 a N : ℝ) * ((cd a N : ℝ) + cp a N + 1) * ((B : ℝ) + 1) := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by linarith
  have abs_eq_lem_1044 : (0 : ℝ) ≤ cm a N := Nat.cast_nonneg _
  have h_le_hyp_2628 : (0 : ℝ) ≤ matrix_linear_prop_of_prime_lem_26 a N := Nat.cast_nonneg _
  have val_fld_5668 : 1 ≤ L := by
    rw [hL]
    have : (1 : ℝ) ≤ ((matrix_linear_prop_of_prime_lem_26 a N : ℝ) + 1) * ((cm a N : ℝ) + 1) :=
      one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    nlinarith
  have hP1 : 1 ≤ P := by
    rw [hP]
    have h1 : (5 : ℝ) ≤ polynomialRingsDef_192 a N := by exact_mod_cast h_step_hyp_51584
    have h2 : (1 : ℝ) ≤ (cd a N : ℝ) + cp a N + 1 := by
      have := (Nat.cast_nonneg (cd a N) : (0 : ℝ) ≤ _)
      have := (Nat.cast_nonneg (cp a N) : (0 : ℝ) ≤ _)
      linarith
    have h3 : (1 : ℝ) ≤ (B : ℝ) + 1 := by linarith [(Nat.cast_nonneg B : (0 : ℝ) ≤ _)]
    have h4 := one_le_mul_of_one_le_of_one_le (by linarith : (1 : ℝ) ≤ polynomialRingsDef_192 a N) h2
    exact one_le_mul_of_one_le_of_one_le h4 h3
  have h_le_hyp_4612 : (cm a N : ℝ) * X ≤ L := by
    rw [hL]
    nlinarith
  have h_le_hyp_100 : (matrix_linear_prop_of_prime_lem_26 a N : ℝ) * ((cm a N : ℝ) * X + finrankLogDef_14 F) ≤ L := by
    rw [hL]
    have : finrankLogDef_14 F ≤ X := by linarith
    nlinarith
  have hCX : (polynomialRingsDef_430 cm matrix_linear_prop_of_prime_lem_26 cd cp (fun _ => B) a N : ℝ) * X = 8 * P * L := by
    rw [hP, hL]
    unfold AllDegreesForm.polynomialRingsDef_430
    push_cast
    ring
  have h_le_hyp_5858 : (polynomialRingsDef_430 cm matrix_linear_prop_of_prime_lem_26 cd cp (fun _ => B) a N : ℝ) * finrankLogDef_14 F ≤ polynomialRingsDef_430 cm matrix_linear_prop_of_prime_lem_26 cd cp (fun _ => B) a N * fieldTerm F :=
    mul_le_mul_of_nonneg_left (finrank_log_le_lem_4 F) (Nat.cast_nonneg _)
  have val_fld_5594 : (0 : ℝ) ≤ polynomialRingsDef_430 cm matrix_linear_prop_of_prime_lem_26 cd cp (fun _ => B) a N := Nat.cast_nonneg _
  have h_le_hyp_4546 : (0 : ℝ) ≤ polynomialRingsDef_430 cm matrix_linear_prop_of_prime_lem_26 cd cp (fun _ => B) a N * polynomialRingsDef_362 G α β lam := mul_nonneg val_fld_5594 h_step_hyp_60666
  have h_eq_hyp_6070 : 8 * P * L < AbcStatement.ht t := by
    rw [← hCX, hX, mul_add]
    linarith
  have h_step_hyp_40542 : polynomialRingsDef_430 cm matrix_linear_prop_of_prime_lem_26 cd cp (fun _ => B) a N * fieldTerm F < AbcStatement.ht t := by linarith
  have hPL : L ≤ P * L := le_mul_of_one_le_left (by linarith) hP1
  rcases hM a N F G α β lam ((cm a N : ℝ) * X) h_step_hyp_12456 (by rw [hX]) s t hst with
    polynomial_rings_eq_of_mvpoly_poly_lem_560 | ⟨G', α', β', h_step_hyp_60558, s', t', hID, hres, hst', h_eq_hyp_7622, hinf⟩
  · linarith
  obtain ⟨m₀, z, h_step_hyp_29500⟩ := hQ a N F G' s' t' ((cm a N : ℝ) * X) h_step_hyp_12456.a1 h_step_hyp_12456.N2 hID.toWittSubspaceNs84 hres hst' hinf
  have h_eq_hyp_7950 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 (le_trans (Nat.le_succ _) hBC))
    (zero_le_one.trans (hfe.trans (finrank_log_le_lem_4 F)))
  exact polynomial_rings_prop_of_mvpoly_poly_lem_780 hD hS hA hC h_step_hyp_12456.a1 h_step_hyp_12456.N2 hID h_le_hyp_4612 val_fld_5668 (h_step_hyp_29500.mono h_le_hyp_100)
    (by rw [← hP]; linarith) (by linarith)

end Arithmetic2.IntegralPoints.AllDegrees
