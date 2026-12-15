import Proofs.MatrixLinear.PointBoundsFinrankStruct68
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.PointBounds

open Module IntermediateField

theorem polynomial_rings_prop_lem_2038 {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] (hC : LinearRecurrenceNs64)
    (P : Place k F) (a : Derivation ℤ F F) (b : Derivation ℤ k k)
    (hab : ∀ c, a (algebraMap k F c) = algebraMap k F (b c)) (hz : a P.polynomial_rings_exists_lem_18 ∈ P.R) {u : F}
    (hu : u ∈ P.R) : a u ∈ P.R :=
  (hC.val_fld_568 k F P P.polynomial_rings_exists_lem_18 a b (P.matrix_linear_exists_lem_1188 hC.val_fld_3306) hab).1.2 hz u hu

theorem matrix_linear_eq_lem_6622 : IsMatrixLinearEqPred1654 := by
  intro matrix_linear_eq_lem_7804 k F _ _ _ _ X hV
  have hC := matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem
  have h_step_hyp_16184 := matrix_linear_eq_lem_7804.pairing
  have hM := hC.val_eq_lem_308
  have hK0 := hC.val_fld_270
  have hR := hC.val_fld_892
  have hP := hC.val_fld_3306
  have IsConvexMeasureExistsPred82 := hC.val_fld_6160
  have hI := hC.val_fld_2362
  have hE := hC.val_fld_2444
  have hO := hC.val_fld_2134
  have h_step_hyp_29270 := hC.val_fld_2682
  have hnc : ∀ c : k, X.x ≠ algebraMap k F c := by
    intro c h
    have := X.hD
    rw [h, Derivation.map_algebraMap] at this
    exact zero_ne_one this
  have hx0 : X.x ≠ 0 := fun h => hnc 0 (by rw [h, map_zero])
  have matrix_linear_mem_lem_1702 : Transcendental k X.x := by
    intro halg
    have : IsAlgClosed k := MatrixLinearNs232.val_fld_182 (F := F)
    have : FiniteDimensional k k⟮X.x⟯ := adjoin.finiteDimensional halg.isIntegral
    obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := k⟮X.x⟯)).2
      ⟨X.x, mem_adjoin_simple_self k X.x⟩
    exact hnc c (congrArg Subtype.val hc).symm
  let L : SchemesCurvesNs8 k F := Finsupp.mapRange (fun m : ℤ => max 0 (-m)) (by simp) (core_arithmetic_eq_lem_300 k X.x)
  have hLP : ∀ P : Place k F, L P = max 0 (-P.nat_deg_exists_lem X.x) := by
    intro P
    simp only [L, Finsupp.mapRange_apply, supp_eq_lem IsConvexMeasureExistsPred82 hx0 P]
  have hu : ∀ P : Place k F, ∃ u : F, u ∈ P.R ∧ X.D u ≠ 0 ∧
      P.nat_deg_exists_lem (X.D u) = 2 * max 0 (-P.nat_deg_exists_lem X.x) ∧ ∀ a : Derivation ℤ F F, a X.x = 0 → a u = 0 := by
    intro P
    by_cases IsSumExistsPred28 : P.suppSumProdDef 0 X.x
    · refine ⟨X.x, (hR k F P _).2 IsSumExistsPred28, by rw [X.hD]; exact one_ne_zero, ?_, fun a ha => ha⟩
      have h0 := (P.matrix_linear_iff_lem_570 hx0).1 IsSumExistsPred28
      rw [X.hD, P.artin_galois_eq_zero_lem_10 hM, max_eq_left (by omega : -P.nat_deg_exists_lem X.x ≤ 0)]
      ring
    · have hlt : P.nat_deg_exists_lem X.x < 0 := by
        by_contra h
        exact IsSumExistsPred28 (Or.inr (by omega))
      refine ⟨X.x⁻¹, (hR k F P _).2 (Or.inr (by rw [P.artin_galois_eq_lem_9850 hM hx0]; omega)), ?_, ?_, ?_⟩
      · rw [Derivation.leibniz_inv, X.hD, smul_eq_mul, mul_one, neg_ne_zero]
        exact pow_ne_zero _ (inv_ne_zero hx0)
      · rw [Derivation.leibniz_inv, X.hD, smul_eq_mul, mul_one, P.artin_galois_eq_lem_102 hM,
          P.artin_galois_eq_lem_18 hM (inv_ne_zero hx0), P.artin_galois_eq_lem_9850 hM hx0,
          max_eq_right (by omega : (0 : ℤ) ≤ -P.nat_deg_exists_lem X.x)]
        push_cast
        ring
      · intro a ha
        rw [Derivation.leibniz_inv, ha, smul_zero]
  have hKL : ∀ P : Place k F, 0 ≤ X.K P + 2 * max 0 (-P.nat_deg_exists_lem X.x) := by
    intro P
    obtain ⟨u, h_mem_hyp_98, h_step_hyp_36800, h_step_hyp_16426, -⟩ := hu P
    have matrix_linear_eq_lem_13028 := P.matrix_linear_exists_lem_1188 hP
    obtain ⟨hDz, hKP⟩ := Frame.matrix_linear_ne_zero_lem_864 hK0 hE hO h_step_hyp_29270 X P matrix_linear_eq_lem_13028
    let a' : Derivation ℤ F F := ((X.D P.polynomial_rings_exists_lem_18)⁻¹ • X.D).restrictScalars ℤ
    have ha' : ∀ f, a' f = (X.D P.polynomial_rings_exists_lem_18)⁻¹ * X.D f := fun f => rfl
    have hk : a' P.polynomial_rings_exists_lem_18 ∈ P.R := by
      rw [ha', inv_mul_cancel₀ hDz]
      exact P.R.one_mem
    have hab : ∀ c, a' (algebraMap k F c) = algebraMap k F ((0 : Derivation ℤ k k) c) := by
      intro c
      rw [ha', Derivation.map_algebraMap, mul_zero, Derivation.zero_apply, map_zero]
    have h1 := polynomial_rings_prop_lem_2038 hC P a' 0 hab hk h_mem_hyp_98
    rw [hR k F P] at h1
    have coeff_ne_zero_of_val_lem : a' u ≠ 0 := by rw [ha']; exact mul_ne_zero (inv_ne_zero hDz) h_step_hyp_36800
    have h2 := (P.matrix_linear_iff_lem_570 coeff_ne_zero_of_val_lem).1 h1
    rw [ha', hM k F P _ _ (inv_ne_zero hDz) h_step_hyp_36800, P.artin_galois_eq_lem_9850 hM hDz, h_step_hyp_16426] at h2
    rw [hKP]
    linarith
  have hq : ∀ h ∈ matrixDef_200 k (X.K - (2 : ℤ) • L), h ∈ X.R 2 0 := by
    intro h hh
    rw [hI k F] at hh
    show h ∈ matrixDef_200 k ((2 : ℤ) • X.K + 0)
    rw [hI k F]
    intro P
    have h1 := hh P
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, hLP] at h1
    simp only [add_zero, Finsupp.smul_apply, smul_eq_mul]
    exact P.sum_mem_lem_1812 (by linarith [hKL P]) h1
  have h_abs_hyp_36 : ∀ (d : Derivation ℤ k k) (a₀ : Derivation ℤ F F), ConvexMeasureNs256 d a₀ → a₀ X.x = 0 →
      ∀ h ∈ matrixDef_200 k (X.K - (2 : ℤ) • L), ∀ P : Place k F,
        X.tensor_liouville_le_lem_2 P (h * a₀ P.polynomial_rings_exists_lem_18 / X.D P.polynomial_rings_exists_lem_18) = 0 := by
    intro d a₀ hl ha0 h hh P
    obtain ⟨u, h_mem_hyp_98, h_step_hyp_36800, h_step_hyp_16426, hau⟩ := hu P
    have matrix_linear_eq_lem_13028 := P.matrix_linear_exists_lem_1188 hP
    obtain ⟨hDz, hKP⟩ := Frame.matrix_linear_ne_zero_lem_864 hK0 hE hO h_step_hyp_29270 X P matrix_linear_eq_lem_13028
    let b₀ : Derivation ℤ F F := a₀ - ((a₀ P.polynomial_rings_exists_lem_18 * (X.D P.polynomial_rings_exists_lem_18)⁻¹) • X.D).restrictScalars ℤ
    have hb₀ : ∀ f, b₀ f = a₀ f - a₀ P.polynomial_rings_exists_lem_18 * (X.D P.polynomial_rings_exists_lem_18)⁻¹ * X.D f := fun f => rfl
    have hbz : b₀ P.polynomial_rings_exists_lem_18 ∈ P.R := by
      rw [hb₀, mul_assoc, inv_mul_cancel₀ hDz, mul_one, sub_self]
      exact P.R.zero_mem
    have hbc : ∀ c, b₀ (algebraMap k F c) = algebraMap k F (d c) := by
      intro c
      rw [hb₀, Derivation.map_algebraMap, mul_zero, sub_zero]
      exact hl c
    have hbu := polynomial_rings_prop_lem_2038 hC P b₀ d hbc hbz h_mem_hyp_98
    rw [hb₀, hau a₀ ha0, zero_sub] at hbu
    have hs : P.suppSumProdDef 0 (a₀ P.polynomial_rings_exists_lem_18 * (X.D P.polynomial_rings_exists_lem_18)⁻¹ * X.D u) := by
      have h1 := P.R.neg_mem _ hbu
      rw [neg_neg] at h1
      exact (hR k F P _).1 h1
    apply hC.val_fld_6264 k F X P
    have hh' := (hI k F _ h).1 hh P
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, hLP] at hh'
    have hfac : P.suppSumProdDef 0 (h / (X.D u * X.D P.polynomial_rings_exists_lem_18)) := by
      by_cases h0 : h = 0
      · exact Or.inl (by simp [h0])
      · refine Or.inr ?_
        rw [P.sum_prod_ne_zero_lem_10 hM h0 (mul_ne_zero h_step_hyp_36800 hDz), hM k F P _ _ h_step_hyp_36800 hDz, h_step_hyp_16426]
        have h3 := (P.matrix_linear_iff_lem_570 h0).1 hh'
        linarith
    have heq : h * a₀ P.polynomial_rings_exists_lem_18 / X.D P.polynomial_rings_exists_lem_18 =
        (h / (X.D u * X.D P.polynomial_rings_exists_lem_18)) * (a₀ P.polynomial_rings_exists_lem_18 * (X.D P.polynomial_rings_exists_lem_18)⁻¹ * X.D u) * X.D P.polynomial_rings_exists_lem_18 := by
      field_simp
    rw [heq, hKP, neg_neg]
    have h4 := P.matrix_linear_le_lem_176 hM (P.matrix_linear_le_lem_176 hM hfac hs) ((P.matrix_linear_iff_lem_570 hDz).2 le_rfl)
    simpa using h4
  have hbot : ∀ h ∈ matrixDef_200 k (X.K - (2 : ℤ) • L), h = 0 := by
    intro h hh
    have hqm := hq h hh
    refine hV h hqm ?_
    intro d a hla
    obtain ⟨hlift, θ, hθ, -⟩ := h_step_hyp_16184 k F X
    obtain ⟨a₀, ⟨h_ne_zero_hyp_608, ha0⟩, -⟩ := hlift d 0
    have e1 : sumDef_80 X a h = θ d ⟨h, hqm⟩ := hθ d a hla ⟨h, hqm⟩
    have e0 : sumDef_80 X a₀ h = θ d ⟨h, hqm⟩ := hθ d a₀ h_ne_zero_hyp_608 ⟨h, hqm⟩
    rw [e1, ← e0]
    unfold sumDef_80
    rw [finsum_congr (fun P => h_abs_hyp_36 d a₀ h_ne_zero_hyp_608 ha0 h hh P)]
    exact finsum_zero
  have h_eq_hyp_9836 : finrank k (matrixDef_200 k (X.K - (2 : ℤ) • L)) = 0 := by
    have h1 : matrixDef_200 k (X.K - (2 : ℤ) • L) = ⊥ := (Submodule.eq_bot_iff _).2 hbot
    rw [h1, finrank_bot]
  have h_eq_hyp_1778 := hC.val_fld_1850 k F X ((2 : ℤ) • L)
  have h_finrank_le_hyp_44 : L.deg_ne_lem = (finrank k⟮X.x⟯ F : ℤ) := by
    rw [← (hC.artinGaloisDef_748 k F X.x hnc).2]
    unfold SchemesCurvesNs8.deg_ne_lem SchemesCurvesNs8.artinGaloisDef_748
    rw [Finsupp.sum_mapRange_index (fun _ => rfl)]
  rw [h_eq_hyp_9836, SchemesCurvesNs8.matrix_linear_le_lem_708, h_finrank_le_hyp_44] at h_eq_hyp_1778
  have := hC.val_fld_3990 k F ((2 : ℤ) • L)
  have hmem : ∀ i : Fin 3, X.x ^ (i : ℕ) ∈ matrixDef_200 k ((2 : ℤ) • L) := by
    intro i
    rw [hI k F]
    intro P
    refine Or.inr ?_
    rw [P.artin_galois_eq_lem_18 hM hx0]
    simp only [Finsupp.smul_apply, smul_eq_mul, hLP]
    have hi : ((i : ℕ) : ℤ) ≤ 2 := by have := i.isLt; omega
    have matrix_linear_eq_zero_lem_1390 : (0 : ℤ) ≤ ((i : ℕ) : ℤ) := by positivity
    rcases le_or_gt 0 (P.nat_deg_exists_lem X.x) with h | h
    · rw [max_eq_left (by omega : -P.nat_deg_exists_lem X.x ≤ 0)]
      nlinarith
    · rw [max_eq_right (by omega : (0 : ℤ) ≤ -P.nat_deg_exists_lem X.x)]
      nlinarith
  have hli : LinearIndependent k (fun i : Fin 3 => X.x ^ (i : ℕ)) := by
    have h1 := (Polynomial.basisMonomials k).linearIndependent.map' (Polynomial.aeval X.x).toLinearMap
      (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 matrix_linear_mem_lem_1702))
    have h2 := h1.comp (fun i : Fin 3 => (i : ℕ)) Fin.val_injective
    convert h2 using 1
    funext i
    simp [Polynomial.coe_basisMonomials]
  let v : Fin 3 → matrixDef_200 k ((2 : ℤ) • L) := fun i => ⟨X.x ^ (i : ℕ), hmem i⟩
  have core_arithmetic_eq_lem_15176 : LinearIndependent k v := LinearIndependent.of_comp (matrixDef_200 k ((2 : ℤ) • L)).subtype hli
  have h3 := core_arithmetic_eq_lem_15176.fintype_card_le_finrank
  simp only [Fintype.card_fin] at h3
  push_cast at h_eq_hyp_1778
  omega

end Arithmetic2.CoreArithmeticNs3662.PointBounds
