module
public import Proofs.MatrixLinear.MatrixLinearNs2836MvpolyPolyMvpoly

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836
open MvPolynomial Arithmetic2.V.EffectiveForm NumberField Height Module Fintype

namespace MatrixLinearNs2302

theorem abelian_heights_prop_lem_178 {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : Exceptional e t) (he : e ≤ e') :
    Exceptional e' t := by
  obtain ⟨H, hH, hb, h0⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans he, hb.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩, h0⟩

variable {ι α β γ K : Type} [Fintype α] [Fintype β] [Fintype γ] [Field K] [CharZero K]

theorem artin_galois_ne_zero_lem_578 {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {v : γ → ι}
    (π : PolynomialRingsNs82 s ρ w θ u v n) {S : Type} [Field S] {t : Fin (n + 2) → S} {y : S}
    (hΔ : aeval t π.Δ ≠ 0) (hF : π.F.eval₂ (aeval (R := ℤ) t).toRingHom y = 0)
    (hnum : (π.num none).eval₂ (aeval (R := ℤ) t).toRingHom y = aeval t π.Δ) : t ≠ 0 := by
  rintro rfl
  have hz : ∀ (p : MvPolynomial (Fin (n + 2)) ℤ) (d : ℕ), p.IsHomogeneous d → 0 < d →
      aeval (0 : Fin (n + 2) → S) p = 0 := by
    intro p d hp hd
    rw [show (0 : Fin (n + 2) → S) = fun _ => 0 from rfl, aeval_zero', constantCoeff_eq, hp.coeff_eq_zero (d := 0) (by simp; omega), map_zero]
  have hN : 0 < π.F.natDegree := by
    by_contra h0
    have h1 : π.F = 1 := π.monic.1.natDegree_eq_zero.1 (by omega)
    rw [h1, Polynomial.eval₂_one] at hF
    exact one_ne_zero hF
  have hy : y = 0 := by
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, Finset.sum_eq_zero] at hF
    · have : y ^ π.F.natDegree = 0 := by simpa [π.monic.1.coeff_natDegree] using hF
      exact (pow_eq_zero_iff hN.ne').1 this
    · intro i hi
      rw [Finset.mem_range] at hi
      have := hz _ _ (π.homogeneous.2.1 i hi.le) (Nat.mul_pos (by omega) π.ne_zero.1)
      simp [this]
  subst hy
  rw [Polynomial.eval₂_at_zero] at hnum
  apply hΔ
  rw [← hnum]
  rcases π.homogeneous.2.2 none 0 with h | ⟨d, hd, h⟩
  · simp [h]
  · simpa using hz _ d h (by simp at hd; omega)

theorem schemes_curves_mem_lem_314 (hC : PolynomialRingsNs2314) (hS : WittSubspaceNs1202) (hE : IsMvpolyPolyNeZeroPred38)
    (hH : LogHeightSumStruct) : MatrixLinearNs2302 := by
  intro h_mem_hyp_3848 G G' hL hT hSB h_ne_zero_hyp_1314 E s ρ b ι α β γ _ _ _ _ _ w θ u v T matrix_linear_le_lem_2438 hcard hy h1 hu core_arithmetic_eq_lem_15176 h_step_hyp_12804 F _ _ x IsPolyCoeffNatDegLePred6 hx
  have hG := hL.1
  obtain ⟨n, ⟨π⟩⟩ := h_ne_zero_hyp_1314 E s ρ ι α β γ w θ u v T matrix_linear_le_lem_2438 (by omega) hy h1 hu core_arithmetic_eq_lem_15176
  have h_eq_hyp_862 := h_mem_hyp_3848 ι α β γ E.K s (G s) ρ b n w θ u v π h1 h_step_hyp_12804
  obtain ⟨a₀, ha₀⟩ := h1
  by_cases hoff : aeval x π.off = 0
  · left
    refine abelian_heights_prop_lem_178 (hE G E s (G s) ι w (θ ∘ T) π.off F x hG hT.1 matrix_linear_le_lem_2438 hy π.size.2.2.2.2.2.2
      π.ne_zero.2.2.2.2 hx hoff) ?_
    have h2 : s + G s ≤ G^[2] s := hG.log_le_lem_14 (hG.core_arithmetic_le_lem_262 1 s) le_rfl
    exact ((hG.core_arithmetic_le_lem_6198 3 h2).trans (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl)).trans (hL.2 s)
  right
  obtain ⟨t, y, hΔ, h_lt_hyp_644, hnum⟩ := π.combinatorics_graph_eq_lem_462 F x hx hoff
  obtain ⟨i₀, j₀, matrix_linear_exists_lem_288⟩ := π.point
  have hx' : ∀ o, ((Units.mk0 _ hΔ)⁻¹ : Fˣ).1 * (π.num o).eval₂ (aeval (R := ℤ) t).toRingHom y = o.elim 1 x := by
    intro o
    rw [hnum o, Units.val_inv_eq_inv_val, Units.val_mk0, ← mul_assoc, inv_mul_cancel₀ hΔ, one_mul]
  obtain ⟨-, hunit, matrixLinearDef_1242, -⟩ := matrix_linear_exists_lem_288 F t y (Units.mk0 _ hΔ) rfl h_lt_hyp_644
  simp only [hx', Option.elim, one_mul] at hunit matrixLinearDef_1242
  have hu0 : x (u i₀) ≠ 0 := fun h => by simp [h] at hunit
  have abs_sum_le_lem_246 : x (v j₀) ≠ 0 := fun h => by simp [h] at hunit
  have hθ₀ : x (θ a₀) = 1 := by
    have := hx (X (θ a₀) - 1) (by simp [ha₀])
    simpa [sub_eq_zero] using this
  have diff_deriv_eq_lem_12 : π.F.derivative.eval₂ (aeval (R := ℤ) t).toRingHom y ≠ 0 := by
    intro h0
    obtain ⟨a, c, hac⟩ := Ideal.mem_span_pair.1 π.separable
    have := congrArg (Polynomial.eval₂ (aeval (R := ℤ) t).toRingHom y) hac
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, h_lt_hyp_644, h0, mul_zero,
      add_zero] at this
    exact hΔ (by simpa using this.symm)
  have matrix_linear_exists_lem_1318 : t ≠ 0 := artin_galois_ne_zero_lem_578 π hΔ h_lt_hyp_644 (by rw [hnum none]; simp)
  have hwt : π.wt ≤ G s := by have := π.size.1; omega
  have h_nat_deg_hyp_76 : π.F.natDegree ≤ G s := π.size.2.1.1
  have hm : 0 < s + 1 := Nat.succ_pos s
  have h2 : 1 ≤ 2 ^ G s := Nat.one_le_two_pow
  have hsub : (π.F.natDegree - 1) * π.wt ≤ π.F.natDegree * π.wt := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have h_step_hyp_7826 := hS ι α β γ E.K (G s) ρ b n (s + 1) (s + 2 ^ G s) w θ u v π ⟨a₀, ha₀⟩ hm h_eq_hyp_862
  have h_step_hyp_45532 := hC ι α β γ E.K (G s) ρ n (s + 1)
    (matrixLinearDef_294 (G s) (s + 1) (card γ * card α) + (s + 2 ^ G s + b * (s + 1) + π.F.natDegree * π.wt))
    w θ u v π (Nat.le_add_right _ _)
  have h_le_hyp_3870 := hSB _ 1 (s + 1) _ _ _ h_step_hyp_45532 one_pos (by omega) (by omega) (by omega) h_step_hyp_7826 s ρ (by omega)
  have h_le_hyp_1098 : (π.cone_2 (s + 1)).abelianHeightsDef_86 t (fun _ => y) = Sum.elim t fun _ => y := by
    funext l; cases l <;> rfl
  have hrel : ∀ P ∈ (π.cone_2 (s + 1)).I, aeval ((π.cone_2 (s + 1)).abelianHeightsDef_86 t fun _ => y) P = 0 := by
    intro P hP
    obtain ⟨H, rfl⟩ := Ideal.mem_span_singleton'.1 hP
    rw [h_le_hyp_1098]
    erw [map_mul, matrix_linear_eq_of_mvpoly_poly_lem_558, h_lt_hyp_644, mul_zero]
  have h_exists_hyp_266 : ∃ c, aeval ((π.cone_2 (s + 1)).abelianHeightsDef_86 t fun _ => y) ((π.cone_2 (s + 1)).Δ c) ≠ 0 := by
    refine ⟨(), ?_⟩
    rw [h_le_hyp_1098]
    show aeval _ (rename Sum.inl π.Δ * mvpolyPolyMvpolyDef_234 (Polynomial.derivative π.F)) ≠ 0
    erw [map_mul, aeval_rename, matrix_linear_eq_of_mvpoly_poly_lem_558, Sum.elim_comp_inl]
    exact mul_ne_zero hΔ diff_deriv_eq_lem_12
  have hW : (fun f => aeval ((π.cone_2 (s + 1)).abelianHeightsDef_86 t fun _ => y) ((π.cone_2 (s + 1)).W f)) =
      fun f : γ × α => (aeval t π.Δ * x (v f.1) * (aeval t π.Δ * x (θ f.2))) ^ (s + 1) := by
    funext f
    rw [h_le_hyp_1098]
    show aeval _ ((mvpolyPolyMvpolyDef_234 (π.num (some (v f.1))) * mvpolyPolyMvpolyDef_234 (π.num (some (θ f.2)))) ^ (s + 1)) = _
    erw [map_pow, map_mul, matrix_linear_eq_of_mvpoly_poly_lem_558, matrix_linear_eq_of_mvpoly_poly_lem_558, hnum, hnum]
    rfl
  have hB := h_le_hyp_3870 F F IsPolyCoeffNatDegLePred6 t (fun _ => y) hrel h_exists_hyp_266 matrix_linear_exists_lem_1318
  rw [hW] at hB
  simp only [Nat.cast_one, one_mul] at hB
  have hK := hH F ι α β γ (n + 2) ρ (G s) (s + 1) x θ u v t π.ℓ (aeval t π.Δ) (1 / (ρ + 1 : ℝ))
    (G (matrixLinearDef_294 (G s) (s + 1) (card γ * card α) + (s + 2 ^ G s + b * (s + 1) + π.F.natDegree * π.wt) + s + ρ))
    hΔ ⟨a₀, by rw [hθ₀]; exact one_ne_zero⟩ (fun h => hu0 (congrFun h i₀)) (fun h => abs_sum_le_lem_246 (congrFun h j₀)) hm
    (by positivity) (le_of_eq (one_div_mul_cancel (by positivity))) (by positivity) π.size.2.2.2.2.1 (fun j => by rw [matrixLinearDef_1242 j]; simp [schemesCurvesDef_318]) hB
  have s1 : s ≤ G^[1] s := hG.core_arithmetic_le_lem_262 1 s
  have g1 : G s ≤ G^[1] s := le_rfl
  have c1 : 2 ≤ G^[1] s := le_trans (by omega) (hG.witt_subspace_le_lem_236 s)
  have linear_recurrence_eq_lem_500 : 1000 ≤ G^[2] s := hG.core_arithmetic_le_lem_2840 s
  have U : ∀ {x i j : ℕ}, x ≤ G^[i] s → i ≤ j → x ≤ G^[j] s := fun h hij => hG.up h hij
  have h_step_hyp_13094 : G (matrixLinearDef_294 (G s) (s + 1) (card γ * card α) + (s + 2 ^ G s + b * (s + 1) + π.F.natDegree * π.wt)
      + s + ρ) ≤ G^[12] s := by
    have e1 : 2 ^ G s ≤ G^[2] s := hG.core_arithmetic_le_lem_770 g1
    have e2 : s + 1 ≤ G^[2] s := hG.log_le_lem_14 s1 (le_trans (by norm_num) c1)
    have matrix_linear_eq_lem_9940 : b * (s + 1) ≤ G^[3] s := hG.tensor_liouville_le_lem_8 (U (le_trans (by omega) s1) (by norm_num)) e2
    have matrix_linear_eq_lem_662 : π.F.natDegree * π.wt ≤ G^[2] s := hG.tensor_liouville_le_lem_8 (h_nat_deg_hyp_76.trans g1) (hwt.trans g1)
    have matrix_linear_eq_lem_8308 : s + 2 ^ G s ≤ G^[3] s := hG.log_le_lem_14 (U s1 (by norm_num)) e1
    have core_arithmetic_eq_lem_18972 : s + 2 ^ G s + b * (s + 1) ≤ G^[4] s := hG.log_le_lem_14 matrix_linear_eq_lem_8308 matrix_linear_eq_lem_9940
    have hp0 : s + 2 ^ G s + b * (s + 1) + π.F.natDegree * π.wt ≤ G^[5] s := hG.log_le_lem_14 core_arithmetic_eq_lem_18972 (U matrix_linear_eq_lem_662 (by norm_num))
    have f1 : 3 * G s ≤ G^[3] s := hG.tensor_liouville_le_lem_8 (le_trans (by norm_num) linear_recurrence_eq_lem_500) (U g1 (by norm_num))
    have f2 : 3 * G s + 3 ≤ G^[4] s := hG.log_le_lem_14 f1 (U (le_trans (by norm_num) linear_recurrence_eq_lem_500) (by norm_num))
    have linear_recurrence_eq_lem_228 : (3 * G s + 3) ^ 2 ≤ G^[5] s := hG.artin_galois_le_of_nat_deg_lem f2 (U (le_trans (by norm_num) linear_recurrence_eq_lem_500) (by norm_num))
    have linear_recurrence_eq_lem_836 : s + 1 + 1 ≤ G^[3] s := hG.log_le_lem_14 e2 (le_trans (by norm_num) linear_recurrence_eq_lem_500)
    have linear_recurrence_eq_lem_360 : (s + 1 + 1) * (3 * G s + 3) ^ 2 ≤ G^[6] s := hG.tensor_liouville_le_lem_8 (U linear_recurrence_eq_lem_836 (by norm_num)) (U linear_recurrence_eq_lem_228 (by norm_num))
    have linear_recurrence_iff_lem_14 : 2 ^ ((s + 1 + 1) * (3 * G s + 3) ^ 2) ≤ G^[7] s := hG.core_arithmetic_le_lem_770 linear_recurrence_eq_lem_360
    have matrix_linear_eq_zero_lem_944 : card γ * card α ≤ G^[2] s := hG.tensor_liouville_le_lem_8 (le_trans (by omega) s1) (le_trans (by omega) s1)
    have hcone : matrixLinearDef_294 (G s) (s + 1) (card γ * card α) ≤ G^[8] s := hG.log_le_lem_14 (U matrix_linear_eq_zero_lem_944 (by norm_num)) linear_recurrence_iff_lem_14
    have hN := hG.log_le_lem_14 hcone (U hp0 (by norm_num))
    have h_eq_hyp_32 := hG.log_le_lem_14 hN (U s1 (by norm_num))
    have h_step_hyp_48100 := hG.log_le_lem_14 h_eq_hyp_32 (U (show ρ ≤ G^[1] s from le_trans (by omega) s1) (by norm_num : 1 ≤ 8 + 1 + 1))
    exact hG.abelian_heights_le_lem_2 h_step_hyp_48100
  generalize G (matrixLinearDef_294 (G s) (s + 1) (card γ * card α) + (s + 2 ^ G s + b * (s + 1) + π.F.natDegree * π.wt)
    + s + ρ) = C0 at hK h_step_hyp_13094
  have log_height_abs_le_lem : s * (C0 + 2 * (s * (s * s)) + 2 * (G s + 1)) ≤ G' s := by
    have linear_recurrence_eq_lem_486 : s * (s * s) ≤ G^[3] s := hG.tensor_liouville_le_lem_8 (U s1 (by norm_num)) (hG.tensor_liouville_le_lem_8 s1 s1)
    have matrix_linear_eq_lem_1882 : 2 * (s * (s * s)) ≤ G^[4] s := hG.tensor_liouville_le_lem_8 (le_trans (by norm_num) (U linear_recurrence_eq_lem_500 (by norm_num))) linear_recurrence_eq_lem_486
    have linear_recurrence_eq_lem_320 : 2 * (G s + 1) ≤ G^[3] s :=
      hG.tensor_liouville_le_lem_8 (le_trans (by norm_num) linear_recurrence_eq_lem_500) (hG.log_le_lem_14 g1 (le_trans (by norm_num) c1))
    have linear_recurrence_eq_lem_844 : C0 + 2 * (s * (s * s)) ≤ G^[13] s := hG.log_le_lem_14 h_step_hyp_13094 (U matrix_linear_eq_lem_1882 (by norm_num))
    have linear_recurrence_eq_lem_372 : C0 + 2 * (s * (s * s)) + 2 * (G s + 1) ≤ G^[14] s := hG.log_le_lem_14 linear_recurrence_eq_lem_844 (U linear_recurrence_eq_lem_320 (by norm_num))
    have core_arithmetic_le_of_matrix_zmod_lem := hG.tensor_liouville_le_lem_8 (U s1 (by norm_num)) linear_recurrence_eq_lem_372
    exact (core_arithmetic_le_of_matrix_zmod_lem.trans (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl)).trans (hL.2 s)
  have hcast : ((s + 1 : ℕ) : ℝ) = (s : ℝ) + 1 := by push_cast; ring
  rw [hcast] at hK
  refine hK.trans (add_le_add le_rfl ?_)
  have h_card_le_hyp_198 : card (β × α × α) ≤ s * (s * s) := by
    rw [Fintype.card_prod, Fintype.card_prod]
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
  have l1 : Real.log (card (β × α × α)) ≤ ((s * (s * s) : ℕ) : ℝ) :=
    (Real.log_le_self (by positivity)).trans (by exact_mod_cast h_card_le_hyp_198)
  have sqrtNormIntegralDef : Real.log ((G s : ℝ) + 1) ≤ ((G s + 1 : ℕ) : ℝ) :=
    (Real.log_le_self (by positivity)).trans (by push_cast; rfl)
  have convexMeasureDef_642 : 0 ≤ Real.log (card (β × α × α)) := Real.log_natCast_nonneg _
  have core_arithmetic_le_lem_1308 : 0 ≤ Real.log ((G s : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg (G s) : (0 : ℝ) ≤ G s)])
  calc (finrank ℚ F : ℝ) * ((C0 : ℝ) + 2 * Real.log (card (β × α × α)) + 2 * Real.log ((G s : ℝ) + 1))
      ≤ (s : ℝ) * ((C0 : ℝ) + 2 * ((s * (s * s) : ℕ) : ℝ) + 2 * ((G s + 1 : ℕ) : ℝ)) :=
        mul_le_mul (by exact_mod_cast IsPolyCoeffNatDegLePred6) (by linarith) (by positivity) (by positivity)
    _ = ((s * (C0 + 2 * (s * (s * s)) + 2 * (G s + 1)) : ℕ) : ℝ) := by push_cast; ring
    _ ≤ G' s := by exact_mod_cast log_height_abs_le_lem

end MatrixLinearNs2302

end Arithmetic2.AbelianHeights.MatrixLinearNs2836
