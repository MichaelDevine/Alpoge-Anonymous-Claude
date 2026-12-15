import Proofs.PolynomialRings.CoreArithmeticNs2522CoreArithmeticNs2912
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmetic2238

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K CoreArithmeticNs1168.K.PolynomialRingsNs1402 Matrix SchemesCurvesGaloisNs4 CoreArithmeticNs1650.K

theorem computable_iff_lem_24 : ∃ D T : ℕ → ℕ, Computable D ∧ Computable T ∧ ∀ (g N M : ℕ) (W : ℕ → ℕ → AlgebraicNumbers) (y : ℕ → AlgebraicNumbers)
    (ζ : AlgebraicNumbers) (e : AlgebraicNumbers →+* ℂ), M ≠ 0 → 8 ∣ N → N ∣ M → e ζ = ex (1 / M ^ 2) →
    (∀ j < M ^ g * M ^ g, y j = W (coreArithmeticDef_28 (N * M) g (coreArithmeticDef_2238 M g j) (coreArithmeticDef_1894 M g j)) 0) →
    ((∃ (Ω : _) (κ : ℂ), MatrixLinearNs1282 Ω ∧ κ ≠ 0 ∧ ∀ (l : MatrixLinearNs1568 (Fin g) (N * M)) (b : MatrixLinearNs1568 (Fin g) N),
        core_arithmetic_nonempty_lem N Ω (core_arithmetic_eq_lem_118 M (up l)) b = κ * e (W (artinGaloisDef_1424 l) (artinGaloisDef_1424 b))) ↔
      ((CoreArithmeticNs1482 fun b => y (primeDef_258 g M b) ≠ 0) ∧ ComplexAnalyticNs60 ζ (D (g + M)) (T (g + M)) fun b => y (primeDef_258 g M b)) ∧
        ∀ L < (N * M) ^ g * (N * M) ^ g, ∀ B < N ^ g * N ^ g, IsCoreArithmeticEqPred2860 g N M ζ W L B) := by
  obtain ⟨D, hD, null⟩ := core_arithmetic_ne_zero_of_computable_lem
  obtain ⟨A, hA, -, card_sum_le_lem_160⟩ := MatrixLinearNs718.sum_prod_eq_zero_of_computable_mono_lem_2
  refine ⟨D, fun n => A n * (D n + 1), hD, Primrec.nat_mul.to_comp.comp hA (Computable.succ.comp hD),
    fun g N M W y ζ e M₀ h_dvd_hyp_98 hM z hy => ?_⟩
  have := NeZero.mk M₀
  have : NeZero N := ⟨ne_zero_of_dvd_ne_zero M₀ hM⟩
  have val (Ω) (c : MatrixLinearNs1568 (Fin g) M) : CoreArithmeticNs1748 Ω (PolynomialRingsNs410.linear_recurrence_eq_of_computable_lem (PolynomialRingsNs410.polynomialRingsDef_1072 c)) = matrixMatrixDef_44 M Ω c :=
    congrArg _ (by ext <;> simp [IsConvexMeasureExistsPred2, PolynomialRingsNs410.linear_recurrence_eq_of_computable_lem, PolynomialRingsNs410.polynomialRingsDef_1072])
  have rule {κ} (inf_place_fld_8 : κ ≠ 0) (L B) :
      IsCoreArithmeticEqPred2860 g N M (e ζ) (fun L B => κ * e (W L B)) L B ↔ IsCoreArithmeticEqPred2860 g N M ζ W L B := by
    simp only [IsCoreArithmeticEqPred2860]
    rw [mul_assoc, mul_left_comm _ κ, mul_right_inj' inf_place_fld_8, ← map_pow, ← map_pow, ← map_mul, ← map_mul, e.injective.eq_iff]
  refine ⟨fun ⟨Ω, κ, h, inf_place_fld_8, w⟩ => ?_, fun ⟨⟨core_arithmetic_ne_zero_lem_632, mvpoly_poly_exists_lem_76⟩, w⟩ => ?_⟩
  · have col (r : MatrixLinearNs1568 (Fin g) M) : matrixMatrixDef_44 M Ω r = κ * e (W (coreArithmeticDef_28 (N * M) g (coreArithmeticDef_2238 M g (artinGaloisDef_1424 r))
        (coreArithmeticDef_1894 M g (artinGaloisDef_1424 r))) 0) := by
      have le := Nat.le_mul_of_pos_left M (NeZero.pos N)
      have := w (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le) 0
      beta_reduce at this
      rw [witt_subspace_ne_zero_lem_248 h, mvpoly_poly_eq_lem_4, show IsConvexMeasureExistsPred2 (0 : MatrixLinearNs1568 (Fin g) N) = 0 by ext <;> simp [IsConvexMeasureExistsPred2], ← core_arithmetic_eq_lem_1670 (s := N * M)
        (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le) (core_arithmetic_eq_lem_19640 r),
        ← core_arithmetic_eq_lem_1670 (f := 0) (f' := 0) 0 (by simp)] at this
      refine (congrArg (CoreArithmeticNs1748 Ω) (witt_eq_of_prime_lem_20 r)).trans (.trans (b := CoreArithmeticNs1748 Ω (core_arithmetic_eq_lem_118 M (up (m := N * M)
        (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le)))) rfl ?_)
      simpa [sym, coreArithmeticDef_28, ex] using this
    have v (r : MatrixLinearNs1568 (Fin g) M) : CoreArithmeticNs1748 Ω (PolynomialRingsNs410.linear_recurrence_eq_of_computable_lem (PolynomialRingsNs410.polynomialRingsDef_1072 r)) = κ * e (y (primeDef_258 g M r)) := by
      rw [val, hy _ (primeDef_258 g M r).2]
      exact col r
    refine ⟨⟨fun b => (MatrixLinearNs718.polynomial_rings_ne_zero_of_matrix_lem_4 (h_dvd_hyp_98.trans hM) M₀ h b).imp fun c o =>
      ⟨o.1, fun q => o.2 (by rw [v, q, map_zero, mul_zero])⟩, fun l le x hx => ?_⟩, fun L hL B hB => ?_⟩
    · have := card_sum_le_lem_160 g M l (.trans (by decide) (h_dvd_hyp_98.trans hM)) M₀ (fun m => e (x m)) (fun P lt => by
        simpa only [← z, CoreArithmeticNs1650.K.row, map_zpow₀, map_sum, map_mul, map_zero] using congrArg e (hx P (Nat.cast_le.2
          (lt.le.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ le)))))) Ω h
      simp only [MatrixLinearNs718.matrixDef_726, v, Finset.prod_mul_distrib, mul_left_comm _ (∏ _ : Fin l, κ), ← Finset.mul_sum, ← map_prod,
        ← map_mul, ← map_sum] at this
      exact (map_eq_zero e).1 ((mul_eq_zero.1 this).resolve_left (Finset.prod_ne_zero_iff.2 fun _ _ => inf_place_fld_8))
    · obtain ⟨l, hl⟩ := (primeDef_258 g (N * M)).surjective ⟨L, hL⟩
      obtain ⟨b, hb⟩ := (primeDef_258 g N).surjective ⟨B, hB⟩
      obtain rfl : artinGaloisDef_1424 l = L := congrArg Fin.val hl
      obtain rfl : artinGaloisDef_1424 b = B := congrArg Fin.val hb
      exact (rule inf_place_fld_8 _ _).1 (z ▸ (core_arithmetic_iff_of_matrix_lem hM h col l b).2 (w l b))
  obtain ⟨κ, Ω, inf_place_fld_8, h, v⟩ := null g M AlgebraicNumbers e ζ z (h_dvd_hyp_98.trans hM) M₀ _ core_arithmetic_ne_zero_lem_632 fun l le x hx => mvpoly_poly_exists_lem_76 l le x fun P _ => hx P le_top
  exact ⟨Ω, κ, h, inf_place_fld_8, fun l b => (core_arithmetic_iff_of_matrix_lem (W := fun L B => κ * e (W L B)) hM h (fun r => (val Ω r).symm.trans
    ((v r).trans (congrArg (κ * e ·) (hy _ (primeDef_258 g M r).2)))) l b).1 (z ▸ (rule inf_place_fld_8 _ _).2 (w _ (primeDef_258 g _ l).2 _ (primeDef_258 g _ b).2))⟩

theorem CoreArithmeticNs2912.matrix_linear_eq_of_submodule_matrix_lem_20 {ζ : AlgebraicNumbers} {g N M : ℕ} {w : MatrixLinearNs1568 (Fin g) (N * M) → MatrixLinearNs1568 (Fin g) N → AlgebraicNumbers}
    (h : CoreArithmeticNs2912 ζ (M := M) w) (M₀ : M ≠ 0) (h_dvd_hyp_98 : 8 ∣ N) (hM : N ∣ M) {e : AlgebraicNumbers →+* ℂ} (he : e ζ = ex (1 / M ^ 2)) :
    ∃ (Ω : _) (κ : ℂ), MatrixLinearNs1282 Ω ∧ κ ≠ 0 ∧ ∀ l b, core_arithmetic_nonempty_lem N Ω (core_arithmetic_eq_lem_118 M (up l)) b = κ * e (w l b) := by
  obtain ⟨D, T, -, -, key⟩ := computable_iff_lem_24
  obtain ⟨e', Ω, κ, matrix_linear_eq_zero_lem_1192, k⟩ := h
  have inj (s : ℕ) : Function.Injective (artinGaloisDef_1424 : MatrixLinearNs1568 (Fin g) s → ℕ) :=
    Fin.val_injective.comp (primeDef_258 g s).injective
  obtain ⟨W, hW⟩ : ∃ W : ℕ → ℕ → AlgebraicNumbers, ∀ l b, w l b = W (artinGaloisDef_1424 l) (artinGaloisDef_1424 b) :=
    ⟨Function.extend artinGaloisDef_1424 (fun l => Function.extend artinGaloisDef_1424 (w l) 0) 0, fun l b => by
      rw [(inj _).extend_apply, (inj _).extend_apply]⟩
  simp only [hW] at k ⊢
  exact (key g N M W _ ζ e M₀ h_dvd_hyp_98 hM he fun _ _ => rfl).2 ((key g N M W _ ζ e' M₀ h_dvd_hyp_98 hM matrix_linear_eq_zero_lem_1192 fun _ _ => rfl).1 ⟨Ω, κ, k⟩)

end CoreArithmeticNs2522
