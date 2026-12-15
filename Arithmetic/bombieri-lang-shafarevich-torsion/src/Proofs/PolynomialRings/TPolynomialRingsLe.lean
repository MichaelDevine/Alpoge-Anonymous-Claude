import Proofs.MatrixLinear.TMvpolyPolyEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinGaloisNs2890.T
open ArtinGaloisNs2890.K
open PolynomialRingsNs (ArtinGaloisStruct462)
open MvPolynomial hiding funext
open Matrix hiding map
open Module (finrank)
variable {K L : Type} [Field K] [Field L] {N e e' k l m : ℕ} {X Y : Set (ArtinGaloisStruct14 K N)}

variable [NumberField K] {σ : K →+* ArtinGaloisStruct462} {U V : ℝ}
theorem polynomial_rings_le_lem_216 {f : ArtinGaloisNs82 K N e} (e1 : 1 ≤ e) (h : f.PolynomialRingsNs4 X Y) (g : GeneralPosition (2 * (ArtinGaloisNs2890.X.coreArithmeticDef_2492 N e + e)) X) (a : AbelianHeightsNs112 U X)
    (b : AbelianHeightsNs112 U Y) {z : ArtinGaloisStruct14 ArtinGaloisStruct462 N} (z0 : z ≠ 0) : e * complexAnalyticDef z ≤ complexAnalyticDef ((f.map σ).arithmeticAction z) + IsAbelianHeightsLePred24 N (ArtinGaloisNs2890.X.coreArithmeticDef_2492 N e + e) * (U + 1) := by
  obtain ⟨L, _, _, j, s, z, rfl, rfl⟩ := ArtinGaloisStruct26 σ z
  rw [show (f.map (j.comp s)).arithmeticAction (j ∘ z) = j ∘ (f.map s).arithmeticAction z from funext fun i =>
    (congrArg _ (map_map s j _).symm).trans (matrix_linear_iff_of_mvpoly_poly_lem_4 _ _ _), ArtinGaloisNs2890.X.log_height_finrank_le_lem_64, ArtinGaloisNs2890.X.log_height_finrank_le_lem_64]
  exact abelian_heights_le_of_mvpoly_poly_lem_10 (fun i => by
      obtain ⟨A, -, w⟩ := ArtinGaloisNs2890.X.matrixCoeffSumDef (f.map s) e1 (Nat.le_add_right _ _) (isHomogeneous_X_pow i _)
      exact Ideal.mem_span_range_iff_exists_fun.2 ⟨A, w.symm⟩) (h.map s) ((matrix_lt_lem_104 s).2 g) (a.map s) (b.map s)
    fun w => z0 (by rw [w]; exact funext fun _ => map_zero j)
theorem polynomial_rings_exists_lem_540 (C : ConvexMeasureNs1122 σ m) {X : Set (ArtinGaloisStruct14 K 1)} (mvpolyPolySuppDef_90 : GeneralPosition (2 * m) X) (a : AbelianHeightsNs112 V X) (g : GL (Fin 3) ArtinGaloisStruct462) (IsArtinGaloisEqPred1428 : 0 ≤ U)
    (b : ∀ t ∈ X, complexAnalyticDef (g.1 *ᵥ C.IsConvexMeasureExistsPred2 (σ ∘ t)) ≤ U) : ∃ (c : MatrixLinearNs1568 m → ArtinGaloisStruct462) (r : ArtinGaloisStruct462), r ≠ 0 ∧
      (∀ t, (fun i => eval t (matrix_linear_eq_lem_10438 c i)) = r • g.1 *ᵥ C.IsConvexMeasureExistsPred2 t) ∧
      complexAnalyticDef c ≤ 3 * (m + 1) ^ 2 * (U + m * V) + (3 * (m + 1) ^ 2) ^ 2 := by
  obtain ⟨L, _, _, j, s, G, rfl, hG⟩ := ArtinGaloisStruct26 σ fun p : _ × _ => g.1 p.1 p.2
  choose c hc using fun i => submodule_deg_sum_eq_lem (IsHomogeneous.sum Finset.univ _ _ fun l _ => ((C.hom.1 l).map s).C_mul (G (i, l)))
  have e : ∀ t i, eval t (matrix_linear_eq_lem_10438 (j ∘ Function.uncurry c) i) = (g.1 *ᵥ C.IsConvexMeasureExistsPred2 t) i := fun t i => by
    rw [← matrix_linear_eq_lem_6878, show matrix_linear_eq_lem_10438 (Function.uncurry c) i = _ from hc i]
    simp only [map_sum, map_mul, map_C, eval_C, eval₂_map, show ∀ p, j (G p) = _ from congrFun hG, eval_map]
    rfl
  have ev : ∀ (c : MatrixLinearNs1568 m → L) (t : ArtinGaloisStruct14 K 1) i, eval (j.comp s ∘ t) (matrix_linear_eq_lem_10438 (j ∘ c) i) =
      j (∑ μ, c (i, μ) * eval (s ∘ t) (mvpolyPolySumDef_62 L 1 m μ)) := fun c t i => by
    rw [← matrix_linear_eq_lem_6878]; exact (matrix_linear_iff_of_mvpoly_poly_lem_4 j _ (s ∘ t)).trans (by simp [matrix_linear_eq_lem_10438, smul_eval])
  have ne : ∀ t, t ≠ 0 → g.1 *ᵥ C.IsConvexMeasureExistsPred2 t ≠ 0 := fun t h => ArtinGaloisNs82.matrix_linear_eq_lem_10858 g _ ▸ (ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 g).polynomial_rings_ne_zero_lem_482 fun z =>
    h (C.matrix_linear_eq_zero_lem_812 t (congrFun z))
  obtain ⟨v, v1, v2, v3⟩ := small (fun p : X × Fin 3 × Fin 3 => sumDef (fun i => ∑ μ, c i μ * eval (s ∘ p.1.1) (mvpolyPolySumDef_62 L 1 m μ))
    (fun μ => eval (s ∘ p.1.1) (mvpolyPolySumDef_62 L 1 m μ)) p.2.1 p.2.2) (J := U + m * V) (by have := a.tensor_liouville_le_lem_6 mvpolyPolySuppDef_90; positivity)
    (fun p => (sum_exists_lem_274 _ _ _ _).trans (add_le_add ((ArtinGaloisNs2890.X.log_height_finrank_le_lem_64 j _).symm.trans_le ((congrArg complexAnalyticDef (funext fun i =>
      (ev (Function.uncurry c) _ i).symm.trans (e _ i))).trans_le (b _ p.1.2))) ((abelian_heights_le_lem_738 _ (a.map s _ ⟨_, p.1.2, rfl⟩).1).trans
      (mul_le_mul_of_nonneg_left (a.map s _ ⟨_, p.1.2, rfl⟩).2 m.cast_nonneg))))
    (LinearMap.pi fun i => Fintype.linearCombination L (mvpolyPolySumDef_62 L 1 m) ∘ₗ LinearMap.funLeft L L (Prod.mk i))
    ⟨Function.uncurry c, fun z => ne 1 one_ne_zero (funext fun i => by
      rw [← e, ← matrix_linear_eq_lem_6878, show matrix_linear_eq_lem_10438 (Function.uncurry c) i = 0 from congrFun z i, map_zero, map_zero]; rfl),
      fun p => (sum_eq_lem_1046 _ _ _ _ _).trans (sub_eq_zero.2 (mul_comm _ _))⟩
  have u := fun i => ((ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 g⁻¹).hom i).aeval _ (submodule_eq_lem_140 (j ∘ v))
  rw [mul_one] at u
  have w : ∀ t i, eval t (bind₁ (matrix_linear_eq_lem_10438 (j ∘ v)) ((ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 g⁻¹).F i)) = (g⁻¹.1 *ᵥ fun i => eval t (matrix_linear_eq_lem_10438 (j ∘ v) i)) i :=
    fun t i => (matrix_linear_eq_lem_13820 _ _ _).trans (congrFun (ArtinGaloisNs82.matrix_linear_eq_lem_10858 _ _) i)
  obtain ⟨r, hr⟩ := mvpoly_poly_eq_lem_1048 C u fun i l => sub_eq_zero.1 (prime_iff_lem_2.1 ((matrix_lt_lem_104 (j.comp s)).2 mvpolyPolySuppDef_90) _ _
    ((((C.hom.1 i).map _).mul (u l)).sub (((C.hom.1 l).map _).mul (u i))) (two_mul m).ge (by
      rintro _ ⟨t, x, rfl⟩
      obtain ⟨n, hn⟩ := Function.ne_iff.1 (ArtinGaloisNs82.matrix_linear_eq_lem_10858 g _ ▸ (ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 g).polynomial_rings_ne_zero_lem_482 (matrix_linear_ne_zero_lem_574 C (a t x).1))
      have : (fun i => eval (j.comp s ∘ t) (matrix_linear_eq_lem_10438 (j ∘ v) i)) = (eval (j.comp s ∘ t) (matrix_linear_eq_lem_10438 (j ∘ v) n) /
          (g.1 *ᵥ C.IsConvexMeasureExistsPred2 (j.comp s ∘ t)) n) • g.1 *ᵥ C.IsConvexMeasureExistsPred2 (j.comp s ∘ t) := funext fun i => by
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hn, ← e, ← e, ev, ev, ev, ev, ← map_mul, ← map_mul]
        exact congrArg j ((mul_comm _ _).trans ((sub_eq_zero.1 ((sum_eq_lem_1046 _ _ _ _ _).symm.trans (v2 (⟨t, x⟩, n, i)))).trans
          (mul_comm _ _)))
      simp only [map_sub, map_mul, aeval_eq_bind₁, w, this, mulVec_smul, mulVec_mulVec, g.inv_mul, one_mulVec, eval_map,
        Pi.smul_apply, smul_eq_mul, ConvexMeasureNs1122.IsConvexMeasureExistsPred2]
      ring))
  have k : ∀ t, (fun i => eval t (matrix_linear_eq_lem_10438 (j ∘ v) i)) = r • g.1 *ᵥ C.IsConvexMeasureExistsPred2 t := fun t => by
    rw [← mulVec_smul, show r • C.IsConvexMeasureExistsPred2 t = _ from funext fun i => ((w t i).symm.trans ((congrArg _ (hr i)).trans (by
      rw [map_mul, eval_C, eval_map]; rfl))).symm, mulVec_mulVec, g.mul_inv, one_mulVec]
  refine ⟨j ∘ v, r, fun z => v1 (funext fun i => map_injective j j.injective ((matrix_linear_eq_lem_6878 j v i).trans
    (MvPolynomial.funext fun t => by simpa [z] using congrFun (k t) i))), k, (ArtinGaloisNs2890.X.log_height_finrank_le_lem_64 j v).trans_le ?_⟩
  simpa [logHeightFinrankDef_2] using v3
omit [NumberField K] in
theorem polynomial_rings_dvd_lem_34 {m' : ℕ} (C : ConvexMeasureNs1122 σ m) (C' : ConvexMeasureNs1122 σ m') (h : Associated (map σ C.q) (map σ C'.q)) : C.q ∣ C'.q := by
  obtain ⟨u, h⟩ := h
  obtain ⟨r, -, e⟩ := isUnit_iff_eq_C_of_isReduced.1 u.isUnit
  obtain ⟨μ, n⟩ := ne_zero_iff.1 C.prime.ne_zero
  refine ⟨MvPolynomial.C (C'.q.coeff μ / C.q.coeff μ), map_injective σ σ.injective ?_⟩
  rw [map_mul, map_C, map_div₀, ← coeff_map, ← coeff_map, ← h, e, mul_comm _ (MvPolynomial.C r), coeff_C_mul,
    mul_div_cancel_right₀ _ n, mul_comm]
theorem polynomial_rings_eq_lem_1376 {δ b D n J : ℕ} {f : PolynomialRingsNs582 K δ} (C : MvpolyPolyStruct234 f σ b D n J) {j : ℕ} (h : j < J) (t : ArtinGaloisStruct14 ArtinGaloisStruct462 1) :
    ∃ c : ArtinGaloisStruct462, (C.C (j + 1)).IsConvexMeasureExistsPred2 (((C.φ j).map σ).arithmeticAction t) = c • f.up σ ((C.C j).IsConvexMeasureExistsPred2 t) :=
  let ⟨c, e⟩ := (C.step j h).2.2.2
  ⟨σ c, funext fun i => by
    have := congrArg (eval₂Hom σ t) (e i)
    simp only [map_mul, eval₂Hom_bind₁, eval₂Hom_C, coe_eval₂Hom] at this
    exact Eq.trans (congrArg (eval₂ σ · _) (funext fun l => eval_map _ _ _)) this⟩

end ArtinGaloisNs2890.T
