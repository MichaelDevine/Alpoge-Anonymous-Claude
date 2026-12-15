import Proofs.WittSubspace.KMatrix10
import Proofs.AbelianHeights.KCoeffDvd14

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842.K
open NumberField Filter Topology Height MvPolynomial

def CoreArithmeticNs1694 (S : ArtinGaloisNs1188) : (∀ m, S.k m) →+* S.G where
  toFun := S.artinGaloisDef_1108
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
theorem matrix_linear_iff_lem_1024 {S : ArtinGaloisNs1188} {x y : ∀ m, S.k m} : CoreArithmeticNs1694 S x = CoreArithmeticNs1694 S y ↔ ∀ᶠ m in (S.𝒰 : Filter ℕ), x m = y m :=
  Germ.coe_eq.trans ⟨fun h => h.mono fun _ e => Subtype.ext e, fun h => h.mono fun _ e => congrArg Subtype.val e⟩
theorem complex_analytic_iff_lem_58 {S : ArtinGaloisNs1188} {x : ∀ m, S.k m} : CoreArithmeticNs1694 S x = 0 ↔ ∀ᶠ m in (S.𝒰 : Filter ℕ), x m = 0 := matrix_linear_iff_lem_1024 (y := 0)
theorem mvpoly_poly_eventually_lem_42 {S : ArtinGaloisNs1188} {x : ∀ m, S.k m} (h : CoreArithmeticNs1694 S x ≠ 0) : ∀ᶠ m in (S.𝒰 : Filter ℕ), x m ≠ 0 :=
  Ultrafilter.eventually_not.2 fun e => h (complex_analytic_iff_lem_58.2 e)
theorem tensor_liouville_eq_of_mvpoly_poly_lem_10 {S : ArtinGaloisNs1188} {ι : Type} (x : ι → ∀ m, S.k m) (f : MvPolynomial ι ℤ) :
    CoreArithmeticNs1694 S (fun m => aeval (x · m) f) = aeval (fun l => CoreArithmeticNs1694 S (x l)) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [eq_intCast, map_intCast]
    exact map_intCast (CoreArithmeticNs1694 S) a
  | add p q hp hq =>
    simp only [map_add]
    rw [← hp, ← hq]; rfl
  | mul_X p i hp =>
    simp only [map_mul, aeval_X]
    rw [← hp]; rfl

theorem tensor_liouville_eq_lem_286 (h0 : CardStruct) (matrixMatrixDef_250 : artinGaloisDef_174) : IsArtinGaloisMemPred42 := by
  intro S k₀ ν β _ _ κ _ ρ a n ξ δ h_step_hyp_11046 x e schemes_curves_prop_lem_1272 w matrix_linear_eq_zero_lem_412 hO mvpolyPolyIdealDef_142 hδ hW polynomial_rings_lt_lem_158 hl ε ε0
  classical
  have : CharZero S.G := charZero_of_injective_ringHom
    ((Germ.coeRingHom (S.𝒰 : Filter ℕ)).comp (Pi.constRingHom ℕ ℂ)).injective
  obtain ⟨r, I, c, coreArithmeticDef_926, hi, ha⟩ := convexMeasureDef_26 k₀ _ mvpolyPolyIdealDef_142
  choose y core_arithmetic_le_lem_1694 y2 using fun i => matrix_linear_eq_zero_lem_412 (coreArithmeticDef_926 i)
  let X : (Fin ρ ⊕ Fin r) ⊕ ν → ∀ m, S.k m := Sum.elim (Sum.elim (ξ ∘ I) y) ξ
  have zmodDef_180 : (fun l => CoreArithmeticNs1694 S (X l)) ∘ Sum.inl = Sum.elim ((fun j => S.artinGaloisDef_1108 (ξ j)) ∘ I) c :=
    funext (Sum.rec (fun _ => rfl) fun i => (core_arithmetic_le_lem_1694 i).symm)
  rw [← zmodDef_180] at hi ha
  obtain ⟨P, hP⟩ := eqns (fun l => CoreArithmeticNs1694 S (X l)) hi ha
  obtain ⟨C₀, C0, hC⟩ : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ᶠ m in (S.𝒰 : Filter ℕ), ∑ l, S.ht (X l) m ≤ C₀ := by
    have b : ∀ j, ∃ C, ∀ᶠ m in (S.𝒰 : Filter ℕ), S.ht (ξ j) m ≤ C := fun j => by
      obtain ⟨z, C, e, h⟩ := hO j
      exact ⟨C, by filter_upwards [matrix_linear_iff_lem_1024.1 e, h] with m e h; simpa only [ArtinGaloisNs1188.ht, e] using h⟩
    have : ∀ l, ∃ C, ∀ᶠ m in (S.𝒰 : Filter ℕ), S.ht (X l) m ≤ C :=
      Sum.rec (Sum.rec (fun l => b (I l)) fun i => ⟨1, (y2 i).eventually (eventually_le_nhds one_pos)⟩) b
    choose C hC using this
    exact ⟨|∑ l, C l| + 1, by positivity, (eventually_all.2 hC).mono fun m h =>
      (Finset.sum_le_sum fun l _ => h l).trans ((le_abs_self _).trans (by linarith))⟩
  obtain ⟨η, val_fld_3528, hη⟩ : ∃ η : ℝ, 0 < η ∧ (a + 1) * (η * C₀) = ε / 2 := ⟨ε / 2 / (a + 1) / C₀, by positivity, by field_simp⟩
  obtain ⟨𝓗, C, fin, z0, matrixMatrixDef_250⟩ := matrixMatrixDef_250 _ _ P η val_fld_3528
  have lim := (((S.matrix_linear_mem_of_mvpoly_poly_lem_134.const_mul C).add (polynomial_rings_lt_lem_158.add ((tendsto_finsetSum Finset.univ fun i _ => y2 i).const_mul 2))).const_mul
    (a : ℝ)).add (small S (a * (ρ + r) + n))
  simp only [mul_zero, add_zero, Finset.sum_const_zero] at lim
  have ch : ∀ i j, ∀ᶠ m in (S.𝒰 : Filter ℕ), ∑ l, h_step_hyp_11046 i (I l) m * aeval (X · m) (pderiv (.inl (.inl l)) (P j)) +
      h_step_hyp_11046 i j m * aeval (X · m) (pderiv (.inr j) (P j)) = 0 := fun i j => by
    have h := log_card_sum_le_lem (δ i) (fun l => CoreArithmeticNs1694 S (X l)) (P j)
    have k : ∀ l, δ i (CoreArithmeticNs1694 S (X (.inl (.inr l)))) = 0 := fun l =>
      (congrArg (δ i) (core_arithmetic_le_lem_1694 l).symm).trans ((δ i).map_algebraMap ⟨_, coreArithmeticDef_926 l⟩)
    have linear_recurrence_eq_lem_486 : ∀ l, δ i (CoreArithmeticNs1694 S (X (.inl (.inl l)))) = CoreArithmeticNs1694 S (h_step_hyp_11046 i (I l)) := fun l => hδ i (I l)
    have linear_recurrence_eq_lem_500 : δ i (CoreArithmeticNs1694 S (X (.inr j))) = CoreArithmeticNs1694 S (h_step_hyp_11046 i j) := hδ i j
    rw [(hP j).1, map_zero, Fintype.sum_sum_type, Fintype.sum_sum_type, Finset.sum_eq_single j
      (fun l _ hl => by rw [(hP j).2.2 l hl, map_zero, mul_zero]) (by simp)] at h
    simp only [k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, zero_mul, Finset.sum_const_zero, add_zero, ← tensor_liouville_eq_of_mvpoly_poly_lem_10, ← map_mul, ← map_sum, ← map_add] at h
    exact (complex_analytic_iff_lem_58.1 h.symm).mono fun m hm => by simpa using hm
  have coreArithmeticDef_438 : ∀ H ∈ 𝓗, ∀ᶠ m in (S.𝒰 : Filter ℕ), aeval (fun l => X (.inl l) m) H ≠ 0 := fun H hH =>
    mvpoly_poly_eventually_lem_42 (x := fun m => aeval (fun l => X (.inl l) m) H) (by
      rw [tensor_liouville_eq_of_mvpoly_poly_lem_10 (fun l => X (.inl l)) H]
      exact (MatrixLinearNs2372.CurveReduction.mvpoly_poly_val_eq_lem hi).matrix_linear_ne_zero_of_matrix_lem_2 (by rintro rfl; exact z0 hH))
  filter_upwards [hl, hC, lim.eventually (eventually_le_nhds (half_pos ε0)), eventually_all.2 fun i => eventually_all.2 (ch i),
    (eventually_all_finite fin).2 coreArithmeticDef_438, eventually_all.2 fun j => complex_analytic_iff_lem_58.1 ((tensor_liouville_eq_of_mvpoly_poly_lem_10 X (P j)).trans (hP j).1),
    eventually_all.2 fun j => mvpoly_poly_eventually_lem_42 ((tensor_liouville_eq_of_mvpoly_poly_lem_10 X _).trans_ne (hP j).2.1)] with m ⟨x0, hl⟩ hC lim ch coreArithmeticDef_438 p0 p1
  have := S.sum_exists_of_lin_indep_lem m
  let V : Fin ρ ⊕ Fin r → (Fin ρ ⊕ Fin r) ⊕ ν → S.k m := fun s => Sum.elim (fun t => if s = t then 1 else 0) fun j =>
    -aeval (X · m) (pderiv (.inl s) (P j)) / aeval (X · m) (pderiv (.inr j) (P j))
  obtain ⟨A, B, A1, WittSubspaceNs1172, g⟩ := tac_step_26 (X · m) V (fun _ _ => rfl) (fun i j => h_step_hyp_11046 i j m) (Matrix.of fun i l => h_step_hyp_11046 i (I l) m)
    (fun i j => by
      simp only [V, Sum.elim_inr, Matrix.of_apply, ← mul_div_assoc, ← Finset.sum_div, mul_neg, Finset.sum_neg_distrib]
      exact eq_div_of_mul_eq (p1 j) (eq_neg_of_add_eq_zero_right (ch i j))) (x m) e a n (hW m) x0 hl
  have q := (matrixMatrixDef_250 (S.k m) (X · m) V ⟨p0, by
    rw [show (Matrix.of fun i j => aeval (X · m) (pderiv (.inr j) (P i))) =
      Matrix.diagonal fun j => aeval (X · m) (pderiv (.inr j) (P j)) from Matrix.ext fun i j => by
        by_cases h : i = j
        · rw [h, Matrix.diagonal_apply_eq, Matrix.of_apply]
        · rw [Matrix.diagonal_apply_ne _ h, Matrix.of_apply, (hP i).2.2 j (Ne.symm h), map_zero], Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun j _ => p1 j, fun _ _ => rfl, fun s j => by
      rw [Fintype.sum_sum_type, Finset.sum_eq_single j (fun l _ hl => by rw [(hP j).2.2 l hl, map_zero, mul_zero])
        (by simp)]
      simp only [V, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [div_mul_cancel₀ _ (p1 j), add_neg_cancel]⟩).resolve_left (fun ⟨H, a, b⟩ => coreArithmeticDef_438 H a b) A B A1 WittSubspaceNs1172
  have d0 : (0 : ℝ) < Module.finrank ℚ (S.k m) := one_pos.trans_le (finrank_le_lem_6 S m)
  have h1 := S.pos m
  have tensor_liouville_eq_lem : ∀ b, absDef_560 (fun i => (x m b i : ℂ)) = logHeight (x m b) / Module.finrank ℚ (S.k m) := fun b =>
    ((h0.1 _ _).1 _ ⟨S.k m, this, x m b, 1, one_ne_zero, x0 b, fun i => (one_mul _).symm,
      (div_mul_cancel₀ _ d0.ne').symm⟩).1
  simp only [tensor_liouville_eq_lem, ← mul_div_assoc, ← Finset.sum_div]
  simp only [ArtinGaloisNs1188.ht, ← Finset.sum_div] at hC lim
  change _ ≤ a * (_ + _ + 2 * ∑ c, logHeight₁ (y c m)) + _ at g
  change _ ≤ _ + _ * (C * (discrFinrankLogDef_6 (S.k m) + _)) at q
  rw [div_le_iff₀ h1, div_le_iff₀ d0] at hC
  rw [div_le_iff₀ d0]
  generalize (Module.finrank ℚ (S.k m) : ℝ) = d at *
  have sqrtNormIntegralDef : a * (d * (C * (discrFinrankLogDef_6 (S.k m) + d)) + w m * d + 2 * ∑ c, logHeight₁ (y c m)) + (a * (ρ + r) + n) * d ≤
      ε / 2 * (S.h m * d) := le_of_eq_of_le (by field_simp; ring) (mul_le_mul_of_nonneg_right lim (mul_pos h1 d0).le)
  have core_arithmetic_le_lem_1308 := mul_le_mul_of_nonneg_left (q.trans (add_le_add_left (mul_le_mul_of_nonneg_left hC val_fld_3528.le) _))
    (Nat.cast_nonneg (α := ℝ) a)
  have core_arithmetic_le_lem_2090 : 0 ≤ η * C₀ * (S.h m * d) := by positivity
  have core_arithmetic_le_lem_6338 := congrArg (· * (S.h m * d)) hη
  beta_reduce at core_arithmetic_le_lem_6338
  linarith

end OptimalSubvarieties.MatrixLinearNs1842.K
