import Proofs.MatrixLinear.PolynomialRingsNs688NormIntegralEq
import Proofs.CoreArithmetic.PolynomialRingsNs1402MonoEq66
import Proofs.PolynomialRings.PolynomialRingsNs1402CoreArithmeticNs1934
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLe
import Proofs.MatrixLinear.PMono
import Proofs.PolynomialRings.MatrixLinearNs2118PolynomialRingsLt

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs1402.PolynomialRingsNs688
open PureShimura Matrix MvPolynomial PureShimuraBounds.K
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open MatrixLinearNs1676.MatrixLinearNs2118 (core_arithmetic_iff_lem_556 polynomial_rings_prop_lem_952)
attribute [local irreducible] A
variable {F : ℕ → ℕ} {R a j : ℕ} {σ τ : Type}

theorem polynomial_rings_le_lem_80 (g : PolynomialRingsNs712 F) (h : a ≤ A j R) (l : j ≤ 9 := by decide) : a ≤ F R := (ArtinGaloisNs2270.up h l).trans (g.le R)
theorem polynomial_rings_ne_zero_lem_310 {α : Type} [MatrixLinearNs44 ℂ α] (l : 1 ≤ R) (i) : IsArtinGaloisEqPred1512 R fun x : α => MatrixLinearNs44.e (K := ℂ) x i ≠ 0 := fun w x w' x' e h z =>
  h (P.rel (T := artinGaloisDef_1422) (P.co (P.matrix_linear_eq_lem_5714 l) i) (P.IsAbelianHeightsLePred24 (b := (0 : ℂ)) fun _ => PolynomialRingsNs274.polynomial_rings_le_lem_102 l) w' x' w x (P.matrix_linear_le_lem_556 e) z)
theorem polynomial_rings_eq_lem_5428 (B : ContainsSpecialLinear R) {x : σ → ℂ} {y : τ → ℂ} (h : PolynomialRingsNs402 R x) (h' : PolynomialRingsNs402 R y) : PolynomialRingsNs402 (A 1 R) fun i : σ × τ => x i.1 * y i.2 := by
  obtain ⟨x0, s, s0, h⟩ := h
  obtain ⟨sumDef_200, t, t0, h'⟩ := h'
  obtain ⟨i, hi⟩ := Function.ne_iff.1 x0
  obtain ⟨k, hk⟩ := Function.ne_iff.1 sumDef_200
  exact ⟨fun e => mul_ne_zero hi hk (congrFun e (i, k)), _, mul_ne_zero s0 t0, fun i => by
    rw [mul_mul_mul_comm]; exact matrix_linear_le_lem_554 (PolynomialRingsNs274.card_sum_le_lem_134 (h _) (h' _) (P.IsCoreArithmeticEqPred2 B)) (PolynomialRingsNs274.mvpoly_poly_le_lem_174 B)⟩
theorem polynomial_rings_prop_of_matrix_lem_32 {n m : ℕ} (B : ContainsSpecialLinear R) (l : n ≤ R) {α : Matrix (Fin m) (Fin n) ℚ} {y z} (a : MatrixLinearNs1734 R α) (h : IsArtinGaloisEqPred1018 ℝ R y) (h' : IsArtinGaloisEqPred1018 ℝ R z) :
    IsArtinGaloisEqPred1018 ℝ (A 1 (A 1 (A 1 R))) (submoduleMatrixMatrixDef_2 α *ᵥ y + z) := fun i => by
  have u : PolynomialRingsNs410 (A 1 (A 1 R)) (∑ k, (α i.1 k : ℝ) * y k) := matrix_linear_le_lem_554 (PolynomialRingsNs274.card_sum_prod_le_lem_10 ((Finset.card_fin n).le.trans (ArtinGaloisNs2270.IsIdealAbsExistsPred l)) fun k _ =>
    matrix_linear_le_lem_554 (PolynomialRingsNs274.card_sum_le_lem_134 (P.coeff_ne_zero_lem_18 (Rat.castHom ℝ) (a i.1 k)) (h (k, ())) (P.IsCoreArithmeticEqPred2 B)) (PolynomialRingsNs274.mvpoly_poly_le_lem_174 B)) (PolynomialRingsNs274.mvpoly_poly_le_lem_174 (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 B))
  have v : PolynomialRingsNs410 (A 1 (A 1 R)) (z i.1) := matrix_linear_le_lem_554 (h' i) (ArtinGaloisNs2270.IsIdealAbsExistsPred (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl))
  exact matrix_linear_le_lem_554 (PolynomialRingsNs274.polynomial_rings_le_lem_932 u v (P.IsCoreArithmeticEqPred2 (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 B)))) (PolynomialRingsNs274.mvpoly_poly_le_lem_174 (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 B)))
section
variable [Fintype σ] [Fintype τ]
theorem matrix_linear_lt_lem_72 : diff_deriv_eq_lem ℂ (σ → ℂ) = Fintype.card σ := by
  unfold diff_deriv_eq_lem
  exact (Fintype.card_congr (β := σ × Unit) (Equiv.refl _)).trans (by simp)
theorem matrix_linear_le_lem_1868 : diff_deriv_eq_lem ℂ ((σ → ℂ) × (τ → ℂ)) = Fintype.card σ + Fintype.card τ := by
  unfold diff_deriv_eq_lem
  exact (Fintype.card_congr (β := σ × Unit ⊕ τ × Unit) (Equiv.refl _)).trans (by simp)
theorem polynomial_rings_exists_of_card_lem (B : ContainsSpecialLinear R) (l : Fintype.card σ + Fintype.card τ ≤ R) (l' : Fintype.card (σ × τ) ≤ R) {C : (σ → ℂ) → Prop}
    {Z : (σ × τ → ℂ) → Prop} (c : IsArtinGaloisEqPred1512 R C) (z : IsArtinGaloisEqPred1512 R Z) :
    IsArtinGaloisEqPred1512 (A 1 (A 1 R)) fun p : (σ → ℂ) × (τ → ℂ) => C p.1 ∧ (∃ i, p.2 i ≠ 0) ∧ Z fun i => p.1 i.1 * p.2 i.2 := by
  have n := matrix_linear_le_lem_1868.le.trans l
  have witt_subspace_eq_lem_336 : MatrixLinearNs2040 ℂ R fun p : (σ → ℂ) × (τ → ℂ) => p.1 := fun i => P.matrix_linear_eq_lem_5714 (K := ℂ) (α := (σ → ℂ) × (τ → ℂ)) (P.IsCoreArithmeticEqPred2 B) (Sum.inl i)
  have core_arithmetic_exists_lem_182 : MatrixLinearNs2040 ℂ (A 1 R) fun (p : (σ → ℂ) × (τ → ℂ)) (i : σ × τ) => p.1 i.1 * p.2 i.2 := fun i => by
    refine ⟨X (Sum.inl (i.1.1, ())) * X (Sum.inr (i.1.2, ())), PolynomialRingsNs274.polynomial_rings_eq_lem_1320 (PolynomialRingsNs274.polynomial_rings_eq_lem_1784 n (PolynomialRingsNs274.mvpoly_poly_eq_lem_2430 (P.IsCoreArithmeticEqPred2 B) _) (PolynomialRingsNs274.mvpoly_poly_eq_lem_2430 (P.IsCoreArithmeticEqPred2 B) _)
      (P.IsCoreArithmeticEqPred2 B)) (PolynomialRingsNs274.mvpoly_poly_le_lem_174 B), fun p => ?_⟩
    rw [ev, map_mul, eval_X, eval_X]
    rfl
  have d1 := matrix_iff_lem_174 (P.matrix_linear_eq_lem_5214 n (matrix_linear_lt_lem_72.le.trans ((Nat.le_add_right _ _).trans l)) (P.IsCoreArithmeticEqPred2 B) witt_subspace_eq_lem_336 c) (ArtinGaloisNs2270.IsIdealAbsExistsPred (j := 1) (PolynomialRingsNs274.mvpoly_poly_le_lem_174 B))
  have d2 := matrix_iff_lem_174 (P.matrix_linear_eq_lem_5214 (ArtinGaloisNs2270.IsIdealAbsExistsPred n) (ArtinGaloisNs2270.IsIdealAbsExistsPred (matrix_linear_lt_lem_72.le.trans l')) (P.IsCoreArithmeticEqPred2 (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 B)) core_arithmetic_exists_lem_182 (matrix_iff_lem_174 z (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl))) (PolynomialRingsNs274.mvpoly_poly_le_lem_174 (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 B))
  exact fun w p w' p' e h => ⟨d1 w p w' p' e h.1, h.2.1.imp fun i => polynomial_rings_ne_zero_lem_310 (α := (σ → ℂ) × (τ → ℂ)) (P.IsCoreArithmeticEqPred2 (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 B)))
    (Sum.inr (i, ()) : σ × Unit ⊕ τ × Unit) w p w' p' e,
    d2 w p w' p' e h.2.2⟩
end

theorem cone_2 (core_arithmetic_eq_lem_4396 : IsCompactMatrixNormExistsPred2) (card_iff_lem_18 : IsMatrixCardExistsPred4) (F : ℕ → ℕ) (g : PolynomialRingsNs712 F) : IsDiffAbsExistsPred F := fun D R Q B hB M w r θ l s bs v => by
  obtain ⟨⟨𝒯, b, one⟩, polynomial_rings_lt_lem_158, linear_recurrence_eq_lem_96, -, full⟩ := bs
  have constantZero : ContainsSpecialLinear B := le_trans Q.sd.1 hB
  have n1 : D.n ≤ B := Q.sd.2.1.1.trans hB
  have L := core_arithmetic_le_lem_1238 (polynomial_rings_prop_lem_952 (D := D) l.1 l.2.1) (polynomial_rings_le_lem_80 g (ArtinGaloisNs2270.tensorPower (j := 1) constantZero (ArtinGaloisNs2270.IsIdealAbsExistsPred l.2.2) (ArtinGaloisNs2270.tensorPower (j := 0) constantZero (ArtinGaloisNs2270.IsIdealAbsExistsPred n1) (ArtinGaloisNs2270.IsAbelianHeightsLePred24 constantZero (by decide)))))
  have u := abs_eq_lem_1510 g
  have core_arithmetic_eq_lem_20322 : B ≤ F (F B) := (u _).trans (u _)
  have h_lt_hyp_1872 : F (F (F B)) ≤ F (F (F (F (F B)))) := (u _).trans (u _)
  have SchemesCurvesNs650 : ContainsSpecialLinear (F (F B)) := le_trans constantZero core_arithmetic_eq_lem_20322
  have e1 : W.deriv_eq_zero_lem D ≤ F (F B) := (Nat.div_le_self _ _).trans ((rank_le_width _).trans (n1.trans core_arithmetic_eq_lem_20322))
  have e2 : w ≤ F (F B) := le_trans (by omega) core_arithmetic_eq_lem_20322
  have core_arithmetic_le_lem_3474 : F (F B) * (w + 1) ^ W.deriv_eq_zero_lem D * (W.deriv_eq_zero_lem D + 1) ^ W.deriv_eq_zero_lem D ≤ A (3 + 1) (F (F B)) :=
    ArtinGaloisNs2270.core_arithmetic_le_lem_90 SchemesCurvesNs650 (ArtinGaloisNs2270.core_arithmetic_le_lem_90 (j := 2) SchemesCurvesNs650 (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl) (ArtinGaloisNs2270.tensorPower (j := 1) SchemesCurvesNs650 (ArtinGaloisNs2270.ad (j := 0) SchemesCurvesNs650 (ArtinGaloisNs2270.IsIdealAbsExistsPred e2) (ArtinGaloisNs2270.IsAbelianHeightsLePred24 SchemesCurvesNs650 (by decide))) (ArtinGaloisNs2270.IsIdealAbsExistsPred e1)))
      (ArtinGaloisNs2270.tensorPower (j := 2) SchemesCurvesNs650 (ArtinGaloisNs2270.ad (j := 1) SchemesCurvesNs650 (ArtinGaloisNs2270.IsIdealAbsExistsPred e1) (ArtinGaloisNs2270.IsAbelianHeightsLePred24 SchemesCurvesNs650 (by decide))) (ArtinGaloisNs2270.IsIdealAbsExistsPred e1))
  have Z := matrix_iff_lem_174 (card_iff_lem_18 D (D.core_arithmetic_eq_of_matrix_lem_476 M) w (Fin r) θ (F (F B)) _ (F (F (F (F (F B))))) {y | CoreArithmeticNs782 D (F (F (F (F B)))) y} (fun y h => h.1.1)
    (le_trans SchemesCurvesNs650 ((u _).trans h_lt_hyp_1872)) ((Fintype.card_fin r).le.trans (le_trans (by omega) (core_arithmetic_eq_lem_20322.trans ((u _).trans h_lt_hyp_1872))))
    ((polynomial_rings_le_lem_80 g core_arithmetic_le_lem_3474).trans h_lt_hyp_1872) le_rfl (fun i => core_arithmetic_iff_lem_556.2 (linear_recurrence_eq_lem_96 i)) (fun k n f => Q.dim (F B) (hB.le.trans (u _)) _ k n f L)
    (core_arithmetic_eq_lem_4396 D M w (Fin r) θ l.1 l.2.1 polynomial_rings_lt_lem_158 ⟨linear_recurrence_eq_lem_96, fun k f h => by
      obtain ⟨P, p, e⟩ := full k f h
      exact (hb p).imp fun C c y m => e y m ▸ c _⟩).2.1
    (fun y h => v _ (core_arithmetic_eq_lem_20322.trans ((u _).trans (u _))) y h) fun j hj f sf h => Q.core_arithmetic_eq_lem_9302 (F (F (F B))) (hB.le.trans (core_arithmetic_eq_lem_20322.trans (u _))) _ _
      (polynomial_rings_le_lem_80 g (ArtinGaloisNs2270.core_arithmetic_le_lem_90 SchemesCurvesNs650 (ArtinGaloisNs2270.IsIdealAbsExistsPred e2) (hj.trans core_arithmetic_le_lem_3474))) f (core_arithmetic_le_lem_1238 L ((u _).trans (u _))) sf h) ((polynomial_rings_le_lem_80 g le_rfl).trans (polynomial_rings_le_lem_860 g (j := 6) (k := 9) (by decide) B))
  rintro _ p _ p' e ⟨y, m, c, c0, rfl⟩
  obtain ⟨T, a, z⟩ := b.model.polynomial_rings_prop_of_mvpoly_poly_lem_412 y m
  obtain ⟨t, rfl⟩ := Finset.card_eq_one.1 (one T a)
  rw [Finset.prod_singleton] at z
  have n : p' t ≠ 0 := polynomial_rings_ne_zero_lem_310 (α := Fin r → ℂ) ((P.IsCoreArithmeticEqPred2 constantZero).trans (polynomial_rings_le_lem_860 g (j := 0) (k := 9) (by decide) B)) ((t, ()) : Fin r × Unit) _ _ _ _ e (mul_ne_zero c0 z)
  exact b.model.image p' (fun h => n (congrFun h t)) ⟨_, a, by rwa [Finset.prod_singleton]⟩
    (Z _ _ _ _ e fun j P q h => (OptimalSubvarieties.artin_galois_eq_zero_of_mvpoly_poly_lem_26 q _ _).trans (mul_eq_zero_of_right _ (h y m)))

theorem polynomial_rings_eq_lem_6178 (lv : PureShimura.F.CanonicalHeights) (ho : AbelianHeightsNs16.IsAnalyticContNormExistsPred) (nu : AbelianHeightsNs16.CoreArithmeticNs938) (cl : IsFinrankPrimeValExistsPred) (F : ℕ → ℕ) (g : PolynomialRingsNs712 F) : IsPolynomialRingsLePred40 F :=
  fun ld cn D D' α z M' R sd h_step_hyp_1342 l' sα sz mp M w w' r r' θ θ' Q l s bs bs' v v' => by
  obtain ⟨Γ, q, k, h_step_hyp_38224, q0, core_arithmetic_eq_lem_20068, G⟩ := ld D D' α z M' R sd h_step_hyp_1342 l' sα sz mp
  have C := cn D R Q R le_rfl M w r θ l (by omega) bs v
  obtain ⟨⟨𝒯, b, -⟩, polynomial_rings_lt_lem_158, linear_recurrence_eq_lem_96, -, full⟩ := bs
  obtain ⟨⟨h_step_hyp_59978, b', -⟩, -, h_ne_zero_hyp_328, -, -⟩ := bs'
  have MvpolyPolyCardStruct14 := polynomial_rings_prop_lem_952 (D := D) l.1 l.2.1
  have artin_galois_mem_lem_526 : Γ.relIndex (D.core_arithmetic_eq_of_matrix_lem_476 M) ≠ 0 := fun e => h_step_hyp_38224.2.1.ne' (Subgroup.relIndex_eq_zero_of_le_right MvpolyPolyCardStruct14.1 e)
  have m1 := (Subgroup.relIndex_le_of_le_right MvpolyPolyCardStruct14.1 h_step_hyp_38224.2.1.ne').trans h_step_hyp_38224.2.2
  have u := abs_eq_lem_1510 g
  have IsPolynomialRingsExistsPred342 := u R
  have wittMvpolyPolyDef_84 : R ≤ F (F (F R)) := IsPolynomialRingsExistsPred342.trans ((u _).trans (u _))
  have h_eq_hyp_2792 : F (F (F R)) ≤ F (F (F (F (F (F R))))) := (u _).trans ((u _).trans (u _))
  have h_le_hyp_15110 : R ≤ F^[9] R := polynomial_rings_le_lem_860 g (j := 0) (by decide) R
  have B : ContainsSpecialLinear (F R) := le_trans sd.1 IsPolynomialRingsExistsPred342
  have matrix_det_ne_zero_of_lin_indep_lem_4 : ∀ {a j}, a ≤ F R → a ≤ A j (F R) := ArtinGaloisNs2270.IsIdealAbsExistsPred
  have L : CoreArithmeticNs3740.ConvexMeasureCellNs8 D (Γ ⊓ D.core_arithmetic_eq_of_matrix_lem_476 M) (F (F R)) := ⟨inf_le_left.trans h_step_hyp_38224.1, Nat.pos_of_ne_zero (Subgroup.relIndex_inf_ne_zero h_step_hyp_38224.2.1.ne' MvpolyPolyCardStruct14.2.1.ne'),
    Subgroup.relIndex_inf_le.trans (polynomial_rings_le_lem_80 g (ArtinGaloisNs2270.core_arithmetic_le_lem_90 (j := 2) B (matrix_det_ne_zero_of_lin_indep_lem_4 h_step_hyp_38224.2.2) (MvpolyPolyCardStruct14.2.2.trans (ArtinGaloisNs2270.tensorPower (j := 1) B (matrix_det_ne_zero_of_lin_indep_lem_4 (l.2.2.trans IsPolynomialRingsExistsPred342))
      (ArtinGaloisNs2270.tensorPower (j := 0) B (matrix_det_ne_zero_of_lin_indep_lem_4 (sd.2.1.1.trans IsPolynomialRingsExistsPred342)) (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide)))))))⟩
  obtain ⟨d, hd, core_arithmetic_le_lem_3474⟩ : ∃ d, 1 + (k * w' * Γ.relIndex (D.core_arithmetic_eq_of_matrix_lem_476 M) + w * (Γ.relIndex (D.core_arithmetic_eq_of_matrix_lem_476 M) * q)) ≤ d ∧ d ≤ A (3 + 1) (F R) :=
    ⟨_, le_rfl, ArtinGaloisNs2270.ad B (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide)) (ArtinGaloisNs2270.ad (j := 2) B (ArtinGaloisNs2270.core_arithmetic_le_lem_90 (j := 1) B (ArtinGaloisNs2270.core_arithmetic_le_lem_90 (j := 0) B (matrix_det_ne_zero_of_lin_indep_lem_4 (by omega)) (matrix_det_ne_zero_of_lin_indep_lem_4 (by omega))) (matrix_det_ne_zero_of_lin_indep_lem_4 m1))
      (ArtinGaloisNs2270.core_arithmetic_le_lem_90 (j := 1) B (matrix_det_ne_zero_of_lin_indep_lem_4 (by omega)) (ArtinGaloisNs2270.core_arithmetic_le_lem_90 (j := 0) B (matrix_det_ne_zero_of_lin_indep_lem_4 m1) (matrix_det_ne_zero_of_lin_indep_lem_4 (by omega)))))⟩
  have rr : Fintype.card (Fin r × Fin r') ≤ F R := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact polynomial_rings_le_lem_80 g (ArtinGaloisNs2270.core_arithmetic_le_lem_90 (j := 0) sd.1 (ArtinGaloisNs2270.IsIdealAbsExistsPred (by omega)) (ArtinGaloisNs2270.IsIdealAbsExistsPred (by omega)))
  have Z := matrix_iff_lem_174 (cl _ (Fin r × Fin r') {y | CoreArithmeticNs782 D (F (F (F R))) y} (fun y i => θ y i.1 * θ' (submoduleMatrixMatrixDef_2 α *ᵥ y + z) i.2) d
    (F (F (F (F (F (F R)))))) (le_trans sd.1 (wittMvpolyPolyDef_84.trans h_eq_hyp_2792)) (rr.trans ((u _).trans ((u _).trans h_eq_hyp_2792))) ((polynomial_rings_le_lem_80 g core_arithmetic_le_lem_3474).trans ((u _).trans h_eq_hyp_2792))
    fun y h => (polynomial_rings_eq_lem_5428 (le_trans sd.1 (wittMvpolyPolyDef_84.trans ((u _).trans (u _)))) ((v _ wittMvpolyPolyDef_84 y h).mono (u _)) (v' _ (wittMvpolyPolyDef_84.trans (u _)) _
      ⟨⟨mp.mem y h.1.1, matrix_linear_eq_of_matrix_lem_1196 mp.lie mp.cen h.1.2⟩, core_arithmetic_le_lem_6262 (polynomial_rings_prop_of_matrix_lem_32 (le_trans sd.1 wittMvpolyPolyDef_84) (sd.2.1.1.trans wittMvpolyPolyDef_84) (core_arithmetic_le_of_matrix_lem_48 sα wittMvpolyPolyDef_84) h.2 (core_arithmetic_le_lem_6262 sz wittMvpolyPolyDef_84))
        (polynomial_rings_le_lem_80 g (j := 1 + (1 + 1)) (by rw [ArtinGaloisNs2270.core_arithmetic_le_lem_2860, ArtinGaloisNs2270.core_arithmetic_le_lem_2860]))⟩)).mono (polynomial_rings_le_lem_80 g le_rfl))
    ((polynomial_rings_le_lem_80 g le_rfl).trans (polynomial_rings_le_lem_860 g (j := 7) (k := 9) (by decide) R))
  have E := matrix_iff_lem_174 (polynomial_rings_exists_of_card_lem (le_trans sd.1 h_le_hyp_15110) (by rw [Fintype.card_fin, Fintype.card_fin]; omega)
    (rr.trans (polynomial_rings_le_lem_860 g (j := 1) (by decide) R)) C Z)
    ((polynomial_rings_le_lem_80 g ArtinGaloisNs2270.core_arithmetic_le_lem_2860.le).trans ((Function.iterate_succ_apply' F 9 R).ge.trans (polynomial_rings_le_lem_860 g (k := 99) (by decide) R)))
  rintro _ p _ ⟨p₁, p₂⟩ e ⟨y, m, c, c', c0, c1, rfl⟩
  obtain ⟨⟨x, hx, t, t0, rfl : p₁ = _⟩, n, h⟩ := E _ _ _ _ e ⟨⟨y, m, c, c0, rfl⟩,
    Function.ne_iff.1 (smul_ne_zero c1 (b'.model.ne _ (mp.mem y m))), fun j hj P hP h => by
      obtain ⟨G, -, g1, g2⟩ := G {y} (by simpa using m)
      have s := matrix_linear_mem_of_mvpoly_poly_lem_206 (S := submoduleDef_304 (Γ ⊓ D.core_arithmetic_eq_of_matrix_lem_476 M) (w * (j * q) + k * (w' * j))) (a := θ) (b := fun y => θ' (submoduleMatrixMatrixDef_2 α *ᵥ y + z))
        (g := fun x => G x ^ (w' * j)) (fun P₁ P₂ h₁ h₂ =>
          have a := polynomial_rings_eq_of_mvpoly_poly_lem_42 linear_recurrence_eq_lem_96 h₁ rfl
          have a' := core_arithmetic_iff_lem_556.1 (g2 (w' * j) _ (polynomial_rings_eq_of_mvpoly_poly_lem_42 h_ne_zero_hyp_328 h₂ (by ring)))
          ⟨mul_mem (s := AbelianHeightsNs16.finrankDef_12 D) a.1 a'.1, fun γ u y v => (congrArg₂ (· * ·) (a.2 γ u.2 y v) (a'.2 γ u.1 y v)).trans
            ((mul_mul_mul_comm _ _ _ _).trans (congrArg (· * _) (pow_add _ _ _).symm))⟩) (hP.pow q)
      have prop_fld_1064 := hj.trans core_arithmetic_le_lem_3474
      have := Q.core_arithmetic_eq_lem_9302 (F (F R)) (IsPolynomialRingsExistsPred342.trans (u _)) _ _ (polynomial_rings_le_lem_80 g (ArtinGaloisNs2270.ad (j := 6) B (ArtinGaloisNs2270.core_arithmetic_le_lem_90 (j := 5) B (matrix_det_ne_zero_of_lin_indep_lem_4 (by omega)) (ArtinGaloisNs2270.core_arithmetic_le_lem_90 B prop_fld_1064 (matrix_det_ne_zero_of_lin_indep_lem_4 (by omega))))
        (ArtinGaloisNs2270.core_arithmetic_le_lem_90 (j := 5) B (matrix_det_ne_zero_of_lin_indep_lem_4 (by omega)) (ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (matrix_det_ne_zero_of_lin_indep_lem_4 (by omega)) prop_fld_1064)))) _ L (core_arithmetic_iff_lem_556.2 s)
        (fun x a => by simp only [map_pow, h x a, zero_pow q0.ne', mul_zero]) y m
      rw [mul_eq_zero, map_pow, or_iff_right (pow_ne_zero _ (g1 y (Finset.mem_singleton_self y)))] at this
      exact (congrArg (eval · P) (funext fun i => mul_mul_mul_comm _ _ _ _)).trans
        ((OptimalSubvarieties.artin_galois_eq_zero_of_mvpoly_poly_lem_26 hP (c * c') _).trans (mul_eq_zero_of_right _ ((pow_eq_zero_iff q0.ne').1 this)))⟩
  obtain ⟨γ, hγ, s', s0, rfl⟩ := abs_le_of_sum_lem lv ho nu (t := fun y => θ' (submoduleMatrixMatrixDef_2 α *ᵥ y + z)) (k := k * w') artin_galois_mem_lem_526 polynomial_rings_lt_lem_158 q0
    (fun y m => b'.model.ne _ (mp.mem y m)) full (fun Ξ a => (G Ξ a).elim fun G h => ⟨fun y => G y ^ w', fun y m =>
      pow_ne_zero _ (h.2.1 y m), fun P p => core_arithmetic_iff_lem_556.1 (h.2.2 w' _ (polynomial_rings_eq_of_mvpoly_poly_lem_42 h_ne_zero_hyp_328 p (mul_comm _ _)))⟩) hx
    (smul_ne_zero t0 (b.model.ne x hx)) (u := p₂) (Function.ne_iff.2 n) fun P p a => h _ hd P p fun y m => a y m.1.1
  obtain ⟨ρ, IsCoreArithmeticExistsPred468, h_eq_hyp_9594⟩ := (b.sep x hx _ (AbelianHeightsNs16.polynomial_rings_mem_lem_578 lv hγ hx)).2 ⟨γ, hγ, rfl⟩
  exact ⟨_, AbelianHeightsNs16.polynomial_rings_mem_lem_578 lv hγ hx, _, s', mul_ne_zero t0 (inv_ne_zero IsCoreArithmeticExistsPred468), s0, by rw [h_eq_hyp_9594, mul_smul, inv_smul_smul₀ IsCoreArithmeticExistsPred468]⟩
end PureShimuraBounds.PolynomialRingsNs1402.PolynomialRingsNs688
