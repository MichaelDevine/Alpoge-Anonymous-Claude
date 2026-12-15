import Proofs.PolynomialRings.PolynomialRingsNs1260PolynomialRings654
import Proofs.PolynomialRings.PolynomialRingsNs1260CombinatoricsGraphLe

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1216.PolynomialRingsNs1260
open Matrix Complex PureShimura.PolynomialRingsNs280 PureShimura.H Filter Topology Metric
open MvPolynomial (eval)
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 CoreArithmeticNs908 IsMvpolyPolyNormEqZeroPred polynomial_rings_eq_lem_776 matrix_linear_eventually_lem_124 ConvexMeasureNs2124 PolynomialRingsNs10 mvpolyPolyMvpolyDef_446 convex_measure_eq_lem_4730 ConvexMeasureNs104 ArtinGaloisClosureNs IsMatrixLinearExistsPred384 CoreArithmeticNs1746 ConvexMeasureNs1758 IsConvexMeasureLePred100 CoreArithmeticNs586 combinatorics_graph_iff_lem_272 combinatorics_graph_iff_lem_448 complex_analytic_mem_lem_108 analytic_mem_lem_2 complex_analytic_le_lem_44 prime_dvd_of_exp_lem)
open MatrixLinearNs2372.MatrixLinearNs1428 (MatrixLinearNs4)
open PureShimura.ComplexAnalyticNs6 (CoreArithmeticNs1034 WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct IsAbsEqPred26 complexAnalyticDef_36 IsMultiplicativeSpectrumPoint complexAnalyticDef_90)
open PureShimuraBounds.ArtinGaloisNs2270 (IsMvpolyPolyCardExistsPred10)
variable {D : PolynomialRingsNs280} {c c₀ c₁ c₂ c₃ c₄ h_step_hyp_20200 C : ℕ}
open MatrixLinearNs2372.ComplexAnalyticNs108.G (core_arithmetic_prop_lem_3116 exp_exists_lem)
def polynomialRingsDef_260 (D : PolynomialRingsNs280) (c₁ c₂ : ℕ) := IsMvpolyPolyCardExistsPred10 fun h : IsLinIndepExistsPred20 ∧ IsPolynomialRingsIffPred => fin h.1 h.2 D c₁ c₂
def polynomialRingsDef_848 (D : PolynomialRingsNs280) (c₀ : ℕ) := IsMvpolyPolyCardExistsPred10 fun h : (IsComplexAnalyticExistsPred14 ∧ IsMvpolyPolyMemPred ∧ IsPolynomialRingsIffPred) ∧ IsLinIndepExistsPred20 ∧ ArtinGaloisNs992 ∧ IsPolynomialRingsEqPred1350 ∧ MatrixLinearNs1840 =>
  mvpoly_poly_eq_lem h.1.1 h.1.2.1 h.1.2.2 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 D c₀

theorem exp_le_lem_374 (artin_galois_le_of_submodule_sum_lem : PureShimuraBounds.H.coreArithmeticDef_2042 D c₃) (gp : PureShimuraBounds.H.artinGaloisDef_1152 D.n c₄) : polynomialRingsDef_260 D c₁ c₂ (c₁ * c₂ + c₁ * (c₃ + 1) + (c₄ + 1) + c₄) := by
  have hc := PureShimuraBounds.H.witt_subspace_eq_of_mvpoly_poly_lem (K := c₁ * c₂ + c₁ * (c₃ + 1)) (a := c₁ * c₂ + c₁ * (c₃ + 1)) (by push_cast; exact le_rfl) (c₄ + 1)
  generalize c₁ * c₂ + c₁ * (c₃ + 1) + (c₄ + 1) = c at hc ⊢
  refine fun G _ σ σ' A y o Y B K m ho e gen f f' hY hB hy s s' m1 log_sum_prod_exists_lem => ?_
  obtain rfl := funext ho
  subst e
  obtain ⟨b, -⟩ := artin_galois_le_of_submodule_sum_lem G σ σ' A y _ hB hy s s'
  obtain ⟨CoreArithmeticNs1070, n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := gp G _ A K ((Real.exp Y ^ c₁) ^ (c₃ + 1)) gen (core_arithmetic_eq_lem_8784 σ σ' f f' y) (hB.trans (matrix_linear_exists_lem_1464 hB _))
    fun k γ hw => combinatorics_graph_le_lem_406 (b k γ hw).1
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega)) _)
  refine ⟨m * CoreArithmeticNs1070, Nat.mul_pos m1 n1, ?_, fun l hl hd v v' h => ?_⟩
  · have hK : (0 : ℝ) ≤ K := K.cast_nonneg
    have hW : 2 ≤ Y + K := by linarith
    rw [Nat.cast_mul]
    refine (mul_le_mul log_sum_prod_exists_lem polynomial_rings_not_lem_24 (by positivity) (by positivity)).trans ?_
    simp only [← pow_mul, ← pow_add]
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 (le_trans ?_ ((hc _ hW).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right c c₄))))
    have h1 : ((K : ℝ) + 2) ^ c₄ ≤ (Y + K) ^ c₄ := pow_le_pow_left₀ (by positivity) (by linarith) _
    have h2 : 1 ≤ (Y + K) ^ c₄ := one_le_pow₀ (by linarith)
    push_cast
    rw [pow_succ, ← mul_assoc]
    refine mul_le_mul ?_ (by linarith) (by linarith) (by positivity)
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right (by positivity) h2) (mul_le_mul_of_nonneg_left h1 (by positivity))
  · exact (convexMeasureDef_106 l hl (fun k => hd (k.mul_left _)) ((AddMonoidHom.mulRight v - AddMonoidHom.mulLeft v').comp
      (Int.castRingHom (ZMod l)).mapMatrix.toAddMonoidHom)).elim (fun k => (hd ((h fun γ => sub_eq_zero.1 (k γ)).mul_right _)).elim)
      (core_arithmetic_prop_lem_3116 (fun _ k => sub_eq_zero.2 k) (by omega))
theorem artin_galois_prop_of_abs_lem_4 (lin_indep_exists_lem : IsMvpolyPolyMemPred) (matrix_linear_le_lem_506 : PureShimuraBounds.H.coreArithmeticDef_678 D c₁) (matrix_linear_eq_lem_13658 : PureShimuraBounds.H.coreArithmeticDef_508 D c₂) (fin : polynomialRingsDef_260 D ((c₁ + 1) * (c₁ + 1) * (c₁ + 1)) c₂ c₃)
    (en : PureShimuraBounds.H.coreArithmeticDef_1598 D c₄) (mvpolyPolySuppDef_90 : PureShimuraBounds.H.coreArithmeticDef_2390 D c₀ h_step_hyp_20200) : polynomialRingsDef_848 D c₀ (c₃ + (h_step_hyp_20200 + 1) * c₄) := by
  refine fun g R d e _ _ h S Γ A a Y P hb s hs U N v K ha hp hN matrix_linear_le_lem_2338 => ?_
  have G := P.tac_step_4 lin_indep_exists_lem
  have hY := P.two
  have ms := complex_analytic_mem_lem_110 (R := R) P.polynomial_rings_iff_lem_290.1 hs
  have core_arithmetic_le_lem_4224 : ¬ Core (core_arithmetic_le_lem_14 R Γ false) v (R.pt false s.2.1) := fun k => by
    obtain ⟨τ, hτ, U', N', h1, h2, h3, h4⟩ := mvpolyPolySuppDef_90 g R Γ _ A a Y G hb
    refine matrix_linear_le_lem_2338 (core_arithmetic_le_lem_6308 ?_ (en Γ _ _ A _ G.lin_indep_exists_lem G.gen (hY.trans (matrix_linear_exists_lem_1464 hY h_step_hyp_20200)) _ ms τ hτ U N v U' N' ha hp k h1 h2
      (h3.trans (pow_le_pow_right₀ (by linarith) h_step_hyp_20200.le_succ)) (h4 _ ms)))
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _)
  have e0 := exp_exists_lem hY
  have l1 := matrix_linear_exists_lem_1464 e0 c₁
  have sqrtNormIntegralDef := l1.trans (matrix_linear_exists_lem_1464 (e0.trans l1) c₁)
  have core_arithmetic_le_lem_1308 := sqrtNormIntegralDef.trans (matrix_linear_exists_lem_1464 (e0.trans sqrtNormIntegralDef) c₁)
  have m0 : ∀ j, R.pt j (a.β 0) ∈ D.X := (G.base.2.2.2 0 (mem_ball_self G.base.1.1)).2
  have sz := fun y m y' m' (q : Eqv D (Real.exp Y) y y') B (l : Real.exp Y ≤ B) =>
    ((((matrix_linear_le_lem_506 y m).2 y' m').2 _ q).2 B (e0.trans l) l)
  have up : ∀ {B : ℝ}, Real.exp Y ≤ B → B ^ c₁ ≤ B ^ (c₁ + 1) := fun l => pow_le_pow_right₀ (by linarith) c₁.le_succ
  have IsMvpolyPolyCardExistsPred10 := fun j (γ : D.core_arithmetic_eq_of_matrix_lem_476 3) q n => ((sz _ (m0 j) _ (polynomial_rings_mem_lem_578 γ (m0 j)) q _ sqrtNormIntegralDef n).2 _ γ.2 rfl).imp (combinatorics_graph_le_lem_406 · (up sqrtNormIntegralDef))
    (combinatorics_graph_le_lem_406 · (up sqrtNormIntegralDef))
  have s0 : PolynomialRingsNs1658 (core_arithmetic_le_lem_14 R Γ false) A _ := fun γ m => IsMvpolyPolyCardExistsPred10 false _ (P.eq γ m false) (hb.trans sqrtNormIntegralDef)
  obtain ⟨r1, r2⟩ := matrix_linear_eq_lem_13658 Γ _ _ A _ G.lin_indep_exists_lem G.gen (e0.trans core_arithmetic_le_lem_1308) _ ms U N v (L.abelian_heights_eq_lem_404 ha.1) hp (hN.trans core_arithmetic_le_lem_1308) s0
  have w : (Y + K) ^ c₃ ≤ (Y + K) ^ (c₃ + (h_step_hyp_20200 + 1) * c₄) :=
    pow_le_pow_right₀ (by linarith [K.cast_nonneg (α := ℝ)]) (Nat.le_add_right _ _)
  refine ⟨fun b coreArithmeticDef_2492 q ne => ?_, fun T q ne => ?_⟩
  · have s1 : PolynomialRingsNs1658 (core_arithmetic_le_lem_14 R Γ true) A _ := fun γ m => IsMvpolyPolyCardExistsPred10 true _ (P.eq γ m true) ((sz _ (coreArithmeticDef_2492.2 true) _ (m0 true) (matrix_linear_le_lem_556 (q true)) _ l1
      ((sz _ (m0 false) _ (coreArithmeticDef_2492.2 true) (q false) _ le_rfl hb).1.trans (up le_rfl))).1.trans (up l1))
    obtain ⟨m, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := (r1 s1 ⟨b, coreArithmeticDef_2492⟩ ne).resolve_left core_arithmetic_le_lem_4224
    exact MatrixLinearNs2764.mono w (fun l k v' => core_arithmetic_prop_lem_3116 (fun _ x => x) (Nat.le_add_right _ _) (k _ v' (linear_recurrence_eq_lem_320 l v')))
      (fin Γ _ _ A 1 (fun γ => (R.ρ true γ * (R.ρ false γ)⁻¹).1.1) Y _ K m (fun γ => by rw [mul_one]; rfl)
        (by rw [pow_mul, pow_mul]) G.gen (G.lin_indep_exists_lem.four true) (G.lin_indep_exists_lem.four false) hY (e0.trans core_arithmetic_le_lem_1308) (fun i j => le_trans (by
          rw [one_apply]; split_ifs <;> simp) (e0.trans core_arithmetic_le_lem_1308)) s1 s0 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500)
  · have matrixLinearDef_164 := (IsMvpolyPolyCardExistsPred10 false _ q (hb.trans sqrtNormIntegralDef)).1
    obtain ⟨m, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := (r2 T matrixLinearDef_164 ne).resolve_left core_arithmetic_le_lem_4224
    exact MatrixLinearNs2764.mono w (fun l k => core_arithmetic_prop_lem_3116 (fun _ x => x) (Nat.le_add_right _ _) (k _ _ (linear_recurrence_eq_lem_320 l)))
      (fin Γ _ _ A _ (fun γ => (R.ρ false (γ * T * γ⁻¹)).1.1) Y _ K m (fun γ => by rw [map_mul, map_mul, Subgroup.coe_inv Γ γ, map_inv]; rfl)
        (by rw [pow_mul, pow_mul]) G.gen (G.lin_indep_exists_lem.four false) (G.lin_indep_exists_lem.four false) hY (e0.trans core_arithmetic_le_lem_1308) matrixLinearDef_164 s0 s0 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500)
theorem matrix_linear_eq_lem_13524 {c1 c2 : ℕ} (h1 : polynomialRingsDef_114 D c₀ c1) (h2 : polynomialRingsDef_848 D c₀ c2) (d : Type) [Fintype d] :
    PureShimuraBounds.H.coreArithmeticDef_2524 D c₀ d ((c1 + 2) * c2 + 2) := by
  obtain ⟨_, matrix_linear_iff_of_submodule_lem_24⟩ := Ab.matrix_linear_iff_of_submodule_lem_24 L.card_abs_eq_lem_4 D
  refine fun g R e _ X h S Γ hX a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 polynomial_rings_exists_lem_148 a7 => ?_
  obtain ⟨r, y, n, β, convex_measure_exists_lem_240, T, A, a, hP, hG, hXY, ⟨α, hα⟩, hE⟩ := h1 g R d e X h S Γ hX a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 polynomial_rings_exists_lem_148 a7
  refine ⟨r, y, n, β, convex_measure_exists_lem_240, T, hP, fun s hs U N v K κ mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 => or_iff_not_imp_left.2 fun polynomial_rings_eq_of_mvpoly_poly_lem_560 => ?_⟩
  have hX1 : 1 ≤ X := by linarith
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have val_fld_3716 : 1 ≤ X + K := by linarith
  have hW : X ^ c1 + K ≤ (X + K) ^ (c1 + 2) := by
    have e1 : X ^ c1 ≤ (X + K) ^ (c1 + 1) :=
      (pow_le_pow_left₀ (by linarith) (by linarith) _).trans (pow_le_pow_right₀ val_fld_3716 (Nat.le_succ _))
    have e2 : X + K ≤ (X + K) ^ (c1 + 1) := le_self_pow₀ val_fld_3716 (Nat.succ_ne_zero _)
    rw [pow_succ _ (c1 + 1)]
    nlinarith
  have cc : c2 ≤ (c1 + 2) * c2 + 2 := by nlinarith
  have H := fun i => h2 g _ _ e _ S Γ A a _ (hG.matrix_linear_eq_lem_120 fun j => cond j (α * (κ i)⁻¹) α) hα s hs _ N _ K (matrix_linear_iff_lem_200 α mvpoly_poly_eq_lem_1986)
    ((matrix_linear_iff_of_submodule_lem_24 U _ N v (L.abelian_heights_eq_lem_404 mvpoly_poly_eq_lem_1986.1) polynomial_rings_eq_lem_4406).2.2 _ α.2) (polynomial_rings_eq_lem_3516.trans (Real.exp_le_exp.2 hXY)) fun k => polynomial_rings_eq_of_mvpoly_poly_lem_560 (core_arithmetic_le_lem_6308 (by
      rw [← pow_mul]; exact pow_le_pow_right₀ hX1 (by nlinarith)) (matrix_linear_eq_lem_4446 α.1 (R.pt false s.2.1) ▸ complex_analytic_eq_lem_882 α⁻¹ k))
  have artin_galois_le_lem_2990 : ∀ i z, arithmeticAction (α * (κ i)⁻¹).1 (arithmeticAction (κ i).1 z) = arithmeticAction α.1 z := fun i z => (core_arithmetic_eq_lem_24950 _ _ _).trans (congrArg _ (matrix_linear_eq_lem_4446 _ z))
  have p0 : 0 ≤ (X ^ c1 + K) ^ c2 := by positivity
  have A1 : ∀ i, MatrixLinearNs2764 ((X ^ c1 + K) ^ c2) fun l => (∃ b, MatrixLinearNs2860 D (fun u => R.pt false (β i u).1) b ∧
      MatrixLinearNs2860 D (fun u => R.pt true (β i u).1) (arithmeticAction (κ i).1 b)) → R.pt true s.2.1 ≠ arithmeticAction (κ i).1 (R.pt false s.2.1) →
      ∀ v', ArtinGaloisClosureNs K ((c1 + 2) * c2 + 2) fun γ : Γ => lam R l (matrix_linear_exists_lem_470 l v) v' (κ i) (T i) γ true := fun i => by
    refine MatrixLinearNs2764.core_arithmetic_eq_lem_240 p0 fun ⟨b, l1, sqrtNormIntegralDef⟩ => MatrixLinearNs2764.core_arithmetic_eq_lem_240 p0 fun ne => MatrixLinearNs2764.mono le_rfl (fun l k v' => ?_)
      ((H i).1 (arithmeticAction α.1 b) ?_ ?_ fun z => ne ?_)
    · refine core_arithmetic_prop_lem_3116 (fun γ q => ?_) cc (k (matrix_linear_exists_lem_470 l (α * (κ i)⁻¹).1.1 * v' * matrix_linear_exists_lem_470 l (α * (κ i)⁻¹).1⁻¹.1))
      have := polynomial_rings_eq_of_zmod_lem l α (α * (κ i)⁻¹) (R.ρ true γ * κ i * (R.ρ false γ)⁻¹) q
      rw [show α * (κ i)⁻¹ * (R.ρ true γ * κ i * (R.ρ false γ)⁻¹) * α⁻¹ = α * (κ i)⁻¹ * R.ρ true γ * (α * (κ i)⁻¹)⁻¹ *
        (α * R.ρ false γ * α⁻¹)⁻¹ by group] at this
      exact this
    · have matrix_linear_le_lem_368 : ∀ γ : D.core_arithmetic_eq_of_matrix_lem_476 3, Continuous (arithmeticAction γ.1) := fun γ => (L.artinGaloisDef_1108 ℝ γ.1).mulVecLin.continuous_of_finiteDimensional
      refine ⟨mem_closure_of_tendsto (b := atTop) (f := fun (t : ℝ) j => arithmeticAction (cond j (α * (κ i)⁻¹) α).1 (R.pt j (β i (t * I)).1))
        (tendsto_pi_nhds.2 fun j => ?_) ((eventually_gt_atTop (0 : ℝ)).mono fun t ht =>
        ⟨_, (hP.matrix_linear_le_of_matrix_lem_2 i).2 (t * I) (by simpa [MatrixLinearNs4] using ht), rfl⟩), fun _ => polynomial_rings_mem_lem_578 α l1.1⟩
      cases j
      · exact ((matrix_linear_le_lem_368 α).tendsto _).comp l1.2
      · have := ((matrix_linear_le_lem_368 (α * (κ i)⁻¹)).tendsto _).comp sqrtNormIntegralDef.2
        rw [artin_galois_le_lem_2990] at this
        exact this
    · rintro (_ | _)
      · exact complex_analytic_eq_lem_864 α ((hE i false).2 b l1)
      · have := complex_analytic_eq_lem_864 (α * (κ i)⁻¹) ((hE i true).2 _ sqrtNormIntegralDef)
        rw [artin_galois_le_lem_2990] at this
        exact this
    · exact (matrix_linear_eq_lem_4446 (α * (κ i)⁻¹).1 _).symm.trans ((congrArg _ (Eq.trans z (artin_galois_le_lem_2990 i _).symm)).trans (matrix_linear_eq_lem_4446 _ _))
  have A2 : ∀ i, MatrixLinearNs2764 ((X ^ c1 + K) ^ c2) fun l => R.ρ false (T i) ≠ 1 →
      ∀ v', ArtinGaloisClosureNs K ((c1 + 2) * c2 + 2) fun γ : Γ => lam R l (matrix_linear_exists_lem_470 l v) v' (κ i) (T i) γ false := fun i => by
    refine MatrixLinearNs2764.core_arithmetic_eq_lem_240 p0 fun ne => MatrixLinearNs2764.mono le_rfl (fun l k _ => core_arithmetic_prop_lem_3116 (fun γ q => ?_) cc k) ((H i).2 (T i)
      ((congrArg (Eqv D _ _) (complex_analytic_eq_lem_398 α _ _)).mpr (complex_analytic_eq_lem_864 α (hE i false).1)) fun z => ne ((MulAut.conj α).map_eq_one_iff.1 z))
    have := polynomial_rings_eq_of_zmod_lem l α α (R.ρ false (γ * T i * γ⁻¹)) q
    rw [← matrix_eq_lem_990 l α.1.1, ← matrix_eq_lem_990 l (α.1.1 * v)] at this
    exact this
  refine MatrixLinearNs2764.mono ?_ (fun l k i v' => ⟨fun x z => (k i).1 x z v', fun x => (k i).2 x v'⟩) (prime_dvd_of_exp_lem _ _ A1 A2)
  have := hP.card
  calc (n : ℝ) * (2 * (X ^ c1 + K) ^ c2) ≤ (X + K) * ((X + K) * ((X + K) ^ (c1 + 2)) ^ c2) := by gcongr <;> linarith
    _ = _ := by rw [← pow_mul]; ring
theorem core_arithmetic_prop_lem_1042 : PureShimuraBounds.H.IsPolynomialRingsEqPred1378 := fun core_arithmetic_eq_lem_7086 bp two ind lin_indep_exists_lem g1 D R c₀ d _ z convexMeasureDef_642 => by
  have abs_lt_lem_418 := z.matrix_linear_mem_of_mvpoly_poly_lem_134
  obtain ⟨⟨_, l1, eq⟩, ⟨_, sqrtNormIntegralDef, artin_galois_le_of_submodule_sum_lem⟩, ⟨_, core_arithmetic_le_lem_1308, gp⟩, ⟨_, core_arithmetic_le_lem_2090, matrix_linear_eq_lem_13658⟩, ⟨_, core_arithmetic_le_lem_6338, en⟩, ⟨_, core_arithmetic_le_lem_4034, ch⟩, _, core_arithmetic_le_lem_1406, mvpolyPolySuppDef_90⟩ := g1 D R c₀ z convexMeasureDef_642
  obtain ⟨_, h_dvd_hyp_108, bp⟩ := PureShimuraBounds.H.abelianHeightsDef_230 (bp R abs_lt_lem_418)
  obtain ⟨_, val_fld_3436, two⟩ := PureShimuraBounds.H.abelianHeightsDef_230 (two R abs_lt_lem_418)
  obtain ⟨_, val_fld_3346, us⟩ := z.us
  refine ⟨_, ?_, matrix_linear_eq_lem_13524 (complex_analytic_eq_lem_924 core_arithmetic_eq_lem_7086 ind bp (polynomial_rings_eq_lem_854 two) ch (polynomial_rings_eq_lem_254 us) (polynomial_rings_eq_lem_4034 us) (polynomial_rings_le_lem_1454 _ _ _))
    (artin_galois_prop_of_abs_lem_4 lin_indep_exists_lem eq matrix_linear_eq_lem_13658 (exp_le_lem_374 artin_galois_le_of_submodule_sum_lem gp) en mvpolyPolySuppDef_90) d⟩
  clear eq artin_galois_le_of_submodule_sum_lem gp matrix_linear_eq_lem_13658 en ch mvpolyPolySuppDef_90 bp two us
  repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418
end PureShimura.MatrixLinearNs1216.PolynomialRingsNs1260
