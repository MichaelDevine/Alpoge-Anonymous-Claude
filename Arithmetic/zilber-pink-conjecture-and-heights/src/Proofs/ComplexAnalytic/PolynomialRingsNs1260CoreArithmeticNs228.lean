import Proofs.ComplexAnalytic.PolynomialRingsNs1260MatrixEq36
import Proofs.MatrixLinear.PureShimuraCoreArithmeticEq
import Proofs.ComplexAnalytic.ComplexAnalyticNs108ComplexAnalyticLePart2

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1216.PolynomialRingsNs1260
open Matrix Complex PureShimura.PolynomialRingsNs280 PureShimura.H Filter Topology Metric
open MvPolynomial (eval)
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 CoreArithmeticNs908 IsMvpolyPolyNormEqZeroPred polynomial_rings_eq_lem_776 matrix_linear_eventually_lem_124 ConvexMeasureNs2124 PolynomialRingsNs10 mvpolyPolyMvpolyDef_446 convex_measure_eq_lem_4730 ConvexMeasureNs104 ArtinGaloisClosureNs IsMatrixLinearExistsPred384 CoreArithmeticNs1746 analytic_mem_lem_2 complex_analytic_le_lem_44)
open MatrixLinearNs2372.MatrixLinearNs1428 (MatrixLinearNs4)
open PureShimura.ComplexAnalyticNs6 (CoreArithmeticNs1034 WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct IsAbsEqPred26 complexAnalyticDef_36 IsMultiplicativeSpectrumPoint complexAnalyticDef_90)
variable {D : PolynomialRingsNs280} {g : CoreArithmeticNs1034} {d e : Type} [Fintype d] [Fintype e]

structure CoreArithmeticNs228 (c₀ : ℕ) (R : CoreArithmeticInjNs2 D g) (h : MvPolynomial d ℂ) (S : Set (WittSubspaceNs134 g d e)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) (A : Set Γ) (a : MatrixLinearNs2678 g)
    (Y : ℝ) : Prop where
  two : 2 ≤ Y
  polynomial_rings_iff_lem_290 : AnalyticMvpolyPolyStruct h S Γ ∧ IsConnected S
  four : ∀ γ ∈ Γ, ∀ j, MatrixLinearNs774 4 (R.ρ j γ).1.1 1
  gen : Submonoid.closure A = ⊤
  base : a.IsAnalyticLtPred ∧ a.c = 0 ∧ Real.exp (-Y) ≤ a.R ∧ ∀ t ∈ ball (0 : ℂ) a.R, ∃ p ∈ S, p.2.1 = a.β t
  ch : ∃ k : ℕ, (k : ℝ) ≤ Y ∧ ∀ γ ∈ A, CoreArithmeticNs908 MatrixLinearNs42 k a (a.matrix_linear_eq_lem_120 γ.1)
  eq : ∀ γ ∈ A, ∀ j, Eqv D (Real.exp Y) (R.pt j (a.β 0)) (arithmeticAction (R.ρ j γ).1 (R.pt j (a.β 0)))
  norm_le_lem_740 : ∀ m Q : ℕ, 0 < Q → m ≤ Q → (m : ℝ) / Q < a.R → ∃ N, D.CoreArithmeticNs2664 (R.pt false (a.β (m / Q))) N ∧ (N : ℝ) ≤ (Y + Real.log Q) ^ c₀

theorem complex_analytic_eq_lem_398 (α γ : D.core_arithmetic_eq_of_matrix_lem_476 3) (y : IsPolynomialRingsEqPred490 D.n ℝ) : arithmeticAction (α * γ * α⁻¹).1 (arithmeticAction α.1 y) = arithmeticAction α.1 (arithmeticAction γ.1 y) := by
  rw [Subgroup.coe_mul, Subgroup.coe_mul, core_arithmetic_eq_lem_24950, core_arithmetic_eq_lem_24950, Subgroup.coe_inv, matrix_linear_eq_lem_4446]
theorem polynomial_rings_eq_lem_90 (γ : D.core_arithmetic_eq_of_matrix_lem_476 3) : IsMatrixLinearEqPred634 D.L D.y₀ γ.1 := (((L.card_abs_eq_lem_4 D 3).1 γ.1).1 γ.2).1

def combinatorics_graph_prop_lem_1518 (α : Bool → D.core_arithmetic_eq_of_matrix_lem_476 3) (R : CoreArithmeticInjNs2 D g) : CoreArithmeticInjNs2 D g where
  pt j v := arithmeticAction (α j).1 (R.pt j v)
  ρ j := (MulAut.conj (α j)).toMonoidHom.comp (R.ρ j)
  mem j v h := ⟨polynomial_rings_mem_lem_578 _ (R.mem j v h).1, fun γ => by rw [(R.mem j v h).2]; exact (complex_analytic_eq_lem_398 _ _ _).symm⟩
  matrix_linear_eq_lem_6810 j := by
    obtain ⟨c⟩ := norm_exists_lem_134 D
    obtain ⟨F, -, hF⟩ := ComplexAnalyticNs6.MatrixLinearNs984.left c
    refine AnalyticOnNhd.congr g.op (fun v h => (ComplexAnalyticNs6.ComplexAnalyticNs144.matrix_linear_prop_of_mvpoly_poly_lem_16 c.B.mulVecLin _).comp ((c.artin_galois_prop_lem_1672 _ (polynomial_rings_eq_lem_90 (α j)) _
      (c.bij.2 _ (R.mem j v h).1).1).comp_of_eq ((ComplexAnalyticNs6.ComplexAnalyticNs144.matrix_linear_prop_of_mvpoly_poly_lem_16 F _).comp (R.matrix_linear_eq_lem_6810 j v h)) (hF _ (R.mem j v h).1))) fun v h => ?_
    simp only [Function.comp_apply, hF _ (R.mem j v h).1, (c.bij.2 _ (R.mem j v h).1).2.1]
    exact (c.bij.2 _ (polynomial_rings_mem_lem_578 _ (R.mem j v h).1)).2.2

theorem matrix_eq_lem_2266 {n : ℕ} {x : CoreArithmeticNs1920 n ℤ} : MatrixLinearNs774 4 x 1 ↔ ∃ z : CoreArithmeticNs1920 n ℤ, x = 1 + 4 • z := by
  refine ⟨fun h => ?_, fun ⟨z, e⟩ i j => ⟨z i j, by rw [e, add_sub_cancel_left]; simp⟩⟩
  choose z hz using h
  exact ⟨of z, eq_add_of_sub_eq' (Matrix.ext fun a b => by rw [hz]; simp)⟩

variable {U : MatrixLinearNs1520 D.n} {y : IsPolynomialRingsEqPred490 D.n ℝ} {Y : ℝ}
theorem complex_analytic_eq_lem_634 (γ : D.core_arithmetic_eq_of_matrix_lem_476 3) (h : D.ArtinGaloisNs1668 U y) : D.ArtinGaloisNs1668 (U.map (submoduleDef_162 γ.1).mulVecLin) (arithmeticAction γ.1 y) ∧
    D.submoduleDef_14 (arithmeticAction γ.1 y) = (D.submoduleDef_14 y).map (submoduleDef_162 γ.1).mulVecLin ∧ (D.CoreArithmeticNs236 U y → D.CoreArithmeticNs236 (U.map (submoduleDef_162 γ.1).mulVecLin) (arithmeticAction γ.1 y)) := by
  have := L.matrix_linear_eq_lem_10740 D D _ U y ((L.card_abs_eq_lem_4 D 3).2 _ (polynomial_rings_eq_lem_90 γ)) h
  rw [WittSubspaceNs26.matrix_linear_eq_lem_8040] at this
  exact ⟨this.1, this.2.2.2⟩
theorem matrix_linear_iff_lem_200 (γ : D.core_arithmetic_eq_of_matrix_lem_476 3) (h : IsComplexAnalyticMemPred8 D U y) : IsComplexAnalyticMemPred8 D (U.map (submoduleDef_162 γ.1).mulVecLin) (arithmeticAction γ.1 y) := by
  obtain ⟨a, b, -⟩ := complex_analytic_eq_lem_634 γ (L.abelian_heights_eq_lem_404 h.1)
  refine ⟨⟨a.1, a.2.1, WittSubspaceNs26.matrix_linear_mem_lem_124 h.1.2.2⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
  exact b ▸ ⟨_, h.2 x hx x' hx', L.MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 (L.matrix_linear_eq_lem_11240 (polynomial_rings_eq_lem_90 γ)) x x'⟩
theorem complex_analytic_eq_lem_882 (γ : D.core_arithmetic_eq_of_matrix_lem_476 3) : ConvexMeasurePermNs D y Y → ConvexMeasurePermNs D (arithmeticAction γ.1 y) Y := fun ⟨U, X, h1, h2, h3, h4, h5⟩ =>
  let ⟨_, b, c⟩ := complex_analytic_eq_lem_634 γ h2.1
  ⟨_, X, fun e => h1 ((Submodule.eq_bot_iff _).2 fun x hx => by
    have := congrArg (L.artinGaloisDef_1108 ℚ γ.1⁻¹ *ᵥ ·) (show L.artinGaloisDef_1108 ℚ γ.1 *ᵥ x = 0 from (Submodule.eq_bot_iff _).1 e _ ⟨x, hx, rfl⟩)
    simpa only [mulVec_mulVec, (L.matrix_linear_eq_lem_8980 γ.1).2, one_mulVec, mulVec_zero] using this), c h2, b ▸ Submodule.map_mono h3,
    WittSubspaceNs26.matrix_linear_eq_lem_7278 (polynomial_rings_eq_lem_90 γ) h4, h5⟩

variable {c₀ : ℕ} {R : CoreArithmeticInjNs2 D g} {h : MvPolynomial d ℂ} {S : Set (WittSubspaceNs134 g d e)} {Γ : Subgroup (IsMultiplicativeSpectrumPoint g)} {A : Set Γ} {a : MatrixLinearNs2678 g}
theorem CoreArithmeticNs228.matrix_linear_eq_lem_120 (P : CoreArithmeticNs228 c₀ R h S Γ A a Y) (α : Bool → D.core_arithmetic_eq_of_matrix_lem_476 3) : CoreArithmeticNs228 c₀ (combinatorics_graph_prop_lem_1518 α R) h S Γ A a Y :=
  ⟨P.two, P.polynomial_rings_iff_lem_290, fun γ m j => (matrix_eq_lem_2266.1 (P.four γ m j)).elim fun z e => matrix_eq_lem_2266.2 ⟨(α j).1.1 * z * (α j).1⁻¹.1,
      (congrArg ((α j).1.1 * · * (α j).1⁻¹.1) e).trans (by
        simp only [mul_add, add_mul, mul_one, Units.mul_inv, mul_smul_comm, smul_mul_assoc])⟩,
    P.gen, P.base, P.ch, fun γ m j => (congrArg (Eqv D _ _) (complex_analytic_eq_lem_398 _ _ _)).mpr (complex_analytic_eq_lem_864 (α j) (P.eq γ m j)),
    fun m Q a1 a2 a3 => (P.norm_le_lem_740 m Q a1 a2 a3).imp fun _ ⟨⟨_, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩, polynomial_rings_exists_lem_690⟩ =>
      ⟨⟨_, (matrix_linear_iff_lem_200 (α false) ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩).1, (matrix_linear_iff_lem_200 (α false) ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩).2, WittSubspaceNs26.matrix_linear_eq_lem_7278 (polynomial_rings_eq_lem_90 _) polynomial_rings_eq_lem_3516⟩, polynomial_rings_exists_lem_690⟩⟩
theorem complex_analytic_mem_lem_110 (c : AnalyticMvpolyPolyStruct h S Γ) {p : WittSubspaceNs134 g d e} (m : p ∈ S) : (R.pt · p.2.1) ∈ complexAnalyticDef_130 R S :=
  ⟨subset_closure ⟨p, m, rfl⟩, fun j => (R.mem j _ (complex_analytic_prop_of_mvpoly_poly_lem c p m)).1⟩
theorem CoreArithmeticNs228.tac_step_4 (P : CoreArithmeticNs228 c₀ R h S Γ A a Y) (lin_indep_exists_lem : IsMvpolyPolyMemPred) : ArtinGaloisNs636 c₀ R Γ (complexAnalyticDef_130 R S) A a Y :=
  ⟨P.two, lin_indep_exists_lem D g R d e h S Γ P.polynomial_rings_iff_lem_290.1 P.polynomial_rings_iff_lem_290.2 P.four, P.gen, ⟨P.base.1, P.base.2.1, P.base.2.2.1, fun t m =>
    let ⟨_, a, b⟩ := P.base.2.2.2 t m; b ▸ complex_analytic_mem_lem_110 P.polynomial_rings_iff_lem_290.1 a⟩, P.ch, P.norm_le_lem_740⟩

theorem sum_ne_zero_of_abs_lem (c : AnalyticMvpolyPolyStruct h S Γ) {b : d → ℂ} (hb : eval b h ≠ 0) : ∃ ε > 0, ∀ w ∈ ball b ε, ∀ q, (w, q) ∈ S →
    ∃ (q' : TensorLiouvilleUltraNs g e) (a : MatrixLinearNs2678 g), (b, q') ∈ S ∧ a.IsAnalyticLtPred ∧ a.β a.c = q'.1 ∧ ∃ t ∈ closedBall a.c (a.R / 2), a.β t = q.1 := by
  obtain ⟨r, hr, h1⟩ := analytic_mem_of_mvpoly_poly_lem_2 c (complex_analytic_prop_of_mvpoly_poly_lem c) hb
  refine ⟨r / 2, by positivity, fun w hw q hq => ?_⟩
  obtain ⟨σ, han, core_arithmetic_prop_lem_2620, e0⟩ := h1 _ hq (ball_subset_ball (by linarith) hw)
  have hl : ∀ t ∈ ball (0 : ℂ) 2, b + t • (w - b) ∈ ball b r := by
    intro t ht
    have a1 : ‖t‖ < 2 := by simpa using ht
    have a2 : ‖w - b‖ < r / 2 := by simpa [dist_eq_norm] using hw
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    nlinarith [norm_nonneg t, norm_nonneg (w - b)]
  exact ⟨σ b, ⟨0, 2, fun t => (σ (b + t • (w - b))).1⟩, core_arithmetic_prop_lem_2620 b (mem_ball_self hr), ⟨two_pos, analytic_eq_lem_42 (han.comp
    (analyticOnNhd_const.add (analyticOnNhd_id.smul analyticOnNhd_const)) hl), fun t ht => complex_analytic_prop_of_mvpoly_poly_lem c _ (core_arithmetic_prop_lem_2620 _ (hl t ht))⟩,
    by simp, 1, by simp, by simpa using congrArg Prod.fst e0⟩

theorem exp_le_lem_636 {x V : ℝ} {n : ℕ} (x0 : 0 ≤ x) (h : n * x ≤ V) : (x + 1) ^ n ≤ Real.exp V :=
  (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) n).trans (by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 h)

def IsMvpolyPolyExistsPred34 : Prop := ∀ (D : PolynomialRingsNs280) (c₀ : ℕ), ∃ c : ℕ, ∀ (g : CoreArithmeticNs1034) (R : CoreArithmeticInjNs2 D g) (d e : Type) [Fintype d] [Fintype e] (X : ℝ)
  (h : MvPolynomial (Option d) ℤ) (S : Set (WittSubspaceNs134 g (Option d) e)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)), 2 ≤ X → PolynomialRingsNs10 X h →
  MvPolynomial.X none ∣ h → AnalyticMvpolyPolyStruct (mvpolyPolyMvpolyDef_446 h) S Γ → IsConnected S → (∀ γ ∈ Γ, ∀ j, MatrixLinearNs774 4 (R.ρ j γ).1.1 1) → IsCardExistsPred20 X S Γ →
  IsMvpolyPolyExpExistsPred16 R c₀ X S → ∃ r y n β convex_measure_exists_lem_240 T A a, MvpolyPolyStruct194 R (mvpolyPolyMvpolyDef_446 h) S Γ X r y n β convex_measure_exists_lem_240 T ∧ CoreArithmeticNs228 c₀ R (mvpolyPolyMvpolyDef_446 h) S Γ A a (X ^ c) ∧ X ≤ X ^ c ∧
    (∃ α : D.core_arithmetic_eq_of_matrix_lem_476 3, ‖arithmeticAction α.1 (R.pt false (a.β 0))‖ ≤ Real.exp (X ^ c)) ∧
    ∀ i j, Eqv D (Real.exp (X ^ c)) (R.pt j (a.β 0)) (arithmeticAction (R.ρ j (T i)).1 (R.pt j (a.β 0))) ∧
      ∀ b, MatrixLinearNs2860 D (fun u => R.pt j (β i u).1) b → Eqv D (Real.exp (X ^ c)) (R.pt j (a.β 0)) b

theorem complex_analytic_eq_lem_560 (core_arithmetic_eq_lem_7086 : ComplexAnalyticNs6.MatrixZmodStruct) (bp : MatrixLinearNs2372.ComplexAnalyticNs108.MatrixLinearNs1156) (ind : MatrixLinearNs2372.ComplexAnalyticNs108.ComplexAnalyticStruct) (us : complexAnalyticDef_104) (complex_analytic_mem_lem_94 : IsMvpolyPolyExpExistsPred14) (matrix_linear_le_of_matrix_lem_2 : IsMvpolyPolyExistsPred142) (prod_eq_lem_506 : IsAnalyticExistsPred10) (ch : PolynomialRingsMapsNs) : IsMvpolyPolyExistsPred34 := by
  classical
  intro D c₀
  obtain ⟨c₁, bp⟩ := bp
  obtain ⟨C, short⟩ := complex_analytic_mem_lem_94
  obtain ⟨c₂, ch⟩ := ch D
  obtain ⟨c₃, hf⟩ := det_eq_lem_278 us D
  obtain ⟨c₄, prod_eq_lem_506⟩ := prod_eq_lem_506 D
  obtain ⟨c, hc⟩ := complex_analytic_le_lem_44 c₁ (c₂ * (C + 1) + c₃ + 2 * c₄ + C) c₀
  refine ⟨c, fun g R d e _ _ X h S Γ hX log_height_finrank_log_le_lem_8 hz hS hcon h4 hO hA => ?_⟩
  have hH := complex_analytic_prop_of_mvpoly_poly_lem hS
  obtain ⟨n1, polynomial_rings_not_lem_24⟩ := hc X hX
  obtain ⟨r, ε, a, o, Δ, hr, hε, coeff_ne_zero_of_val_lem, hD, ho, hfin, hnon, hcard, hsep, log_height_finrank_le_lem_62⟩ :=
    bp d h X hX log_height_finrank_log_le_lem_8 (fun h0 => hS.ne (by rw [h0]; exact map_zero _)) hz
  have hb := coeff_ne_zero_of_val_lem a (mem_ball_self hε) I analytic_mem_lem_2
  have hXY : X ≤ X ^ (c₁ + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have h_le_hyp_11368 : X ^ c₁ ≤ X ^ (c₁ + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  obtain ⟨a₀, k, h_step_hyp_7150, hc0, hR, hk, h_step_hyp_45128, hgen, hrep⟩ := short _ _ e _ Δ S Γ _ o _ (X ^ (c₁ + 1)) hS hcon.isPreconnected hD ho
    hfin hnon hsep (by linarith) (hcard.trans hXY) (Real.exp_le_exp.2 (neg_le_neg h_le_hyp_11368))
    (fun w => (hO w).imp fun _ hT => ⟨hT.1.trans hXY, hT.2⟩) (core_arithmetic_eq_lem_7086 _ _ e _ S Γ hS hcon.nonempty _ hb)
  have h_step_hyp_39882 : X ^ (c₁ + 1) ≤ (X ^ (c₁ + 1)) ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
  have hx0 : 0 ≤ X ^ c₁ := by positivity
  obtain ⟨V, n1, h_le_hyp_12146, hV2, hV4, h_le_hyp_1582⟩ : ∃ V, 3 * V ≤ X ^ c ∧ (k : ℝ) ≤ V ∧ c₂ * ((k : ℝ) + 1) + c₃ ≤ V ∧ c₄ * (X + 1) ≤ V ∧
      X + X ^ c₁ ≤ V := by
    refine ⟨_, n1, ?_⟩
    generalize (X ^ (c₁ + 1)) ^ 3 = Z at h_step_hyp_39882 hk
    have z : 1 ≤ Z := by linarith
    have a1 : c₂ * ((k : ℝ) + 1) ≤ c₂ * ((C + 1) * Z) := mul_le_mul_of_nonneg_left (by linarith) c₂.cast_nonneg
    have a2 : (c₃ : ℝ) ≤ c₃ * Z := le_mul_of_one_le_right c₃.cast_nonneg z
    have a3 : c₄ * (X + 1) ≤ c₄ * (2 * Z) := mul_le_mul_of_nonneg_left (by linarith) c₄.cast_nonneg
    have p1 : 0 ≤ c₂ * ((C + 1) * Z) := by positivity
    have p2 : 0 ≤ c₃ * Z := by positivity
    have core_arithmetic_ne_zero_lem_70 : 0 ≤ c₄ * (2 * Z) := by positivity
    have matrix_linear_le_lem_512 : 0 ≤ C * Z := by positivity
    push_cast
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  generalize X ^ c = W at n1 polynomial_rings_not_lem_24 ⊢
  have hV0 := (Real.exp_pos V).le
  have hVW : Real.exp V * Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have h_exp_le_hyp_92 : Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have prop_fld_1940 : (2 : ℝ) ^ (c₂ * (k + 1)) * 2 ^ c₃ ≤ Real.exp V := by
    rw [← pow_add, ← one_add_one_eq_two]; exact exp_le_lem_636 zero_le_one (by push_cast; linarith)
  have hm : ∀ p ∈ S, ∀ j, R.pt j p.2.1 ∈ D.X := fun p hp j => (R.mem j _ (hH p hp)).1
  have hact : ∀ p ∈ S, ∀ γ j, R.pt j (complexAnalyticDef_36 γ p.2.1) = arithmeticAction (R.ρ j γ).1 (R.pt j p.2.1) := fun p hp γ j => (R.mem j _ (hH p hp)).2 γ
  have hch : ∀ a', CoreArithmeticNs908 MatrixLinearNs42 k a₀ a' → ∀ j, Eqv D (2 ^ (c₂ * (k + 1))) (R.pt j (a₀.β 0)) (R.pt j (a'.β a'.c)) := fun a' s j =>
    hc0 ▸ ((ch g R k a₀ h_step_hyp_7150).1 a' s).2 _ (mem_closedBall_self (half_pos ((ch g R k a₀ h_step_hyp_7150).1 a' s).1.1).le) j
  obtain ⟨h_poly_hyp_58, h₀⟩ := h_step_hyp_45128 0 (mem_ball_self h_step_hyp_7150.1)
  obtain ⟨ε', hε', h_step_hyp_47996⟩ := sum_ne_zero_of_abs_lem hS hb
  obtain ⟨y, hy, hind⟩ := ind d a (min ε ε') (lt_min hε hε')
  have h_eq_hyp_4602 := coeff_ne_zero_of_val_lem y (ball_subset_ball (min_le_left _ _) hy)
  have hyb : convex_measure_eq_lem_4730 r y I ∈ ball (convex_measure_eq_lem_4730 r a I) ε' := by
    refine (dist_pi_lt_iff hε').2 ?_
    rintro (_ | i)
    · exact (dist_self _).trans_lt hε'
    · exact (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hy (min_le_right _ _))
  obtain ⟨h_finrank_le_hyp_52, h_step_hyp_47926⟩ := matrix_linear_le_of_matrix_lem_2 _ d e _ S Γ X r y hS hO h_eq_hyp_4602
  obtain ⟨T₀, hT₀, hTS, h_step_hyp_50610⟩ := hO (convex_measure_eq_lem_4730 r y I)
  have h1 : ∀ i : Fin T₀.card, ∃ β, ∃ γ ∈ Γ, MatrixLinearNs118 S r y β ∧ β I = IsAbsEqPred26 γ (T₀.equivFin.symm i).1 ∧
      ∀ j, Eqv D (Real.exp V) (R.pt j (a₀.β 0)) (R.pt j (β I).1) := by
    intro i
    have hq := hTS _ (T₀.equivFin.symm i).2
    obtain ⟨q', a'', hq', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, t, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := h_step_hyp_47996 _ hyb _ hq
    obtain ⟨γ, hγ, a', hst, e0⟩ := hrep q' hq'
    obtain ⟨β, hβ, e1⟩ := h_finrank_le_hyp_52 I analytic_mem_lem_2 _ (hS.schemes_curves_eq_lem_248 γ hγ _ hq)
    refine ⟨β, γ, hγ, hβ, e1, fun j => ?_⟩
    have e2 := hch a' hst j
    have matrix_linear_eq_lem_662 := complex_analytic_eq_lem_864 (R.ρ j γ) (hf g R a'' mvpoly_poly_eq_lem_1986 t polynomial_rings_eq_lem_3516 j)
    rw [polynomial_rings_eq_lem_4406, polynomial_rings_exists_lem_690, ← hact _ hq', ← hact _ hq, ← e0] at matrix_linear_eq_lem_662
    rw [e1]
    exact matrix_linear_eq_lem_4676 (hm _ h₀ j) (hm _ (hS.schemes_curves_eq_lem_248 γ hγ _ hq) j) prop_fld_1940 (complex_analytic_eq_lem_154 (by positivity) (by positivity) e2 matrix_linear_eq_lem_662)
  choose β γ hγ hβ h_ideal_mem_hyp_56 h_step_hyp_9710 using h1
  have h2 := fun i => (h_step_hyp_47926 _ (hβ i)).2
  choose convex_measure_exists_lem_240 T hT hp0 hpX hper using h2
  have hM := fun i j => prod_eq_lem_506 (convex_measure_exists_lem_240 i) (fun u => R.pt j (β i u).1) (R.ρ j (T i)) (fun u hu => hm _ ((hβ i).2 u hu) j)
    ((R.matrix_linear_eq_lem_6810 j).comp (analytic_eq_lem_42 (hβ i).1) fun u hu => hH _ ((hβ i).2 u hu)) (hp0 i) (h4 _ (hT i) j) fun u hu => by
      beta_reduce
      rw [hper i u hu]
      exact hact _ ((hβ i).2 u hu) (T i) j
  have hs₀ : ∀ j, R.pt j (a₀.β 0) ∈ D.X := hm _ h₀
  refine ⟨r, y, T₀.card, β, convex_measure_exists_lem_240, fun i => ⟨T i, hT i⟩, _, a₀,
    ⟨hind, hr, h_eq_hyp_4602, hT₀, hβ, fun β' hβ' => ?_, h_finrank_le_hyp_52, fun i => ⟨hp0 i, hpX i, hper i⟩,
      fun i j => (hM i j).1, fun i j => (hM i j).2.1, fun i j => (hM i j).2.2.1⟩,
    ⟨by linarith, ⟨hS, hcon⟩, h4, hgen, ⟨h_step_hyp_7150, hc0, le_trans (Real.exp_le_exp.2 (by linarith)) hR, fun t ht =>
      (h_step_hyp_45128 t ht).elim fun _ h => ⟨_, h, rfl⟩⟩, ⟨k, by linarith, fun δ hδ => hδ⟩, fun δ hδ j => ?_, fun m Q hQ h_le_hyp_11174 hlt => ?_⟩,
    by linarith, ?_, fun i j => ?_⟩
  · have hq := hβ'.2 I analytic_mem_lem_2
    obtain ⟨δ, hδ, hmem⟩ := h_step_hyp_50610 _ hq
    refine ⟨T₀.equivFin ⟨_, hmem⟩, _, Γ.inv_mem (Γ.mul_mem (hγ _) hδ),
      (h_step_hyp_47926 _ (hβ _)).1 β' hβ' _ (Γ.inv_mem (Γ.mul_mem (hγ (T₀.equivFin ⟨_, hmem⟩)) hδ)) ?_⟩
    rw [h_ideal_mem_hyp_56, Equiv.symm_apply_apply, ← matrix_det_prod_eq_lem_48 _ _ _ (hH _ hq), complex_analytic_mem_lem_64 _ _ (hH _ hq)]
  · have e2 : Eqv D _ _ (R.pt j (complexAnalyticDef_36 δ.1 (a₀.β a₀.c))) := hch _ hδ j
    rw [hc0, hact _ h₀] at e2
    exact matrix_linear_eq_lem_4676 (hs₀ j) (polynomial_rings_mem_lem_578 _ (hs₀ j)) ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ one_le_two)).trans
      (prop_fld_1940.trans (Real.exp_le_exp.2 (by linarith)))) e2
  · obtain ⟨ξ, hξ⟩ := h_step_hyp_45128 ((m : ℂ) / Q) (by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_natCast, Complex.norm_natCast]; exact hlt)
    have hl : 0 ≤ Real.log Q := Real.log_natCast_nonneg Q
    obtain ⟨N, a1, a3⟩ := (hA _ (by linarith) _ hξ (log_height_finrank_le_lem_62 m Q hQ h_le_hyp_11174)).1
    exact ⟨N, a1, a3.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)⟩
  · have := log_height_finrank_le_lem_62 0 1 one_pos zero_le_one
    rw [Nat.cast_zero, zero_div, Nat.cast_one, Real.log_one, add_zero] at this
    obtain ⟨α, m, hα⟩ := (hA _ hx0 _ h₀ this).2
    exact ⟨⟨α, m⟩, hα.trans (Real.exp_le_exp.2 polynomial_rings_not_lem_24)⟩
  · have h_step_hyp_59778 := hm _ ((hβ i).2 I analytic_mem_lem_2) j
    have hp : ((convex_measure_exists_lem_240 i : ℝ) + 2) ^ c₄ ≤ Real.exp V := by
      rw [← one_add_one_eq_two, ← add_assoc]
      exact exp_le_lem_636 (by positivity) ((mul_le_mul_of_nonneg_left (by linarith [hpX i]) c₄.cast_nonneg).trans hV4)
    exact ⟨matrix_linear_eq_lem_4676 (hs₀ j) (polynomial_rings_mem_lem_578 _ (hs₀ j)) hVW (complex_analytic_eq_lem_154 (by positivity) hV0 (complex_analytic_eq_lem_154 hV0 hV0 (h_step_hyp_9710 i j) (matrix_linear_eq_lem_4676 h_step_hyp_59778
      (polynomial_rings_mem_lem_578 _ h_step_hyp_59778) hp (hM i j).2.2.2.1)) (complex_analytic_eq_lem_864 _ (matrix_linear_le_lem_556 (h_step_hyp_9710 i j)))), fun b hb => matrix_linear_eq_lem_4676 (hs₀ j) hb.1 h_exp_le_hyp_92
      (complex_analytic_eq_lem_154 hV0 hV0 (h_step_hyp_9710 i j) (matrix_linear_eq_lem_4676 h_step_hyp_59778 hb.1 hp ((hM i j).2.2.2.2 b hb)))⟩

end PureShimura.MatrixLinearNs1216.PolynomialRingsNs1260
