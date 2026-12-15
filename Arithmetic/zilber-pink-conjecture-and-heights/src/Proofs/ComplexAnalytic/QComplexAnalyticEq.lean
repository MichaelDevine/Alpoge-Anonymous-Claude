import Proofs.MatrixLinear.QTacStep4
import Proofs.PolynomialRings.QSumNeZero
import Proofs.MatrixLinear.CombinatoricsGraphNs296MatrixLinearNs342
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticExistsPart5

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1968.Q
open Matrix Complex PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402 PureShimura.CoreArithmeticNs1734.K PureShimura.L Filter Topology
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem)
variable {D : PolynomialRingsNs280} {s : PolynomialRingsNs1658} {E E' : MatrixLinearNs718 s D} {S : Matrix (Fin D.n) (Fin s.s.N) ℂ} {q : CoreArithmeticNs1920 s.s.N ℂ} {x y : IsPolynomialRingsEqPred490 D.n ℝ}
  {Z : IsPolynomialRingsEqPred490 s.s.N ℂ} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs s.l}

theorem complex_analytic_eq_lem_660 (Z : IsPolynomialRingsEqPred490 s.s.N ℂ) : ex s.H Z = matrixLinearDef_1088 (ad s.H.L ℂ Z) := by rw [ex, Ring.inverse_eq_inv', matrixLinearDef_1088]
theorem complex_analytic_eq_zero_lem_18 (h : ad s.H.L ℂ Z ^ 3 = 0) : MatrixLinearNs2814 s.H.L (ex s.H Z) ∧ ex s.H Z * ex s.H (-Z) = 1 := by
  rw [complex_analytic_eq_lem_660, complex_analytic_eq_lem_660, matrix_linear_eq_lem_11984]; exact ⟨core_arithmetic_eq_lem_6198 h, core_arithmetic_eq_lem_2490 h⟩
theorem complex_analytic_eq_zero_lem_60 (h : AbelianHeightsNs112 s.H s.μ Λ Z) : ad s.H.L ℂ Z ^ 3 = 0 := (pow_three _).trans ((tac_step_4 s).det_eq_lem_342 h h h)
theorem artin_galois_eq_lem_8278 (h : ad s.H.L ℂ Z ^ 3 = 0) (z : ℂ) : ad s.H.L ℂ (z • Z) ^ 3 = 0 := by rw [matrix_linear_eq_zero_lem_1314, smul_pow, h, smul_zero]
theorem complex_analytic_eq_lem_994 (h : AbelianHeightsNs112 s.H s.μ Λ Z) (z : ℂ) : AbelianHeightsNs112 s.H s.μ Λ (z • Z) := fun i e => h i (right_ne_zero_of_mul e)
theorem complex_analytic_eq_lem_270 (h : AbelianHeightsNs112 s.H s.μ Λ Z) : AbelianHeightsNs112 s.H s.μ ⊤ Z := fun i e => ⟨(h i e).1, trivial⟩
theorem core_arithmetic_eq_zero_lem_780 : ex s.H (0 : IsPolynomialRingsEqPred490 s.s.N ℂ) = 1 := by simp [ex, sum_eq_zero_lem_176]
theorem matrix_iff_lem_108 : PolynomialRingsNs8 s (ex s.H (-Z) * E) 0 x ↔ PolynomialRingsNs8 s E Z x := by rw [PolynomialRingsNs8, neg_zero, core_arithmetic_eq_zero_lem_780, Matrix.one_mul, PolynomialRingsNs8]
theorem mvpoly_poly_eq_lem_294 : PolynomialRingsNs8 s E 0 y ↔ y ∈ D.X ∧ (∃ S, CoreArithmeticStepNs2 E S) ∧ CoreArithmeticNs3786 s.H.L (coeff_eq_lem_2 s) (coeff_eq_lem_2 s - E *ᵥ mvpoly_poly_eq_lem_10 y) := by
  rw [PolynomialRingsNs8, neg_zero, core_arithmetic_eq_zero_lem_780, Matrix.one_mul]; exact and_congr_right matrix_linear_iff_lem_922
theorem complex_analytic_eq_lem_282 (a : PolynomialRingsNs8 s E Z x) (b : PolynomialRingsNs8 s E Z y) : x = y := by
  obtain ⟨m, ⟨S, h⟩, u⟩ := mvpoly_poly_eq_lem_294.1 (matrix_iff_lem_108.2 a)
  obtain ⟨k, -, v⟩ := mvpoly_poly_eq_lem_294.1 (matrix_iff_lem_108.2 b)
  have := congrArg (S *ᵥ ·) ((v.statement_type_bridge matrix_linear_eq_zero_lem_1454.1 (h.IsCoreArithmeticLtPred24 k) _).1 (v.core_arithmetic_prop_lem_12 u))
  simp only [← (h.matrix_linear_eq_lem_8184 _ _).1, sub_sub_sub_cancel_left] at this
  rw [mulVec_sub S, h.polynomial_rings_eq_lem_2330 m, h.polynomial_rings_eq_lem_2330 k, show mvpoly_poly_eq_lem_10 x - mvpoly_poly_eq_lem_10 y = mvpoly_poly_eq_lem_10 (x - y) from funext fun _ => (ofReal_sub _ _).symm] at this
  exact sub_eq_zero.1 (complex_analytic_eq_zero_lem_64 (CoreArithmeticNs3786.wt (core_arithmetic_eq_lem_23454 (connectedComponentIn_subset _ _ k)) this))
theorem complex_analytic_eq_lem_24 (p : PolynomialRingsNs8 s E 0 y) (a : Lie.MatrixLinearNs34 s.H.L q) (f : CoreArithmeticNs3732 s.H s.μ q) : PolynomialRingsNs8 s (q * E) 0 y := by
  obtain ⟨m, ⟨S, h⟩, u⟩ := mvpoly_poly_eq_lem_294.1 p
  obtain ⟨q', e⟩ := a.1.exists_right_inv
  have k := (matrix_linear_iff_lem_928 a.2 e).1 f
  refine mvpoly_poly_eq_lem_294.2 ⟨m, ⟨_, h.polynomial_rings_eq_lem_90 a.2 e⟩, ?_⟩
  simpa only [mulVec_sub, sub_add_sub_cancel, mulVec_mulVec] using
    k.add ((k.statement_type_bridge matrix_linear_eq_zero_lem_1454.1 (MatrixLinearNs2814.IsCoreArithmeticLtPred24 a.2 e matrix_linear_eq_zero_lem_1454.1) _).2 (MatrixLinearNs2814.up a.2 e u))
theorem complex_analytic_exists_lem_66 (p : PolynomialRingsNs8 s E 0 y) (p' : PolynomialRingsNs8 s E' 0 y) : ∃ q, Lie.MatrixLinearNs34 s.H.L q ∧ CoreArithmeticNs3732 s.H s.μ q ∧ E' = q * E := by
  obtain ⟨m, ⟨S, h⟩, u⟩ := mvpoly_poly_eq_lem_294.1 p
  obtain ⟨-, ⟨S', h'⟩, u'⟩ := mvpoly_poly_eq_lem_294.1 p'
  have k : ∀ v, E' *ᵥ S *ᵥ E *ᵥ v = E' *ᵥ v := fun v => by
    rw [← sub_eq_zero, ← mulVec_sub, h'.ker, ← h.ker, mulVec_sub, h.sum_eq_lem_1098, sub_self]
  have e : E' * S * (E * S') = 1 := ext_iff_mulVec.2 fun z => by simp only [← mulVec_mulVec, k, h'.sum_eq_lem_1098, one_mulVec]
  have a : MatrixLinearNs2814 s.H.L (E' * S) := fun z => ext_iff_mulVec.2 fun v => by simp only [← mulVec_mulVec, ← h'.matrix_linear_eq_lem_13958, h.as, h.sum_eq_lem_1098]
  have w := a.up e u
  rw [mulVec_sub, ← mulVec_mulVec (E *ᵥ _), k] at w
  exact ⟨_, ⟨IsUnit.of_mul_eq_one _ e, a⟩, (matrix_linear_iff_lem_928 a e).2 (by
    simpa only [sub_sub_sub_cancel_right] using u'.core_arithmetic_prop_lem_12 ((u'.statement_type_bridge matrix_linear_eq_zero_lem_1454.1 (h'.IsCoreArithmeticLtPred24 m) _).2
      ((w.statement_type_bridge (a.IsCoreArithmeticLtPred24 e matrix_linear_eq_zero_lem_1454.1) (h'.IsCoreArithmeticLtPred24 m) _).1 w))), ext_iff_mulVec.2 fun v =>
        (k v).symm.trans ((mulVec_mulVec _ _ _).trans (mulVec_mulVec _ _ _))⟩
theorem combinatorics_graph_eq_lem_2026 {d α} (h : ArtinGaloisNs3002 D D d α) : MatrixLinearNs2814 D.L (coeff_deg_sum_mem_lem α) ∧ ∀ y, mvpoly_poly_eq_lem_10 (mvpoly_poly_eq_lem_4 α y) = coeff_deg_sum_mem_lem α *ᵥ mvpoly_poly_eq_lem_10 y := by
  rw [← show (submoduleMatrixMatrixDef_2 α).map ofReal = coeff_deg_sum_mem_lem α from Matrix.ext fun i j => ofReal_ratCast _]
  exact ⟨(MatrixLinearNs806.Ab.matrix_det_eq_lem_186 ⟨isUnit_det_of_right_inverse (B := submoduleMatrixMatrixDef_2 α⁻¹) (by rw [← matrix_eq_lem_2850, core_arithmetic_eq_lem_13728 h, matrix_eq_lem_870]), submodule_abs_mem_lem_16 h.2.1⟩).2,
    matrix_linear_eq_of_matrix_lem_1158 _⟩
theorem complex_analytic_eq_lem_962 {d α} (p : PolynomialRingsNs8 s E 0 y) (k : ArtinGaloisNs3002 D D d α) (e : E' * coeff_deg_sum_mem_lem α = E) : PolynomialRingsNs8 s E' 0 (mvpoly_poly_eq_lem_4 α y) := by
  obtain ⟨m, ⟨S, h⟩, u⟩ := mvpoly_poly_eq_lem_294.1 p
  obtain ⟨a, b⟩ := combinatorics_graph_eq_lem_2026 k
  have i : coeff_deg_sum_mem_lem α * coeff_deg_sum_mem_lem α⁻¹ = 1 := by rw [← K.matrix_eq_lem_2252, core_arithmetic_eq_lem_13728 k, K.matrix_mem_lem_142]
  have o : Function.Surjective (coeff_deg_sum_mem_lem α).mulVec := fun v => ⟨coeff_deg_sum_mem_lem α⁻¹ *ᵥ v, by rw [mulVec_mulVec, i, one_mulVec]⟩
  have g : ∀ v, E' *ᵥ coeff_deg_sum_mem_lem α *ᵥ v = E *ᵥ v := fun v => by rw [mulVec_mulVec, e]
  refine mvpoly_poly_eq_lem_294.2 ⟨k.2.1.2 y m, ⟨coeff_deg_sum_mem_lem α * S, fun z => by rw [← mulVec_mulVec, g, h.sum_eq_lem_1098], o.forall₂.2 fun c v => by
    rw [← a.matrix_linear_le_of_matrix_lem_2, g, g, g, h.matrix_linear_eq_lem_13958], o.forall.2 fun c z => by rw [← mulVec_mulVec, ← mulVec_mulVec, ← a.matrix_linear_le_of_matrix_lem_2, g, h.as],
    o.forall.2 fun v => ?_⟩, by rwa [b, g]⟩
  have t : ∀ x, D.artinGaloisDef_152 (mvpoly_poly_eq_lem_4 α x) *ᵥ coeff_deg_sum_mem_lem α *ᵥ v = 0 ↔ D.artinGaloisDef_152 x *ᵥ v = 0 := fun x => by
    rw [PolynomialRingsNs280.artinGaloisDef_152, b, ← a.matrix_linear_le_of_matrix_lem_2]
    exact map_eq_zero_iff (coeff_deg_sum_mem_lem α).mulVecLin (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ i))
  rw [g, h.ker]
  exact ⟨fun c x n => by
    rw [← matrix_linear_ne_zero_lem_240 x, ← core_arithmetic_eq_lem_13728 k, core_arithmetic_eq_lem_9512, t]; exact c _ ((core_arithmetic_eq_lem_25606 k).2.1.2 x n), fun c x n => (t x).1 (c _ (k.2.1.2 x n))⟩

theorem complex_analytic_eq_lem_406 (abelian_heights_le_lem_94 : N.IsAbsExistsPred366) (norm_exists_lem_134 : ComplexAnalyticNs6.IsDiffExistsPred10) : IsPolynomialRingsExistsPred156 := fun D s E y p => by
  refine ⟨fun x a => complex_analytic_eq_lem_282 a p, fun q => complex_analytic_eq_lem_24 p, fun E' => complex_analytic_exists_lem_66 p, fun d α E' => complex_analytic_eq_lem_962 p, fun Z h3 => ?_⟩
  obtain ⟨m, ⟨S, h⟩, u⟩ := mvpoly_poly_eq_lem_294.1 p
  obtain ⟨Φ, f1, -, f2⟩ := abelian_heights_le_lem_94 D _ (mem_connectedComponentIn D.mem) y m
  have matrix_linear_eq_lem_6810 : AnalyticAt ℂ (fun (z : ℂ) i j => lift E S (ex s.H (z • Z)) i j) 0 := analyticAt_pi_iff.2 fun i =>
    analyticAt_pi_iff.2 fun j => by
      simp only [lift, ex, matrix_linear_eq_zero_lem_1314, smul_pow, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      fun_prop
  have matrixLinearDef_936 : lift E S (ex s.H ((0 : ℂ) • Z)) = 1 := by rw [zero_smul, core_arithmetic_eq_zero_lem_780, core_arithmetic_eq_lem_198]
  have ev : ∀ᶠ z in 𝓝 (0 : ℂ), ∃ x, PolynomialRingsNs8 s E (z • Z) x ∧ D.co D.y₀ x = Φ (lift E S (ex s.H (z • Z))) :=
    (matrix_linear_eq_lem_6810.continuousAt.tendsto.eventually ((congrArg 𝓝 matrixLinearDef_936).le (f2 _ univ_mem))).mono fun z k => by
      obtain ⟨a, e⟩ := complex_analytic_eq_zero_lem_18 (artin_galois_eq_lem_8278 h3 z)
      obtain ⟨x, -, b, c⟩ := k ⟨isUnit_det_of_right_inverse (h.matrix_linear_eq_lem_102.trans (by rw [e, core_arithmetic_eq_lem_198])), h.matrix_linear_iff_lem_750 a⟩
      exact ⟨x, (h.matrix_linear_iff_lem_826 u m a e).2 b, c⟩
  refine ⟨ev.choice.imp fun w k => ⟨h3, k.mono fun z => And.left⟩, fun w k => ?_⟩
  have a : AnalyticAt ℂ (fun z => D.co D.y₀ (w z)) 0 := (f1.comp_of_eq matrix_linear_eq_lem_6810 matrixLinearDef_936).congr ((ev.and k.2).mono
    fun z ⟨⟨x, b, c⟩, d⟩ => (complex_analytic_eq_lem_282 b d ▸ c :).symm)
  obtain ⟨c, -⟩ := norm_exists_lem_134 D
  obtain ⟨l, hl⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
  have e : ∀ x ∈ D.X, l (D.co D.y₀ x) = c.cd x := fun x n =>
    (congrArg l (c.bij.2 x n).2.2.symm).trans (LinearMap.congr_fun hl _)
  obtain rfl : w 0 = y := complex_analytic_eq_lem_282 (zero_smul ℂ Z ▸ k.2.self_of_nhds) p
  have b : AnalyticAt ℝ w 0 := ((c.matrix_linear_eq_lem_6810.1 _ (c.bij.2 _ m).1).comp_of_eq
    (((LinearMap.toContinuousLinearMap l).analyticAt _).comp a).restrictScalars (e _ m)).congr
      (k.2.mono fun z n => (congrArg c.pt (e _ n.1)).trans (c.bij.2 _ n.1).2.1)
  exact ⟨a, by simpa only [sub_zero] using b.differentiableAt.isBigO_sub⟩

def CombinatoricsGraphNs8 {N : ℕ} {ι : Type} (F : IsPolynomialRingsEqPred490 N ℂ → ι → ℂ) : Prop := ∀ i, (F · i) ∈ (MvPolynomial.aeval (R := ℂ) fun j (Z : IsPolynomialRingsEqPred490 N ℂ) => Z j).range
section
variable {N : ℕ} {ι κ : Type} {F G : IsPolynomialRingsEqPred490 N ℂ → ι → ℂ}
theorem CombinatoricsGraphNs8.ev (h : CombinatoricsGraphNs8 F) (i : ι) : ∃ P, ∀ Z, MvPolynomial.eval Z P = F Z i := (h i).imp fun P e Z =>
  (MvPolynomial.comp_aeval_apply (fun j (Z : IsPolynomialRingsEqPred490 N ℂ) => Z j) (Pi.evalAlgHom ℂ _ Z) P).symm.trans (congrFun e Z)
theorem CombinatoricsGraphNs8.const (v : ι → ℂ) : CombinatoricsGraphNs8 fun _ : IsPolynomialRingsEqPred490 N ℂ => v := fun i => Subalgebra.algebraMap_mem _ (v i)
theorem CombinatoricsGraphNs8.polynomial_rings_eq_lem_6 : CombinatoricsGraphNs8 fun Z : IsPolynomialRingsEqPred490 N ℂ => Z := fun i => ⟨.X i, MvPolynomial.aeval_X _ i⟩
theorem CombinatoricsGraphNs8.add (h : CombinatoricsGraphNs8 F) (k : CombinatoricsGraphNs8 G) : CombinatoricsGraphNs8 fun Z => F Z + G Z := fun i => add_mem (h i) (k i)
theorem CombinatoricsGraphNs8.core_arithmetic_prop_lem_12 (h : CombinatoricsGraphNs8 F) (k : CombinatoricsGraphNs8 G) : CombinatoricsGraphNs8 fun Z => F Z - G Z := fun i => sub_mem (h i) (k i)
theorem CombinatoricsGraphNs8.smul (h : CombinatoricsGraphNs8 F) (c : ℂ) : CombinatoricsGraphNs8 fun Z => c • F Z := fun i => Subalgebra.smul_mem _ (h i) c
theorem CombinatoricsGraphNs8.matrix_linear_eq_lem_120 [Fintype ι] {M : IsPolynomialRingsEqPred490 N ℂ → Matrix κ ι ℂ} (k : ∀ a, CombinatoricsGraphNs8 (M · a)) (h : CombinatoricsGraphNs8 F) : CombinatoricsGraphNs8 fun Z => M Z *ᵥ F Z := fun a =>
  (congrArg (· ∈ _) (funext fun Z => Finset.sum_apply Z _ _)).mp (sum_mem fun i _ => mul_mem (k a i) (h i))
theorem CombinatoricsGraphNs8.matrix_linear_prop_of_mvpoly_poly_lem_16 [Fintype ι] (h : CombinatoricsGraphNs8 F) (M : Matrix κ ι ℂ) : CombinatoricsGraphNs8 fun Z => M *ᵥ F Z := .matrix_linear_eq_lem_120 (fun a => .const (M a)) h
theorem CombinatoricsGraphNs8.ex {F G : IsPolynomialRingsEqPred490 N ℂ → IsPolynomialRingsEqPred490 s.s.N ℂ} (h : CombinatoricsGraphNs8 F) (k : CombinatoricsGraphNs8 G) : CombinatoricsGraphNs8 fun Z => ex s.H (F Z) *ᵥ G Z := by
  have a : ∀ a, CombinatoricsGraphNs8 fun Z => ad s.H.L ℂ (F Z) a := fun a b => (congrArg (· ∈ _) (funext fun Z => (dotProduct_comm _ _).trans
    (matrix_sum_eq_lem_22 (F Z) a b).symm)).mp (h.matrix_linear_prop_of_mvpoly_poly_lem_16 (of fun (_ : Unit) c => (s.H.L.c c a b : ℂ)) ())
  simpa only [CoreArithmeticNs1734.ex, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec] using
    (k.add (.matrix_linear_eq_lem_120 a k)).add ((CombinatoricsGraphNs8.matrix_linear_eq_lem_120 a (.matrix_linear_eq_lem_120 a k)).smul _)
theorem CombinatoricsGraphNs8.lift {F : IsPolynomialRingsEqPred490 N ℂ → IsPolynomialRingsEqPred490 s.s.N ℂ} {G : IsPolynomialRingsEqPred490 N ℂ → IsPolynomialRingsEqPred490 D.n ℂ} (h : CombinatoricsGraphNs8 F) (k : CombinatoricsGraphNs8 G) :
    CombinatoricsGraphNs8 fun Z => lift E S (CoreArithmeticNs1734.ex s.H (F Z)) *ᵥ G Z := by
  simpa only [mvpoly_poly_eq_lem_922] using ((h.ex (k.matrix_linear_prop_of_mvpoly_poly_lem_16 E)).matrix_linear_prop_of_mvpoly_poly_lem_16 S).add (k.core_arithmetic_prop_lem_12 ((k.matrix_linear_prop_of_mvpoly_poly_lem_16 E).matrix_linear_prop_of_mvpoly_poly_lem_16 S))
end
theorem proj {V : MatrixLinearNs1520 D.n} (o : D.ArtinGaloisNs1668 V y) : ∃ π : CoreArithmeticNs1920 D.n ℝ, (∀ w, π *ᵥ w = 0 ↔ w ∈ matrixLinearDef_666 V) ∧
    ∀ t, (∀ z ∈ matrixLinearDef_666 V, ad D.L ℝ t *ᵥ z ∈ matrixLinearDef_666 V) → Commute (π.map ofReal) (ad D.L ℂ (mvpoly_poly_eq_lem_10 t)) := by
  obtain ⟨N, v, p⟩ := complex_analytic_exists_lem_92 o
  have P : H.CombinatoricsGraphNs296.MatrixLinearNs342 D (matrixLinearDef_666 V) N _ := ⟨MatrixLinearNs806.MatrixLinearNs160.submoduleAbsDef_2 p, fun a _ m => MatrixLinearNs806.MatrixLinearNs160.core_arithmetic_eq_lem_192 p a m, complex_analytic_eq_zero_lem_56 o⟩
  refine ⟨(N : ℝ) • 1 - _, fun w => ?_, fun t k => (congrArg (Commute _) (matrix_eq_lem_400 t)).mpr
    ((((Commute.one_left _).smul_left _).sub_left (P.sum_iff_lem k)).map ofRealHom.mapMatrix)⟩
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
  exact ⟨fun e => ((matrixLinearDef_666 V).smul_mem_iff (MatrixLinearNs806.MatrixLinearNs160.tensorLiouvilleDef_20 p).ne').1 (e ▸ P.mem w), fun m => (P.polynomial_rings_exists_lem m).symm⟩

theorem combinatorics_graph_exists_lem_98 (p : PolynomialRingsNs8 s E 0 y) : ∃ g : IsPolynomialRingsEqPred490 s.s.N ℂ → CoreArithmeticNs1920 D.n ℂ, (∀ (c : ℂ) F, CombinatoricsGraphNs8 F → CombinatoricsGraphNs8 fun Z => g (c • Z) *ᵥ F Z) ∧
    ∀ Z x, AbelianHeightsNs112 s.H s.μ ⊤ Z → PolynomialRingsNs8 s E Z x → (∀ v, g Z *ᵥ g (-Z) *ᵥ v = v ∧ g (-Z) *ᵥ g Z *ᵥ v = v ∧
      (CoreArithmeticNs3786 D.L (mvpoly_poly_eq_lem_10 x) v ↔ CoreArithmeticNs3786 D.L (mvpoly_poly_eq_lem_10 y) (g (-Z) *ᵥ v))) ∧ CoreArithmeticNs3786 D.L (mvpoly_poly_eq_lem_10 x) (mvpoly_poly_eq_lem_10 x - g Z *ᵥ mvpoly_poly_eq_lem_10 y) := by
  obtain ⟨m, ⟨S, h⟩, u⟩ := mvpoly_poly_eq_lem_294.1 p
  refine ⟨fun Z => lift E S (ex s.H Z), fun c F => (CombinatoricsGraphNs8.polynomial_rings_eq_lem_6.smul c).lift, fun Z x l k => ?_⟩
  obtain ⟨a, e⟩ := complex_analytic_eq_zero_lem_18 (complex_analytic_eq_zero_lem_60 l)
  have b := ((h.matrix_linear_iff_lem_826 u m a e).1 k).2
  rw [core_arithmetic_iff_lem_1020] at b
  have e1 := h.matrix_linear_eq_lem_102.trans ((congrArg _ e).trans core_arithmetic_eq_lem_198)
  have e2 := mul_eq_one_comm.1 e1
  have g := h.matrix_linear_iff_lem_750 a
  refine ⟨fun v => ⟨by rw [mulVec_mulVec, e1, one_mulVec], by rw [mulVec_mulVec, e2, one_mulVec], (CoreArithmeticNs3786.statement_type_bridge
    (core_arithmetic_eq_lem_23454 (connectedComponentIn_subset _ _ k.1)) (g.IsCoreArithmeticLtPred24 e1 (core_arithmetic_eq_lem_23454 (connectedComponentIn_subset _ _ m))) b v).trans
      ⟨fun c => ?_, fun c => ?_⟩⟩, b⟩
  · have := (g.core_arithmetic_eq_lem_90 e1).up e2 c
    rwa [mulVec_mulVec (mvpoly_poly_eq_lem_10 y), e2, one_mulVec] at this
  · have := g.up e1 c
    rwa [mulVec_mulVec v, e1, one_mulVec] at this
theorem combinatorics_graph_exists_of_mvpoly_poly_lem_4 : IsMvpolyPolyIffPred2 := fun D s E y p V y₁ o => by
  obtain ⟨π, p1, p2⟩ := proj o
  obtain ⟨g, core_arithmetic_eq_lem_16174, t⟩ := combinatorics_graph_exists_lem_98 p
  have core_arithmetic_ne_zero_lem_70 := core_arithmetic_eq_lem_16174 1
  have matrix_linear_le_lem_512 := core_arithmetic_eq_lem_16174 (-1)
  simp only [neg_smul, one_smul] at core_arithmetic_ne_zero_lem_70 matrix_linear_le_lem_512
  have cs : ∀ x, mvpoly_poly_eq_lem_10 (π *ᵥ (x - y₁)) = π.map ofReal *ᵥ (mvpoly_poly_eq_lem_10 x - mvpoly_poly_eq_lem_10 y₁) := fun x =>
    (matrix_linear_eq_of_matrix_lem_1158 _ _).trans (congrArg _ (funext fun _ => ofReal_sub _ _))
  have abs_ne_zero_lem_140 : ∀ x ∈ D.submoduleAbsDef V y₁, ∀ v, CoreArithmeticNs3786 D.L (mvpoly_poly_eq_lem_10 x) v → CoreArithmeticNs3786 D.L (mvpoly_poly_eq_lem_10 x) (π.map ofReal *ᵥ v) := fun x n v c => by
    have := (p2 x (matrix_linear_mem_of_submodule_lem_232 (matrix_linear_le_lem_94 o n).2.2)).smul_right I
    rw [CoreArithmeticNs3786, mulVec_mulVec, coreArithmeticDef_2384, IsPolyCoeffNatDegNeZeroPred, ← (((this.mul_right this).sub_right this).smul_right _).eq, ← mulVec_mulVec]
    exact congrArg _ c
  generalize π.map ofReal = ϖ at cs abs_ne_zero_lem_140
  refine ⟨{P | ∀ Z x, AbelianHeightsNs112 s.H s.μ ⊤ Z → PolynomialRingsNs8 s E Z x → x ∈ D.submoduleAbsDef V y₁ → MvPolynomial.eval Z P = 0}, fun Z x l k =>
    ⟨fun n P a => a Z x l k n, fun a => ⟨k.1, (p1 _).1 (complex_analytic_eq_zero_lem_64 (CoreArithmeticNs3786.wt (core_arithmetic_eq_lem_23454 (connectedComponentIn_subset _ _ k.1)) ?_))⟩⟩⟩
  have us : ∀ F, CombinatoricsGraphNs8 F → (∀ Z x, AbelianHeightsNs112 s.H s.μ ⊤ Z → PolynomialRingsNs8 s E Z x → x ∈ D.submoduleAbsDef V y₁ → CoreArithmeticNs3786 D.L (mvpoly_poly_eq_lem_10 x) (F Z)) → CoreArithmeticNs3786 D.L (mvpoly_poly_eq_lem_10 x) (F Z) :=
    fun F f b => ((t Z x l k).1 _).2.2.2 (sub_eq_zero.1 (funext fun i => by
      obtain ⟨P, e⟩ := (((matrix_linear_le_lem_512 F f).matrix_linear_prop_of_mvpoly_poly_lem_16 (coreArithmeticDef_2384 (IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 y)))).core_arithmetic_prop_lem_12 (matrix_linear_le_lem_512 F f)).ev i
      exact (e Z).symm.trans (a P fun Z x l k n => (e Z).trans (congrFun (sub_eq_zero.2
        (((t Z x l k).1 _).2.2.1 (b Z x l k n))) i))))
  have u1 := us _ (((core_arithmetic_ne_zero_lem_70 _ (.const (mvpoly_poly_eq_lem_10 y))).core_arithmetic_prop_lem_12 (.const (mvpoly_poly_eq_lem_10 y₁))).matrix_linear_prop_of_mvpoly_poly_lem_16 ϖ) fun Z x l k n => by
    have := CoreArithmeticNs3786.core_arithmetic_prop_lem_12 (v := mvpoly_poly_eq_lem_10 (π *ᵥ (x - y₁))) (by rw [(p1 _).2 n.2]; exact mulVec_zero _) (abs_ne_zero_lem_140 x n _ (t Z x l k).2)
    rwa [cs, ← mulVec_sub, sub_sub_sub_cancel_left] at this
  have core_arithmetic_eq_lem_20322 := us _ ((core_arithmetic_ne_zero_lem_70 _ (.const (g (-Z) *ᵥ (mvpoly_poly_eq_lem_10 x - g Z *ᵥ mvpoly_poly_eq_lem_10 y)))).matrix_linear_prop_of_mvpoly_poly_lem_16 ϖ) fun Z' x' l' k' n => abs_ne_zero_lem_140 x' n _
    (((t Z' x' l' k').1 _).2.2.2 (by rw [((t Z' x' l' k').1 _).2.1]; exact ((t Z x l k).1 _).2.2.1 (t Z x l k).2))
  have wittMvpolyPolyDef_84 := core_arithmetic_eq_lem_20322.add u1
  rwa [((t Z x l k).1 _).1, ← mulVec_add, sub_add_sub_cancel, ← cs] at wittMvpolyPolyDef_84

theorem diff_on_diff_exists_of_poly_lem (ln : IsPolynomialRingsExistsPred156) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) : IsPolyExistsPred36 := fun D s E y p Λ M U y₀ o g => by
  classical
  have k := fun γ : D.core_arithmetic_eq_of_matrix_lem_476 M => complex_analytic_eq_lem_634 D D _ U y₀ (core_arithmetic_eq_lem_7758 (matrix_linear_mem_lem_924 γ.2)) o
  simp only [show ∀ γ : matrixLinearDef_768 D.n, (submoduleMatrixMatrixDef_2 (submoduleDef_162 γ)).mulVec = arithmeticAction γ from fun γ => funext (core_arithmetic_eq_lem_4192 γ)] at k
  choose T hT using fun γ : D.core_arithmetic_eq_of_matrix_lem_476 M => combinatorics_graph_exists_of_mvpoly_poly_lem_4 D s E y p _ _ (k γ).1
  obtain ⟨A, a1, a2⟩ : ∃ A : IsPolynomialRingsEqPred490 s.s.N ℂ →ₗ[ℂ] IsPolynomialRingsEqPred490 s.s.N ℂ, (∀ v, AbelianHeightsNs112 s.H s.μ Λ (A v)) ∧ ∀ v, AbelianHeightsNs112 s.H s.μ Λ v → A v = v :=
    ⟨(diagonal fun i => if s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ then 1 else 0).mulVecLin, fun v i e => by_contra fun n =>
      e ((mulVec_diagonal _ _ i).trans (by rw [if_neg n, zero_mul])), fun v l => funext fun i =>
        (mulVec_diagonal _ _ i).trans (by
          split_ifs with n
          exacts [one_mul _, (zero_mul _).trans (by_contra fun e => n (l i (Ne.symm e)))])⟩
  have : Countable (CoreArithmeticNs1920 D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (matrixLinearDef_768 D.n) := Units.val_injective.countable
  have matrix_linear_eq_lem_6810 := fun (c : ℂ) => AnalyticOnNhd.eval_linearMap (c • A)
  obtain ⟨⟨γ, n⟩, v, core_arithmetic_eq_lem_15176⟩ := nonempty_interior_of_iUnion_of_closed (f := fun a : D.core_arithmetic_eq_of_matrix_lem_476 M × ℕ => ⋂ P ∈ T a.1,
    {v | MvPolynomial.eval (((1 / ((a.2 : ℂ) + 1)) • A) v) P = 0}) (fun a => isClosed_biInter fun P _ =>
      isClosed_eq (matrix_linear_eq_lem_6810 _ P).continuous continuous_const) (Set.eq_univ_of_forall fun v => by
      obtain ⟨w, l⟩ := ((ln D s E y p).2.2.2.2 _ (complex_analytic_eq_zero_lem_60 (a1 v))).1
      obtain ⟨n, b, γ, c, x, d, e⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (l.2.and (g _ w (a1 v) l))).exists
      exact Set.mem_iUnion.2 ⟨(⟨γ, c⟩, n), Set.mem_iInter₂.2 ((hT ⟨γ, c⟩ _ _ (complex_analytic_eq_lem_270 (complex_analytic_eq_lem_994 (a1 v) _)) b).1
        ((k ⟨γ, c⟩).2.1.le ⟨x, d, e.symm⟩))⟩)
  refine ⟨γ, γ.2, fun x ⟨Z, l, b⟩ => (k γ).2.1.ge ((hT γ Z x (complex_analytic_eq_lem_270 l) b).2 fun P a => ?_)⟩
  have := congrFun ((matrix_linear_eq_lem_6810 _ P).eq_of_eventuallyEq analyticOnNhd_const (Eventually.mono (mem_interior_iff_mem_nhds.1 core_arithmetic_eq_lem_15176)
    fun v c => Set.mem_iInter₂.1 c P a)) (((n : ℂ) + 1) • Z)
  rwa [LinearMap.smul_apply, map_smul, a2 Z l, one_div, inv_smul_smul₀ n.cast_add_one_ne_zero] at this

theorem abelianHeightsDef_4 (a : IsArtinGaloisNeZeroPred6 s.H Λ q) (u : IsUnit (computable_eq_lem_48 s.H s.μ q)) (p : PolynomialRingsNs8 s (q * E) 0 x) : x ∈ CoreArithmeticNs2402 s Λ E := by
  obtain ⟨Z, ⟨l, f⟩, -⟩ := (tac_step_4 s).matrix_linear_mem_of_mvpoly_poly_lem_134 a u
  have b := linear_recurrence_eq_lem_954 a ((tac_step_4 s).linear_recurrence_eq_lem_116 l)
  have := complex_analytic_eq_lem_24 p (linear_recurrence_eq_lem_872 b).1 (det_eq_lem f (det_eq_of_matrix_lem_126 b))
  rw [Matrix.mul_inv_rev, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ (det_eq_of_matrix_lem_126 a), inv_eq_right_inv (complex_analytic_eq_zero_lem_18 (complex_analytic_eq_zero_lem_60 l)).2]
    at this
  exact ⟨Z, l, matrix_iff_lem_108.1 this⟩
theorem complex_analytic_eventually_of_cont_lem {A : Type} [TopologicalSpace A] {a : A} {g : A → CoreArithmeticNs1920 s.s.N ℂ} {B : Set A} (c : ContinuousWithinAt g B a)
    (u : IsUnit (computable_eq_lem_48 s.H s.μ (g a))) : ∀ᶠ z in 𝓝[B] a, IsUnit (computable_eq_lem_48 s.H s.μ (g z)) :=
  (((show Continuous fun g : CoreArithmeticNs1920 s.s.N ℂ => (computable_eq_lem_48 s.H s.μ g).det by unfold computable_eq_lem_48; fun_prop).continuousAt.comp_continuousWithinAt
    c).eventually_ne ((isUnit_iff_isUnit_det _).1 u).ne_zero).mono fun _ h => (isUnit_iff_isUnit_det _).2 h.isUnit
theorem cont_eq_lem_214 : Continuous fun Z : IsPolynomialRingsEqPred490 s.s.N ℂ => ex s.H Z := by
  have : Continuous (ad s.H.L ℂ) := (matrixDef_478 s.H.L ℂ).continuous_of_finiteDimensional
  unfold ex; fun_prop
theorem complex_analytic_eq_lem_812 (a : IsArtinGaloisNeZeroPred6 s.H Λ q) (f : CoreArithmeticNs3732 s.H s.μ q) : MatrixLinearNs556 s Λ (q * E) (CoreArithmeticNs2402 s Λ E) := fun Z w l k =>
  (k.2.and (nhdsWithin_univ (0 : ℂ) ▸ complex_analytic_eventually_of_cont_lem (g := fun z : ℂ => ex s.H (-(z • Z)) * q)
    ((cont_eq_lem_214.comp (by fun_prop)).mul continuous_const).continuousWithinAt (by
      simpa only [zero_smul, neg_zero, core_arithmetic_eq_zero_lem_780, one_mul] using (tac_step_4 s).ideal_det_abs_le_lem a f))).mono fun z b =>
    abelianHeightsDef_4 (linear_recurrence_eq_lem_954 ((tac_step_4 s).linear_recurrence_eq_lem_116 (neg_smul z Z ▸ complex_analytic_eq_lem_994 l (-z))) a) b.2 (by rw [Matrix.mul_assoc]; exact matrix_iff_lem_108.2 b.1)
theorem complex_analytic_eq_lem_578 {A : Subring ℂ} (h : q ∈ MatrixLinearNs1452.G s.H Λ A) : IsArtinGaloisNeZeroPred6 s.H Λ q := by
  have one : IsArtinGaloisNeZeroPred6 s.H Λ (1 : CoreArithmeticNs1920 s.s.N ℂ) := linear_recurrence_eq_lem_854
  let M : Submonoid (CoreArithmeticNs1920 s.s.N ℂ) := ⟨⟨{g | IsMultiplicativeSpectrumPoint s.H Λ g}, fun a b => IsMultiplicativeSpectrumPoint.mul a b fun _ s _ t => Λ.add_mem s t⟩, one.2⟩
  refine ⟨(core_arithmetic_exists_lem_1322 s.hH.1 ℂ).matrix_linear_prop_lem_1686 h, (sup_le (MatrixLinearNs1452.polynomial_rings_le_lem_1844 fun _ _ _ _ => linear_recurrence_eq_lem_772 Λ.zero_mem _) (MatrixLinearNs1452.core_arithmetic_le_lem_1444 fun i _ b _ _ => ?_) : _ ≤ M) h⟩
  have k : IsMultiplicativeSpectrumPoint s.H Λ (ad s.H.L ℂ (Pi.single i 1)) := LinearRecurrenceNs128.ad fun j e => by
    obtain rfl : j = i := by_contra fun c => e (Pi.single_eq_of_ne c _)
    exact b
  exact (IsMultiplicativeSpectrumPoint.add one.2 (k.smul _)).add (IsMultiplicativeSpectrumPoint.smul (M.pow_mem k 2) _)
theorem complex_analytic_eq_lem_168 : IsPolynomialRingsMemPred16 := fun _ _ _ _ _ _ _ h => complex_analytic_eq_lem_812 (complex_analytic_eq_lem_578 h)

end PureShimura.CoreArithmeticNs1968.Q
