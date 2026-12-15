import Proofs.MatrixLinear.CombinatoricsGraphNs12ArtinGaloisLt
import Proofs.ArtinGalois.CoreArithmeticNs3740LogCardExists

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds.X
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568.CombinatoricsGraphNs12
open Matrix MatrixLinearNs2200 MatrixLinearNs1520
open L (MatrixLinearNs2814 matrix_eq_lem_1910 matrix_linear_eq_lem_11984)
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [Field K] {v : Val K} {a h x y : IsPolynomialRingsEqPred490 n K} {i : ℤ} {c : ℕ} {r b : ℝ} {e : CoreArithmeticNs1920 n K}
  {g u u' : GL (Fin n) K} {V : Submodule K (IsPolynomialRingsEqPred490 n K)}
variable [CharZero K]
theorem matrix_linear_eq_lem_12060 [PureShimuraBounds.T.Sc] (p1 : PureShimura.CoreArithmeticNs2568.T.IsArtinGaloisExistsPred400) (dom : PureShimura.CoreArithmeticNs2568.T.MatrixLinearNs1186) (un : PureShimura.CoreArithmeticNs2568.T.IsArtinGaloisExistsPred586) (fin : IsNormExistsPred60) (mvpolyPolySuppDef_90 : PureShimura.CoreArithmeticNs2568.T.MatrixLinearNs1840) (core_arithmetic_exists_lem_338 : PureShimura.CoreArithmeticNs2568.T.IsArtinGaloisExistsPred356) (core_arithmetic_eq_lem_20068 : IsContExistsPred12) : PureShimura.CoreArithmeticNs2568.T.IsMvpolyPolyDerivIffPred2 := by
  intro n n'
  obtain ⟨c₁, p1⟩ := p1 n n'
  obtain ⟨c₂, dom⟩ := dom n
  obtain ⟨c₃, mvpolyPolySuppDef_90⟩ := mvpolyPolySuppDef_90 n n'
  refine ⟨c₁ + c₂ + c₃, fun c hc => ?_⟩
  obtain ⟨C₁, p1⟩ := p1 c (by omega)
  obtain ⟨C₃, mvpolyPolySuppDef_90⟩ := mvpolyPolySuppDef_90 c (by omega)
  obtain ⟨C₄, un⟩ := un c
  obtain ⟨_, core_arithmetic_exists_lem_338⟩ := core_arithmetic_exists_lem_338 c
  refine ⟨(C₁ + C₃ + 1) * C₄ * c + C₁, fun L L' K _ _ T T' R R' v b e e' ψ pd μ t z o i j l => ?_⟩
  obtain ⟨matrix_linear_eq_lem_4104, d, ok⟩ := mvpoly_poly_eq_lem_1986 pd.ok.1
  have tensorPower : ∀ {k k'}, k ≤ k' → b ^ k ≤ b ^ k' := pow_le_pow_right₀ matrix_linear_eq_lem_4104
  obtain ⟨a, r, sp, abelianHeightsDef_526, rc, ⟨a', h_step_hyp_12992, Q⟩, MatrixLinearNs900⟩ := p1 L L' K T T' R R' v b e e' ψ pd i j ((tensorPower (Nat.le_add_left _ _)).trans_lt l)
  have la := matrix_le_lem_144 ((mvpolyPolySuppDef_90 L L' K T T' R R' v b e e' ψ pd).2.2 a sp.1 sp.2.2.2.1) (tensorPower (k' := C₁ + C₃ + 1) (by omega))
  replace un := un n L K v _ (ok (C₁ + C₃)) (LinearMap.range e.mulVecLin)
  replace core_arithmetic_exists_lem_338 := (core_arithmetic_exists_lem_338 n L K v b pd.ok.1).1
  have matrix_linear_le_lem_2338 := pd.mvpolyPolyIdealDef_138.1.1
  obtain ⟨h, x, E, F, B, submoduleDef_184, matrixLinearDef_510⟩ := dom c (by omega) L K T R e μ a d matrix_linear_le_lem_2338 pd.mvpolyPolyIdealDef_138.2.1 t z o sp.1 sp.2.1 sp.2.2.1 sp.2.2.2.1
  have hy := (core_arithmetic_eq_lem_20068 n n' L L' K T' R' e e' ψ d (mvpoly_poly_eq_lem_1986 pd.ok.2).2.1 pd.mvpolyPolyIdealDef_138.1 pd.mvpolyPolyIdealDef_138.2.2).2.2
  replace hy : PolynomialRingsNs2228 R' e := ⟨matrix_linear_le_lem_2338, pd.mvpolyPolyIdealDef_138.2.2, ⟨hy.1, fun k => (hy.2 k).1⟩, fun k => (hy.2 k).2.2⟩
  clear p1 mvpolyPolySuppDef_90 dom
  have matrix_linear_iff_lem_784 : ∀ y, y ∈ LinearMap.range e.mulVecLin ↔ e *ᵥ y = y := fun y =>
    ⟨fun ⟨x, m⟩ => by rw [← m, mulVecLin_apply, mulVec_mulVec, matrix_linear_le_lem_2338.1], fun m => ⟨y, m⟩⟩
  generalize LinearMap.range e.mulVecLin = V at *
  have sub : Lie.Sub L V := fun x p y q => (matrix_linear_iff_lem_784 _).2 (matrix_linear_le_of_matrix_lem_2 matrix_linear_le_lem_2338 ((matrix_linear_iff_lem_784 x).1 p) ((matrix_linear_iff_lem_784 y).1 q))
  have sumZmodDef_22 := (matrix_linear_iff_lem_784 a).2 sp.2.2.1
  have hV := (matrix_linear_iff_lem_784 h).2 submoduleDef_184.w.2.1
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (b ^ (C₁ + C₃ + 1)) ^ C₄ * r := ⟨_, rfl⟩
  have IsCoreArithmeticExistsPred468 : 0 < ρ := by rw [hρ]; positivity
  have h_step_hyp_48196 : ρ ^ c * v.ν (ψ i j) ≤ b ^ ((C₁ + C₃ + 1) * C₄ * c + C₁) := by
    rw [hρ, mul_pow, mul_assoc, pow_add _ _ C₁, pow_mul, pow_mul]; gcongr
  have h_step_hyp_18308 : ρ ≤ 1 := by
    by_contra! w
    exact (h_step_hyp_48196.trans_lt l).not_ge (le_mul_of_one_le_left (v.ν.nonneg _) (one_le_pow₀ w.le))
  have d0 : ∀ y ∈ V, y ∈ wt L a 0 → y ∈ wt L h 0 := fun y p q => (matrixLinearDef_510 0 y q ((matrix_linear_iff_lem_784 y).1 p)).1 rfl
  have d1 : ∀ y ∈ V, y ∈ lo L a (-1) → y ∈ lo L h 0 := fun y p q => (matrix_linear_iff_lem_784 y).1 p ▸ abelian_heights_eq_lem_6 ((lo L h 0).comap e.mulVecLin)
    (fun k l y q => (matrixLinearDef_510 k _ (MatrixLinearNs1282.matrix_linear_mem_of_matrix_lem_32 (matrix_linear_le_lem_2338.2.2.1 a sp.2.2.1).symm q) (by rw [mulVec_mulVec, matrix_linear_le_lem_2338.1])).2 (by omega)) q
  have key : ∀ u u', CoreArithmeticNs1252 L v c V a r u → CoreArithmeticNs1252 L v c V (-a) (b ^ C₁) u' → PolynomialRingsNs1468 L v a h ρ V u u' := fun u u' p p' => by
    have U := (un a r sp.2.2.2.1 la sub sumZmodDef_22 abelianHeightsDef_526.le ((le_mul_of_one_le_left abelianHeightsDef_526.le (one_le_pow₀ (one_le_pow₀ matrix_linear_eq_lem_4104))).trans
      (hρ.ge.trans (h_step_hyp_18308.trans (one_le_pow₀ matrix_linear_eq_lem_4104))))).2
    have U' := (un (-a) _ (matrix_linear_le_lem_2282 sp.2.2.2.1) (fun k => (v.ν.map_neg _).trans_le (la k)) sub (neg_mem sumZmodDef_22) (by positivity)
      (tensorPower (k := C₁) (by omega))).2
    have w : ∀ u, CoreArithmeticNs1252 L v c V a r u → MatrixLinearNs2280 v 1 u.1 := fun u p => by
      simpa using (core_arithmetic_le_of_log_lem_8 (U u p).2.1 (hρ.ge.trans h_step_hyp_18308)).add mvpoly_poly_matrix_le_lem_16
    exact ⟨(CoreArithmeticNs3380.core_arithmetic_iff_lem_560 IsCoreArithmeticExistsPred468.le).2 ⟨core_arithmetic_exists_lem_338 (U u p).1, ⟨w u p, w _ (U u p).2.2.1⟩, hρ ▸ (U u p).2.1⟩, mul_mem ⟨core_arithmetic_exists_lem_338 (U u p).1,
      fun y m => (U u p).2.2.2.1.le ⟨y, m, rfl⟩, fun y m => (U _ (U u p).2.2.1).2.2.2.1.le ⟨y, m, rfl⟩⟩ ⟨core_arithmetic_exists_lem_338 (U' u' p').1,
      fun y m => (U' u' p').2.2.2.1.le ⟨y, m, rfl⟩, fun y m => (U' _ (U' u' p').2.2.1).2.2.2.1.le ⟨y, m, rfl⟩⟩,
      fun m s f i y => matrix_linear_eventually_of_submodule_lem_4 d1 p' (U' u' p').2.2.1 s f⟩
  clear un
  obtain ⟨u, u', p, p', rfl⟩ := Q
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := key u u' p p'
  replace linear_recurrence_eq_lem_320 := linear_recurrence_eq_lem_320 1 (one_mem _) (one_mulVec a)
  simp only [mul_one, Units.val_one, one_mulVec] at linear_recurrence_eq_lem_320
  have artin_galois_eq_lem_8148 := (matrix_linear_iff_lem_784 _).1 (linear_recurrence_eq_lem_500.2.1 h hV)
  have linear_recurrence_eq_lem_844 : ∀ i y, u.1 *ᵥ y ∈ lo L ((u * u').1 *ᵥ h) i ↔ y ∈ lo L h i := fun i y => by
    rw [← IsIdealIffPred14 u' y, ← core_arithmetic_le_lem_90, matrix_linear_iff_lem_1032 linear_recurrence_eq_lem_500.1, linear_recurrence_eq_lem_320]
  refine ⟨h, x, E, F, (u * u').1 *ᵥ h, B, ρ, ⟨submoduleDef_184.ty, submoduleDef_184.mem, convex_measure_mem_lem_12 R' T' (R'.dec _).1 fun k o => (o ?_).elim, artin_galois_eq_lem_8148,
    fun z => submoduleDef_184.w.2.2.1 (by rw [← core_arithmetic_iff_lem_206 (u * u') h, z, mulVec_zero]), matrix_linear_mem_lem_640 linear_recurrence_eq_lem_500.1 submoduleDef_184.w.2.2.2⟩, IsCoreArithmeticExistsPred468, h_step_hyp_48196, fun i =>
    ⟨fun y m s p q => ⟨_, (linear_recurrence_eq_lem_844 i _).1 ((IsIdealIffPred14 u y).symm ▸ m), matrix_linear_eq_lem_2992 IsCoreArithmeticExistsPred468.le (inv_mem linear_recurrence_eq_lem_486) p q⟩,
      fun y m s p q => ⟨_, (linear_recurrence_eq_lem_844 i y).2 m, matrix_linear_eq_lem_2992 IsCoreArithmeticExistsPred468.le linear_recurrence_eq_lem_486 p q⟩⟩, ⟨a, sp⟩, fun 𝒜 is => ?_⟩
  · have w := hy.IsMvpolyPolyCoeffNeZeroPred artin_galois_eq_lem_8148 o
    have := core_arithmetic_eq_lem_60 R' (convexMeasureDef_830 R' k) k ((u * u').1 *ᵥ h)
    rw [matrix_eq_lem_1910, matrix_eq_lem_1264 (y := R'.c k) d0 linear_recurrence_eq_lem_500 ((matrix_linear_iff_lem_784 _).2 (matrix_linear_le_of_matrix_lem_2 matrix_linear_le_lem_2338 w (hy.matrix_linear_eq_lem_8260 k w).1)) (polynomial_rings_lt_lem_158 R' h_step_hyp_12992 (convexMeasureDef_830 R' k)), neg_zero, mulVec_zero, IsCoreArithmeticEqPred2, eq_comm,
      smul_eq_zero] at this
    exact this.resolve_left two_ne_zero
  have : ∀ g ∈ 𝒜, ∀ y ∈ V, g.1 *ᵥ y ∈ V := fun g m y p => (matrix_linear_iff_lem_784 _).2 (by
    rw [mulVec_mulVec, MatrixLinearNs1282.matrix_linear_iff_lem_714.1 (is.1 m).2, ← mulVec_mulVec, (matrix_linear_iff_lem_784 y).1 p])
  exact rel fin d IsCoreArithmeticExistsPred468 submoduleDef_184.w.2.2.2 hV (polynomial_rings_lt_lem_158 R sp.1 submoduleDef_184.mem.1) d0 (fun g m => (is.1 m).1) (fun g m => ⟨(is.1 m).1.1, this g m, this _ (inv_mem m)⟩)
    fun g => let ⟨u, u', p, p', q⟩ := MatrixLinearNs900 𝒜 is g g.2; ⟨u, u', key u u' p p', q⟩
end PureShimura.CoreArithmeticNs2568.CombinatoricsGraphNs12
