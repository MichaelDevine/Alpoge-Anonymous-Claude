import Proofs.SchemesCurves.AbelianHeightsNs490ComputableAbsExists
import Proofs.MatrixLinear.AbelianHeightsNs490MvpolyPolyDeriv
import Proofs.CoreArithmetic.BDetNeZero
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticExistsPart5
import Proofs.ComplexAnalytic.QMatrixAbsNe
import Proofs.PolynomialRings.QSumNeZero

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1968.AbelianHeightsNs490
open Matrix PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3984 PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402 PureShimura.CoreArithmeticNs1734.K Filter Topology
open PureShimura.CoreArithmeticNs1734.A hiding core_arithmetic_le_lem_4040
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem)
open PolynomialRingsNs1684 (matrixMatrixDef_106)
open MvPolynomial (eval aeval vanishingIdeal)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p d N : ℕ} {β : CoreArithmeticNs1920 D.n ℚ} {U : MatrixLinearNs1520 D.n} {y : IsPolynomialRingsEqPred490 D.n ℝ}

theorem IsAbsPropPred2 {n : ℕ} (B : CoreArithmeticNs1920 n ℤ) (a : IsPolynomialRingsEqPred490 n ℤ) : matrixMatrixDef_106 B *ᵥ submoduleDef_248 a = submoduleDef_248 (B *ᵥ a) := funext fun i => ((Int.castRingHom ℚ).map_mulVec B a i).symm
theorem den [Fact p.Prime] (h3 : 3 < p) {v} (h : D.MatrixLinearNs80 U N v) (u : ArtinGaloisNs3002 D D d β) (c : d.Coprime p) {η} (g : η ∈ MatrixLinearNs806 D p)
    (k : matrix_linear_prop_lem_860 p β * η ∈ matrix_linear_exists_lem_1216 D p 3) (s : ∀ a ∈ U, η *ᵥ coreArithmeticDef_2748 p a ∈ Submodule.span (PolynomialRingsNs402 p) (coreArithmeticDef_2748 p '' (U : Set (IsPolynomialRingsEqPred490 D.n ℚ)))) :
    D.SchemesCurvesNs30 (U.map β.mulVecLin) N := by
  have n0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h.1.ne'
  obtain ⟨π, hπ⟩ : ∃ π, (N : ℚ) • π = matrixMatrixDef_106 v := ⟨_, smul_inv_smul₀ n0 _⟩
  have e1 : ∀ j, submoduleDef_248 (Pi.single j 1 : IsPolynomialRingsEqPred490 D.n ℤ) = Pi.single j 1 := fun j => funext fun i => by simp [submoduleDef_248, Pi.single_apply]
  have p0 := fun j => h.2 (Pi.single j 1)
  simp only [← IsAbsPropPred2, ← hπ, e1, smul_mulVec, ← smul_sub, smul_dotProduct, smul_eq_zero_iff_right n0, U.smul_mem_iff n0] at p0
  have p1 : ∀ a, π *ᵥ a ∈ U := fun a => by
    rw [pi_eq_sum_univ' a, mulVec_sum]
    exact sum_mem fun j _ => by rw [mulVec_smul]; exact U.smul_mem _ (p0 j).1
  have p2 : ∀ x ∈ U, πᵀ *ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ x = matrix_linear_mem_lem_2370 D.L ℚ *ᵥ x := fun x m => funext fun j => by
    have := (p0 j).2 x m
    rw [sub_dotProduct, sub_eq_zero, single_one_dotProduct, mulVec_single_one] at this
    exact this.symm
  have det_eq_lem_170 := (L.det_ne_zero_lem_14 (R := ℚ) D.mem).isUnit
  have core_arithmetic_ne_zero_lem_70 : πᵀ * (matrix_linear_mem_lem_2370 D.L ℚ * π) = matrix_linear_mem_lem_2370 D.L ℚ * π := mulVec_injective (funext fun a => by simp only [← mulVec_mulVec, p2 _ (p1 a)])
  have matrix_linear_le_lem_512 : πᵀ * matrix_linear_mem_lem_2370 D.L ℚ = matrix_linear_mem_lem_2370 D.L ℚ * π := by
    have := congrArg transpose core_arithmetic_ne_zero_lem_70
    rw [transpose_mul, transpose_mul, transpose_transpose, L.matrix_eq_zero_lem_248, mul_assoc] at this
    exact this.symm.trans core_arithmetic_ne_zero_lem_70
  have core_arithmetic_iff_lem_736 : ∀ x ∈ U, π *ᵥ x = x := fun x m => mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 det_eq_lem_170) (by
    rw [mulVec_mulVec, ← matrix_linear_le_lem_512, ← mulVec_mulVec, p2 x m])
  have matrix_linear_eq_lem_6312 : matrix_linear_mem_lem_2370 D.L (PolynomialRingsNs402 p) = matrix_linear_prop_lem_860 p (matrix_linear_mem_lem_2370 D.L ℚ) := Matrix.ext fun _ _ => (map_intCast (coeff_sum_mem_lem_80 p) _).symm
  have r := core_arithmetic_mem_lem_406 h3 g
  have q := matrix_linear_iff_of_submodule_lem_24 (K := matrix_linear_prop_lem_860 p (matrix_linear_mem_lem_2370 D.L ℚ)) (v := matrix_linear_prop_lem_860 p π) ((coeff_sum_mem_lem_80 p).map_det (matrix_linear_mem_lem_2370 D.L ℚ) ▸ det_eq_lem_170.map (coeff_sum_mem_lem_80 p) :) ((matrix_eq_lem_1392 πᵀ _).symm.trans (by rw [matrix_linear_le_lem_512, matrix_eq_lem_1392]))
    (by rw [← matrix_linear_eq_lem_6312]; nth_rw 2 [← L.MatrixLinearNs2814.matrix_linear_mem_lem_2370 (B.core_arithmetic_eq_lem_15986 h3 g).2 r]; rw [mul_assoc _ η, r, mul_one]) (core_arithmetic_mem_lem_1310 h3 g)
    ((matrix_eq_lem_1392 _ _).symm.trans (congrArg _ (mulVec_injective (funext fun a => (mulVec_mulVec _ _ _).symm.trans (core_arithmetic_iff_lem_736 _ (p1 a))))))
    (Matrix.ext_of_mulVec_single fun j => by
      rw [show (Pi.single j 1 : IsPolynomialRingsEqPred490 D.n (PolynomialRingsNs402 p)) = coreArithmeticDef_2748 p (Pi.single j 1) from funext fun i =>
        (Pi.apply_single (fun _ => coeff_sum_mem_lem_80 p) (fun _ => map_zero _) j 1 i).trans (by rw [map_one]) |>.symm]
      simp only [← mulVec_mulVec, core_arithmetic_eq_lem_22026]
      exact Submodule.span_le (p := LinearMap.eqLocus (matrix_linear_prop_lem_860 p π).mulVecLin .id).2 (Set.forall_mem_image.2 fun x m =>
        (core_arithmetic_eq_lem_22026 π x).trans (congrArg _ (core_arithmetic_iff_lem_736 x m))) (s _ (p1 _)))
  obtain ⟨d0, i, hm, -, ⟨A, a⟩, A', a'⟩ := complex_analytic_iff_lem_66.1 u
  have z : matrixMatrixDef_106 (A * v * A') = ((d * d : ℕ) : ℚ) • (β * matrixMatrixDef_106 v * β⁻¹) := by
    rw [matrix_eq_lem_1324, matrix_eq_lem_1324, a, a', smul_mul_assoc, smul_mul_smul_comm, Nat.cast_mul]
  obtain ⟨B', b⟩ := core_arithmetic_exists_of_coprime_lem combinatorics_graph_prop_lem_2 (mul_pos d0 d0) z (Nat.lt_pow_self (combinatorics_graph_prop_lem_2 (p := p)).one_lt).le fun l => by
    have := ((K.core_arithmetic_mem_lem_518 (q := l) k).polynomial_rings_eq_of_matrix_lem_20 (core_arithmetic_eq_lem_18032 v)).polynomial_rings_eq_of_matrix_lem_20 (core_arithmetic_iff_lem_468.1 k.2.2 l)
    have w : η * matrix_linear_prop_lem_860 p (PolynomialRingsNs1684.matrixMatrixDef_106 v) * η⁻¹ = matrix_linear_prop_lem_860 p (PolynomialRingsNs1684.matrixMatrixDef_106 v) := by
      rw [← hπ, Nat.cast_smul_eq_nsmul, matrix_eq_lem_796, map_nsmul, mul_smul_comm, smul_mul_assoc, ← matrix_eq_lem_796, q]
    rwa [Matrix.mul_inv_rev, ← mul_assoc, mul_assoc _ η, mul_assoc (matrix_linear_prop_lem_860 p β), w, norm_lt_lem_98 u, ← matrix_eq_lem_1392, ← matrix_eq_lem_1392] at this
  obtain ⟨m, n, e⟩ := Nat.isCoprime_iff_coprime.2 ((c.mul_left c).pow_right (d * d))
  obtain ⟨B, b⟩ : ∃ B, matrixMatrixDef_106 B = β * matrixMatrixDef_106 v * β⁻¹ := ⟨m • (A * v * A') + n • B', by
    rw [show matrixMatrixDef_106 (m • (A * v * A') + n • B') = (m : ℚ) • matrixMatrixDef_106 (A * v * A') + (n : ℚ) • matrixMatrixDef_106 B' from Matrix.ext fun _ _ => by
        simp only [matrixMatrixDef_106, map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul], z, b,
      smul_smul, smul_smul, ← add_smul, show (m : ℚ) * _ + n * _ = 1 by exact_mod_cast e, one_smul]⟩
  refine ⟨h.1, fun a => ⟨B *ᵥ a, ?_⟩⟩
  rw [← IsAbsPropPred2, b, ← hπ, ← mulVec_mulVec, ← mulVec_mulVec, smul_mulVec]
  refine ⟨⟨_, U.smul_mem _ (p1 _), rfl⟩, ?_⟩
  rintro _ ⟨x, m, rfl⟩
  nth_rw 1 [← one_mulVec (submoduleDef_248 a)]
  rw [← i, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_sub, ← vecMul_transpose, ← dotProduct_mulVec, mulVecLin_apply, mulVec_mulVec x,
    mulVec_mulVec x, ← mul_assoc, L.MatrixLinearNs2814.matrix_linear_mem_lem_2370 hm.1 i, ← smul_sub, smul_dotProduct, sub_dotProduct, ← vecMul_transpose π, ← dotProduct_mulVec,
    p2 x m, sub_self, smul_zero]
theorem matrix_linear_eq_lem_10468 (h : D.ConvexMeasureNs1540 U y) : D.submoduleAbsDef U y = D.submoduleAbsDef U 0 := Set.ext fun x => and_congr_right fun _ => by
  rw [sub_zero]; exact (matrixLinearDef_666 U).sub_mem_iff_left h.2.2
variable (C U) in
def CoreArithmeticNs1934 (v : Fin (C.r 3) → ℂ) : Prop := ∀ F ∈ vanishingIdeal ℂ (AbelianHeightsNs16.combinatoricsGraphDef_36 (fun _ => 1) (C.θ 3) (D.submoduleAbsDef U 0)), ∀ s : ℂ, s ≠ 0 → eval (s • v) F = 0
theorem abs_mem_lem_212 {σ τ : Type} (x : τ → ℂ) (g : σ → MvPolynomial τ ℂ) (P) : eval x (aeval g P) = eval (fun k => eval x (g k)) P :=
  DFunLike.congr_fun (MvPolynomial.ringHom_ext (f := (eval x).comp (aeval g : _ →ₐ[ℂ] _).toRingHom) (by simp) (by simp)) P
theorem witt_subspace_eq_lem_578 {ι κ : Type} {n : ℕ} (ε : Option (Option ι) ≃ Fin (n + 1)) {S : Set (κ → ℂ)} (h : AbelianHeightsNs16.PolynomialRingsNs2058 S n) (i) (I : Option ι → κ) :
    ∃ R : MvPolynomial (Option ι) ℂ, R ≠ 0 ∧ ∀ v : κ → ℂ, v i ≠ 0 → (∀ F ∈ vanishingIdeal ℂ S, ∀ s : ℂ, s ≠ 0 → eval (s • v) F = 0) →
      eval (fun j => v (I j) / v i) R = 0 := by
  obtain ⟨R, abelianHeightsDef_526, r⟩ := h fun k => .X ((ε.symm k).elim i I)
  obtain ⟨w, hw⟩ : ∃ w, eval w (R * .X (ε none)) ≠ 0 := not_forall.1 fun h => mul_ne_zero abelianHeightsDef_526 (MvPolynomial.X_ne_zero (ε none))
    (MvPolynomial.funext fun w => by rw [h w, map_zero])
  rw [map_mul, MvPolynomial.eval_X, mul_ne_zero_iff] at hw
  refine ⟨aeval (fun k => (.C (w (ε none)) * (ε.symm k).elim 1 .X : MvPolynomial (Option ι) ℂ)) R, fun z => hw.1 ?_, fun v v0 z => ?_⟩
  · have := congrArg (eval fun j => w (ε (some j)) / w (ε none)) z
    rw [abs_mem_lem_212, map_zero] at this
    refine (congrArg (eval · R) (funext fun k => ?_)).trans this
    obtain ⟨_ | k, rfl⟩ := ε.surjective k <;> simp [mul_div_cancel₀ _ hw.2]
  · have := z _ r _ (div_ne_zero hw.2 v0)
    rw [abs_mem_lem_212] at this
    rw [abs_mem_lem_212]
    refine (congrArg (eval · R) (funext fun k => ?_)).trans this
    obtain ⟨_ | k, rfl⟩ := ε.surjective k <;> simp [v0, div_mul_eq_mul_div, mul_div_assoc]
theorem rel (rk : AbelianHeightsNs16.IsComplexAnalyticEqPred316) {ι : Type} [Fintype ι] (i) (I : Option ι → Fin (C.r 3)) (U) : ∃ R : MvPolynomial (Option ι) ℂ, R ≠ 0 ∧
    ∀ y, D.ConvexMeasureNs1540 U y → D.finrankDef_12 U y = Nat.card ι → ∀ v, v i ≠ 0 → CoreArithmeticNs1934 C U v → eval (fun j => v (I j) / v i) R = 0 := by
  by_cases h : ∃ y, D.ConvexMeasureNs1540 U y ∧ D.finrankDef_12 U y = Nat.card ι
  · obtain ⟨y, a, b⟩ := h
    have r := rk D 3 _ (C.θ 3) _ three_pos dvd_rfl (C.base 3 three_pos dvd_rfl).1 U y (L.abelian_heights_eq_lem_404 a)
    rw [matrix_linear_eq_lem_10468 a] at r
    exact (witt_subspace_eq_lem_578 (Fintype.equivFinOfCardEq (by simp [b])) r i I).imp fun R u => ⟨u.1, fun _ _ _ => u.2⟩
  · exact ⟨1, one_ne_zero, fun y a b => (h ⟨y, a, b⟩).elim⟩
theorem artin_galois_exists_lem_8 {e : Loc p} {Λ} {Z₀ : IsPolynomialRingsEqPred490 e.s.N e.w.V} (l : AbelianHeightsNs112 e.H e.μ Λ Z₀) {t : e.w.V} (t0 : t ≠ 0) (P : MvPolynomial _ ℂ)
    (h : ∀ Z, AbelianHeightsNs112 e.H e.μ Λ Z → (∀ i, t ∣ Z i - Z₀ i) → eval (e.w.V.subtype ∘ Z) P = 0) (Z) (z : AbelianHeightsNs112 e.H e.μ Λ Z) : eval Z P = 0 := by
  have ev : ∀ s, (aeval (fun i => Polynomial.C (Z₀ i : ℂ) + Polynomial.C (Z i - Z₀ i) * .X) P).eval s =
      eval (fun i => Z₀ i + (Z i - Z₀ i) * s) P := fun s => DFunLike.congr_fun (MvPolynomial.ringHom_ext
    (f := (Polynomial.evalRingHom s).comp (aeval _ : _ →ₐ[ℂ] _).toRingHom) (by simp) (by simp)) P
  obtain ⟨j, hj⟩ := Q.complex_analytic_exists_lem_32 e (fun i => Z i - Z₀ i) one_pos
  have := ev 1
  rw [Polynomial.eq_zero_of_infinite_isRoot _ (Set.infinite_of_injective_forall_mem (f := fun k : ℕ => (t : ℂ) * p ^ j * k)
    (fun _ _ q => Nat.cast_injective (mul_left_cancel₀ (mul_ne_zero (fun u => t0 (Subtype.ext u)) (pow_ne_zero j
      (Nat.cast_ne_zero.2 e.v.hp.1.ne_zero))) q)) fun k => (ev _).trans (Eq.trans (congrArg (eval · P) (funext fun i => ?_))
      (h (fun i => Z₀ i + t * (k * ⟨_, (e.matrixDetDef_36 _).2 (hj i)⟩)) (fun i n => by_contra fun m => n (Subtype.ext ?_)) fun i => by simp)))] at this
  · simpa using this.symm
  · simp
    ring
  · simp [show Z₀ i = 0 from by_contra fun u => m (l i u), show Z i = 0 from by_contra fun u => m (z i u)]

theorem IsCoreArithmeticEqPred2 (core_arithmetic_eq_lem_12542 : ArtinGaloisStruct616) {e : Loc p} (v : MatrixLinearNs1720 p e.w.V) (γ : ArtinGaloisNs636 e.H e.μ e.w.V) (Λ : MatrixLinearNs1452.ArtinGaloisFramesNs e.l) {κ : Type} [Fintype κ]
    (G : κ → MvPowerSeries (Fin e.s.m) e.w.V) (i : Function.Injective (of fun a k => (MvPowerSeries.coeff (Finsupp.single k 1) (G a)).1).mulVec)
    (M : ℕ → CoreArithmeticNs1920 e.s.N e.w.V) (a : ∀ n, IsArtinGaloisNeZeroPred6 e.H ⊤ (1 + (p : e.w.V) ^ (n + 2) • M n))
    (r : ∀ I : Option {k // e.H.wt (e.s.low k).1 ∈ Λ} → κ, ∃ R : MvPolynomial _ ℂ, R ≠ 0 ∧ ∀ n Z (ev : _ →ₐ[e.w.V] e.w.V),
      AbelianHeightsNs112 e.H e.μ Λ Z → (∀ i, (p : e.w.V) ^ 2 ∣ Z i) → CoreArithmeticNs3732 e.H e.μ (ex e.H (-IsCoreArithmeticEqPred10 e fun k => p * ev (.X k)) *
        (1 + (p : e.w.V) ^ (n + 2) • M n) * ex e.H Z) → eval (fun j => (ev (G (I j))).1) R = 0) :
    ∃ n n', n < n' ∧ ∃ Z₀ t, AbelianHeightsNs112 e.H e.μ Λ Z₀ ∧ t ≠ 0 ∧ ∀ Z, AbelianHeightsNs112 e.H e.μ Λ Z → (∀ i, t ∣ Z i - Z₀ i) → ∃ Z' W, AbelianHeightsNs112 e.H e.μ Λ Z' ∧
      AbelianHeightsNs112 e.H e.μ ⊤ W ∧ CoreArithmeticNs3732 e.H e.μ (ex e.H (-W) * (1 + (p : e.w.V) ^ (n + 2) • M n) * ex e.H Z) ∧
        CoreArithmeticNs3732 e.H e.μ (ex e.H (-W) * (1 + (p : e.w.V) ^ (n' + 2) • M n') * ex e.H Z') := by
  classical
  obtain ⟨_, j, hj⟩ := e.cp
  obtain ⟨ω, hω⟩ : ∃ ω : e.w.V →+* ℂ_[p], ∀ a, ω a = j a := ⟨j.toRingHom.comp e.w.V.subtype, fun _ => rfl⟩
  have h_norm_hyp_24 : ∀ a, ‖ω a‖ = e.v.ν a := fun a => by rw [hω, hj]
  have h_inj_hyp_50 : Function.Injective ω := fun a b h => Subtype.ext (j.injective (by rwa [← hω, ← hω]))
  obtain ⟨τ, h_le_hyp_8912⟩ := h_inj_hyp_50.hasLeftInverse
  have h_le_hyp_5996 : ∀ a, ‖a‖ ≤ 1 → ω (τ a) = a := fun a h => by
    obtain ⟨a, rfl⟩ := j.surjective a
    lift a to e.w.V using (e.matrixDetDef_36 a).2 (hj a ▸ h)
    rw [← hω, h_le_hyp_8912]
  have h_lt_hyp_930 : τ 0 = 0 := map_zero ω ▸ h_le_hyp_8912 0
  have h_eq_hyp_1000 : ∀ {ι : Type} [Fintype ι] (w w' : ι → ℂ_[p]), ‖w‖ ≤ 1 → ‖w'‖ ≤ 1 → ∀ k, e.v.ν (τ (w k) - τ (w' k) : e.w.V) ≤ ‖w - w'‖ :=
    fun w w' h h' k => by
      rw [← h_norm_hyp_24, map_sub, h_le_hyp_5996 _ ((norm_le_pi_norm w k).trans h), h_le_hyp_5996 _ ((norm_le_pi_norm w' k).trans h')]
      exact norm_le_pi_norm (w - w') k
  obtain ⟨ev, e1, e2⟩ := submodule_abs_mem_lem_20 v e.s.m
  choose ζ W h using fun n => matrix_linear_prop_lem_2 v γ (dvd_pow_self (p : e.w.V) (n + 1).succ_ne_zero) (a n) Λ
  obtain ⟨L, L1, L2⟩ : ∃ L : ({k // e.H.wt (e.s.low k).1 ∈ Λ} → ℂ_[p]) × ({k // e.H.wt (e.s.low k).1 ∉ Λ} → ℂ_[p]) →L[ℂ_[p]]
      Fin e.s.m → ℂ_[p], (∀ {w k} m, L w k = w.1 ⟨k, m⟩) ∧ ∀ {w k} m, L w k = w.2 ⟨k, m⟩ :=
    ⟨.pi fun k => if m : e.H.wt (e.s.low k).1 ∈ Λ then .comp (.proj (⟨k, m⟩ : {k // e.H.wt (e.s.low k).1 ∈ Λ})) (.fst _ _ _)
      else .comp (.proj (⟨k, m⟩ : {k // e.H.wt (e.s.low k).1 ∉ Λ})) (.snd _ _ _),
      fun m => by rw [ContinuousLinearMap.pi_apply, dif_pos m]; rfl,
      fun m => by rw [ContinuousLinearMap.pi_apply, dif_neg m]; rfl⟩
  obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ : ∃ z : _ → IsPolynomialRingsEqPred490 e.s.N e.w.V, (∀ x, AbelianHeightsNs112 e.H e.μ Λ (z x)) ∧ ∀ x, z x = IsCoreArithmeticEqPred10 e fun k => p ^ 2 * τ (L (x, 0) k) :=
    ⟨_, fun x => matrix_linear_eq_lem_11822 fun k n => by_contra fun m => n (by rw [show L (x, 0) k = 0 from L2 m, h_lt_hyp_930, mul_zero]), fun _ => rfl⟩
  choose c hc using fun n x k => ((h n _ (matrix_linear_mem_lem_1776 x)).2.2.2.1 (e.s.low k).1).2.1
  have p2 := pow_ne_zero 2 (tensorLiouvilleDef_20 (e := e))
  have key : ∀ n x, (IsCoreArithmeticEqPred10 e fun k => p * (p * τ (L (x, fun k => ω (p ^ n * c n x k.1)) k))) = W n (z x) := fun n x =>
    matrix_linear_lt_lem_174 (h n _ (matrix_linear_mem_lem_1776 x)).2.1 fun k => by
      by_cases m : e.H.wt (e.s.low k).1 ∈ Λ
      · rw [((h n _ (matrix_linear_mem_lem_1776 x)).2.2.2.1 _).1 m, matrix_linear_ne_zero_lem_38, matrix_linear_ne_zero_lem_178, sq, mul_assoc]
        exact congrArg (fun a => _ * (_ * τ a)) ((L1 m).trans (L1 (w := (x, 0)) m).symm)
      · rw [L2 m]
        dsimp only
        rw [h_le_hyp_8912, eq_add_of_sub_eq (hc n x k), matrix_linear_ne_zero_lem_38, matrix_linear_ne_zero_lem_178,
          show L (x, 0) k = 0 from L2 m, h_lt_hyp_930]
        ring
  have sum_prop_of_coeff_lem : ∀ t x x', (∀ k, t ∣ τ (x k) - τ (x' k)) → ∀ i, (p : e.w.V) ^ 2 * t ∣ z x i - z x' i := fun t x x' u => by
    rw [matrix_linear_ne_zero_lem_38, matrix_linear_ne_zero_lem_38]
    refine ideal_exists_lem_12 fun k => mul_sub ((p : e.w.V) ^ 2) _ _ ▸ mul_dvd_mul_left _ ?_
    by_cases m : e.H.wt (e.s.low k).1 ∈ Λ
    · rw [show L (x, 0) k = x ⟨k, m⟩ from L1 m, show L (x', 0) k = x' ⟨k, m⟩ from L1 m]
      exact u _
    · rw [show L (x, 0) k = L (x', 0) k from (L2 m).trans (L2 (w := (x', 0)) m).symm, sub_self]
      exact dvd_zero t
  have polynomial_rings_exists_of_coeff_lem_6 : ‖ω p‖ < 1 := (h_norm_hyp_24 _).trans_lt (val_le_of_mvpoly_poly_lem.trans_lt (submoduleAbsDef_2 (e := e)))
  have sd : HasStrictFDerivAt (fun w a => ω (ev (τ ∘ w) (G a))) (LinearMap.toContinuousLinearMap (of fun a k =>
      ω (p * MvPowerSeries.coeff (Finsupp.single k 1) (G a))).mulVecLin) (L 0) := by
    rw [map_zero, hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c c0
    filter_upwards [Metric.closedBall_mem_nhds (0, 0) (lt_min c0 one_pos)] with w m
    obtain ⟨m1, log_sum_prod_exists_lem⟩ := max_le_iff.1 (show max ‖w.1‖ ‖w.2‖ ≤ _ from mem_closedBall_zero_iff.1 m)
    rw [le_min_iff] at m1 log_sum_prod_exists_lem
    have n := fun w m k => h_eq_hyp_1000 (ι := Fin e.s.m) w 0 m (norm_zero.trans_le one_pos.le) k
    simp only [Pi.zero_apply, h_lt_hyp_930, sub_zero] at n
    obtain ⟨ρ, h_step_hyp_18308, matrix_linear_eq_zero_lem_828⟩ := absDef (f := Sum.elim (τ ∘ w.1) (τ ∘ w.2)) c0.le (Sum.forall.2 ⟨fun k => (n _ m1.2 k).trans m1.1,
      fun k => (n _ log_sum_prod_exists_lem.2 k).trans log_sum_prod_exists_lem.1⟩)
    obtain ⟨t, t1, t2⟩ := absDef (norm_nonneg _) (h_eq_hyp_1000 _ _ m1.2 log_sum_prod_exists_lem.2)
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => le_trans (Eq.trans_le ?_ (polynomial_rings_iff_of_mvpoly_poly_lem_2.1 (e2 (G a) ρ t (τ ∘ w.1) (τ ∘ w.2)
      fun k => ⟨matrix_linear_eq_zero_lem_828 (.inl k), matrix_linear_eq_zero_lem_828 (.inr k), t2 k⟩))) ((map_mul e.v.ν ρ.1 t).trans_le (mul_le_mul h_step_hyp_18308 t1 (e.v.ν.nonneg _) c0.le))
    rw [← h_norm_hyp_24, map_sub ω, map_sub ω, map_sum ω]
    refine congrArg (fun s => ‖ω (ev (τ ∘ w.1) (G a)) - ω (ev (τ ∘ w.2) (G a)) - s‖) (show ∑ k, ω (p * MvPowerSeries.coeff
      (Finsupp.single k 1) (G a)) * (w.1 k - w.2 k) = _ from Finset.sum_congr rfl fun k _ => ?_)
    exact (by
      rw [map_mul ω _ (_ - _), map_sub, Function.comp_apply, Function.comp_apply, h_le_hyp_5996 _ ((norm_le_pi_norm _ k).trans m1.2),
        h_le_hyp_5996 _ ((norm_le_pi_norm _ k).trans log_sum_prod_exists_lem.2)])
  have mvpolyPolyAbsDef_78 : Function.Injective (of fun a k => ω (p * MvPowerSeries.coeff (Finsupp.single k 1) (G a))).mulVecLin :=
    (injective_iff_map_eq_zero _).2 fun w u => by
      have : j.symm ∘ w = 0 := i (funext fun a => j.injective (mul_left_cancel₀ ((h_inj_hyp_50.ne_iff' (map_zero ω)).2 tensorLiouvilleDef_20) (by
        have := congrFun u a
        simp only [mulVecLin_apply, mulVec, dotProduct, of_apply, map_mul, mul_assoc, ← Finset.mul_sum, hω (MvPowerSeries.coeff _ _)] at this
        simpa only [mulVec, dotProduct, of_apply, map_sum, map_mul, Function.comp_apply, RingEquiv.apply_symm_apply, Pi.zero_apply,
          mul_zero, map_zero, Finset.sum_const_zero] using this)))
      exact funext fun k => j.symm.injective ((congrFun this k).trans (map_zero _).symm)
  have iL : Function.Injective L := fun a b u => Prod.ext (funext fun k => (L1 k.2).symm.trans ((congrFun u k).trans (L1 k.2)))
    (funext fun k => (L2 k.2).symm.trans ((congrFun u k).trans (L2 k.2)))
  obtain ⟨φ, hφ⟩ : ∃ φ : ℕ → _ → {k // e.H.wt (e.s.low k).1 ∉ Λ} → ℂ_[p], ∀ n x, φ n x = fun k => ω (p ^ n * c n x k.1) :=
    ⟨_, fun _ _ => rfl⟩
  simp only [← hφ] at key
  have lp : ∀ n, LipschitzOnWith (‖ω p‖₊ ^ n) (φ n) (Metric.ball 0 1) := fun n => lipschitzOnWith_iff_dist_le_mul.2 fun x m x' m' => by
    obtain ⟨t, t1, t2⟩ := absDef (norm_nonneg _) (h_eq_hyp_1000 _ _ (mem_ball_zero_iff.1 m).le (mem_ball_zero_iff.1 m').le)
    rw [dist_eq_norm, dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
    have := ((h n _ (matrix_linear_mem_lem_1776 x)).2.2.2.2 _ _ (matrix_linear_mem_lem_1776 x')).1 (sum_prop_of_coeff_lem t x x' t2) (e.s.low k).1
    rw [Pi.sub_apply, hc, hc, ← mul_sub, mul_dvd_mul_iff_left (pow_ne_zero _ tensorLiouvilleDef_20)] at this
    rw [Pi.sub_apply, hφ, hφ, ← map_sub, ← mul_sub, map_mul, map_pow, norm_mul, norm_pow, h_norm_hyp_24 (_ - _)]
    exact mul_le_mul_of_nonneg_left ((polynomial_rings_iff_of_mvpoly_poly_lem_2.1 ((dvd_mul_left t _).trans this)).trans t1) (by positivity)
  have convexMeasureDef_642 : ∀ n, ‖φ n 0‖ ≤ (‖ω p‖₊ ^ n : NNReal) := fun n => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => by
    simp only [hφ]
    rw [map_mul, map_pow, norm_mul, norm_pow, h_norm_hyp_24 (c _ _ _)]
    exact mul_le_of_le_one_right (by positivity) (matrix_linear_ne_zero_lem_16 _)
  have matrix_linear_iff_lem_120 : ∀ I : Option {k // e.H.wt (e.s.low k).1 ∈ Λ} → κ, ∃ R : MvPolynomial _ ℂ_[p], R ≠ 0 ∧ ∀ n, ∀ x ∈ Metric.ball 0 (1 : ℝ),
      eval ((fun a => ω (ev (τ ∘ L (x, φ n x)) (G a))) ∘ I) R = 0 := fun I => (r I).elim fun R u =>
    ⟨R.map j.toRingHom, ((MvPolynomial.map_injective j.toRingHom j.injective).ne_iff' (map_zero _)).2 u.1, fun n x _ => by
      have := congrArg j.toRingHom (u.2 n _ (ev (τ ∘ L (x, φ n x))) (h n _ (matrix_linear_mem_lem_1776 x)).1 (fun i => by
        have := ideal_exists_lem_12 (e := e) (w' := 0) (w := fun k => p ^ 2 * τ (L (x, 0) k)) (t := p ^ 2) (fun k => by simp) i
        rw [← matrix_linear_ne_zero_lem_38, show IsCoreArithmeticEqPred10 e (0 : Fin e.s.m → e.w.V) = 0 by simp [IsCoreArithmeticEqPred10], Pi.zero_apply, sub_zero] at this
        exact sub_add_cancel (ζ n (z x) i) (z x i) ▸ dvd_add ((pow_dvd_pow _ (by omega)).trans ((h n _ (matrix_linear_mem_lem_1776 x)).2.2.2.1 i).2.2) this)
        (by simp only [e1, Function.comp_apply, key]; exact (h n _ (matrix_linear_mem_lem_1776 x)).2.2.1))
      rw [MvPolynomial.map_eval, map_zero] at this
      exact (congrArg (eval · _) (funext fun a => hω _)).trans this⟩
  have pi : ∃ n n', n ≠ n' ∧ ∃ x ∈ Metric.ball 0 (1 : ℝ), φ n =ᶠ[𝓝 x] φ n' := core_arithmetic_eq_lem_12542 ℂ_[p] _ _ κ _ _ φ _ 1 one_pos
    (sd.comp 0 L.hasStrictFDerivAt) (mvpolyPolyAbsDef_78.comp iL) (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one polynomial_rings_exists_of_coeff_lem_6) (fun n => ⟨lp n, convexMeasureDef_642 n⟩) matrix_linear_iff_lem_120
  obtain ⟨n, n', ne, x, x1, core_arithmetic_le_lem_5742⟩ := pi
  wlog l : n < n' generalizing n n'
  · exact this n' n ne.symm core_arithmetic_le_lem_5742.symm (by omega)
  obtain ⟨δ, δ0, h_step_hyp_59176⟩ := Metric.eventually_nhds_iff.1 core_arithmetic_le_lem_5742
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one δ0 polynomial_rings_exists_of_coeff_lem_6
  refine ⟨n, n', l, _, p ^ 2 * p ^ k, (h n _ (matrix_linear_mem_lem_1776 x)).1, mul_ne_zero p2 (pow_ne_zero k tensorLiouvilleDef_20), fun Z l d => ?_⟩
  obtain ⟨y, core_arithmetic_le_lem_1694, rfl, y2⟩ := ((h n _ (matrix_linear_mem_lem_1776 x)).2.2.2.2 _ Z l).2 d
  choose b hb using y2
  have matrixDef_400 : ∃ x', z x' = y ∧ dist x' x < δ := ⟨fun q => ω (τ (x q) + p ^ k * b (e.s.low q).1), (matrix_linear_ne_zero_lem_38 _).trans (matrix_linear_lt_lem_174 core_arithmetic_le_lem_1694 fun q => by
    by_cases m : e.H.wt (e.s.low q).1 ∈ Λ
    · rw [eq_add_of_sub_eq (hb _), matrix_linear_ne_zero_lem_38, matrix_linear_ne_zero_lem_178, L1 m, L1 m]
      dsimp only
      rw [h_le_hyp_8912]
      ring
    · rw [L2 m]
      exact ((congrArg _ h_lt_hyp_930).trans (mul_zero _)).trans (by_contra fun u => m (core_arithmetic_le_lem_1694 _ (Ne.symm u)).2)), (dist_pi_lt_iff δ0).2 fun q => by
      rw [dist_eq_norm, map_add, h_le_hyp_5996 _ ((norm_le_pi_norm x q).trans (mem_ball_zero_iff.1 x1).le), add_sub_cancel_left, map_mul, map_pow,
        norm_mul, norm_pow, h_norm_hyp_24 (b _)]
      exact (mul_le_of_le_one_right (by positivity) (matrix_linear_ne_zero_lem_16 _)).trans_lt hk⟩
  obtain ⟨x', rfl, u⟩ := matrixDef_400
  exact ⟨_, _, (h n' _ core_arithmetic_le_lem_1694).1, (h n _ core_arithmetic_le_lem_1694).2.1, (h n _ core_arithmetic_le_lem_1694).2.2.1, by rw [← key, h_step_hyp_59176 u, key]; exact (h n' _ core_arithmetic_le_lem_1694).2.2.1⟩

end PureShimura.CoreArithmeticNs1968.AbelianHeightsNs490
