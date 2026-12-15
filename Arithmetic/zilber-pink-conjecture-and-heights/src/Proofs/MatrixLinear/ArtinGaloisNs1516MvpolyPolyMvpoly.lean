import Proofs.MatrixLinear.ArtinGaloisNs1516Poly2

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.ArtinGaloisNs1516
open Matrix PureShimura.L PureShimura.CoreArithmeticNs3740 PureShimura.CoreArithmeticNs3740.A PureShimura.CoreArithmeticNs3740.U PureShimura.MatrixLinearNs1676.MatrixLinearNs2072 Submodule
open MatrixLinearNs826.MatrixLinearNs1796 (LinearRecurrenceNs142 matrix_linear_mem_lem_1022 core_arithmetic_prop_of_tendsto_lem_2 derivDef_58)
open W (IsMvpolyPolyExistsPred54 artin_galois_iff_lem_86 coreArithmeticDef_224 IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 IsMatrixMatrixExistsPred24 WittSubspaceNs304 MatrixLinearReductionNs IsMultiplicativeSpectrumPoint SchemesCurvesNs450 CoreArithmeticNs4008 ConvexMeasureGenNs)
open N.A (CoreArithmeticNs2378 SchemesCurvesNs156 matrix_linear_le_lem_2160)
open N.CoreArithmeticNs3758 (abs_ne_zero_lem_140 polynomial_rings_eq_lem_48 ideal_eq_lem_78)
open NormedSpace (exp)
open scoped N.CoreArithmeticNs3758
section
variable {D₀ D H : PolynomialRingsNs280} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {N X : ℕ} {ω A B : CoreArithmeticNs1920 D.n ℚ} {A₀ B₀ : CoreArithmeticNs1920 D₀.n ℚ}
theorem mvpolyPolyMvpolyDef_106 {R : Type} [CommRing R] {a b : ℕ} {A B : Matrix (Fin a) (Fin b) R} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.ext fun i j => by simpa using congrFun (h (Pi.single j 1)) i
theorem artinGaloisDef_56 {a b : ℕ} {A : Matrix (Fin a) (Fin b) ℚ} : A.rank = b ↔ Function.Injective A.mulVec := by
  have := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at this
  exact ⟨fun h => (LinearMap.ker_eq_bot (f := A.mulVecLin)).1 (finrank_eq_zero.1 (by unfold rank at h; omega)), fun h => by
    rwa [(LinearMap.ker_eq_bot (f := A.mulVecLin)).2 h, finrank_bot] at this⟩
theorem matrix_linear_eq_of_ideal_lem {R : Type} [CommRing R] {a b c : ℕ} {φ : Matrix (Fin a) (Fin b) R} (h : Function.Injective φ.mulVec)
    {A B : Matrix (Fin b) (Fin c) R} (e : φ * A = φ * B) : A = B := mvpolyPolyMvpolyDef_106 fun v => h (by rw [mulVec_mulVec, e, mulVec_mulVec])
theorem deriv_sum_eq_zero_lem {n : ℕ} {V : Submodule ℝ (IsPolynomialRingsEqPred490 n ℝ)} {A : CoreArithmeticNs1920 n ℝ} {x : IsPolynomialRingsEqPred490 n ℝ} (h : ∀ t : ℝ, exp (t • A) *ᵥ x - x ∈ V) : A *ᵥ x ∈ V :=
  (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff V _).1 fun l hl => (derivDef_58 A x l).unique
    ((hasDerivAt_const 0 (l x)).congr_of_eventuallyEq (.of_forall fun t => sub_eq_zero.1 ((map_sub l _ _).symm.trans
      ((mem_dualAnnihilator l).1 hl _ (h t)))))
theorem matrix_linear_mem_lem_186 (s : IsPolynomialRingsNeZeroPred D) : D.deriv_sum_eq_of_coeff_lem ⊤ = ⊤ := (s.2 (D.deriv_sum_eq_of_coeff_lem ⊤) fun x y _ => subset_span ⟨x, trivial, y, trivial, rfl⟩).resolve_left fun e =>
  s.1 (matrix_linear_eq_zero_lem_210 D.mem (mvpolyPolyMvpolyDef_106 fun z => (submodule_iff_lem_168 e _ matrix_linear_mem_lem_2534 z matrix_linear_mem_lem_2534).trans (zero_mulVec z).symm))
theorem linear_recurrence_le_lem (s : IsPolynomialRingsNeZeroPred D) {K : MatrixLinearNs1520 D.n} (h : ∀ y ∈ D.X, ∀ y' ∈ D.X, y - y' ∈ matrixLinearDef_666 K) (v : IsPolynomialRingsEqPred490 D.n ℚ) : v ∈ K := by
  have a : ∀ Z, ∀ v ∈ MatrixLinearNs826.MatrixLinearNs1796.mvpolyPolySumDef D, ad D.L ℝ Z *ᵥ v ∈ matrixLinearDef_666 K := fun Z => (span_le (p := (matrixLinearDef_666 K).comap (ad D.L ℝ Z).mulVecLin)).2
    fun y m => deriv_sum_eq_zero_lem fun t => h _ (by rw [← matrix_linear_eq_zero_lem_1314]; exact cont_mem_lem_18 _ m) y m
  have J := (s.2 (span ℚ {u | ∃ φ : ℝ →ₗ[ℚ] ℚ, ∃ v ∈ MatrixLinearNs826.MatrixLinearNs1796.mvpolyPolySumDef D, φ ∘ v = u}) fun x y m => (span_le (p := comap (ad D.L ℚ x).mulVecLin
      (span ℚ {u | ∃ φ : ℝ →ₗ[ℚ] ℚ, ∃ v ∈ MatrixLinearNs826.MatrixLinearNs1796.mvpolyPolySumDef D, φ ∘ v = u}))).2 (by
    rintro _ ⟨φ, v, m, rfl⟩
    exact subset_span ⟨φ, _, MatrixLinearNs826.MatrixLinearNs1796.mvpolyPolyIdealDef_2 (matrix_linear_prop_of_prime_lem_26 x) m, by rw [matrix_eq_lem_2154, matrix_iff_lem_134]; rfl⟩) m).resolve_left fun e => s.1 (funext fun i =>
      (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => congrFun (e.le (subset_span ⟨φ, _, subset_span matrix_linear_mem_lem_1022, rfl⟩)) i)
  refine span_le.2 ?_ ((matrix_linear_mem_lem_186 s).ge (mem_top (x := v)))
  rintro _ ⟨x, -, u, -, rfl⟩
  refine (span_le (p := K.comap (ad D.L ℚ x).mulVecLin)).2 ?_ (J.ge (mem_top (x := u)))
  rintro _ ⟨φ, v, m, rfl⟩
  exact (matrix_iff_lem_134 φ _ v ▸ matrix_linear_iff_lem_1258.1 (matrix_eq_lem_2154 (L := D.L) x ▸ a _ v m) φ :)
theorem matrix_linear_eq_zero_lem_170 (s : IsPolynomialRingsNeZeroPred D₀) (h : ∀ z, ∃ B : CoreArithmeticNs1920 D.n ℚ, ι * ad D₀.L ℚ z = B * ι) {v} (d : v ≠ 0) (e : ι *ᵥ v = 0) : ι = 0 :=
  mvpolyPolyMvpolyDef_106 fun u => ((s.2 (LinearMap.ker ι.mulVecLin) fun x y m => show ι *ᵥ _ = 0 by
    obtain ⟨B, q⟩ := h x
    rw [mulVec_mulVec, q, ← mulVec_mulVec, show ι *ᵥ y = 0 from m, mulVec_zero]).resolve_left (fun z => d (z.le e))).ge trivial |>.trans
      (zero_mulVec u).symm
theorem inj_eq_lem_78 (s : IsPolynomialRingsNeZeroPred D) (w : ω ∈ IsMvpolyPolyExistsPred54 D) (d : ω ≠ 0) : Function.Injective ω.mulVec :=
  (injective_iff_map_eq_zero ω.mulVecLin).2 fun _ e => by_contra fun z => d (matrix_linear_eq_zero_lem_170 s (fun z => ⟨_, w z⟩) z e)
def IsTendstoNeZeroPred2 (D : PolynomialRingsNs280) : Subalgebra ℚ (CoreArithmeticNs1920 D.n ℚ) := Subalgebra.centralizer ℚ (Set.range (ad D.L ℚ))
theorem core_arithmetic_le_lem : ω ∈ IsTendstoNeZeroPred2 D ↔ ω ∈ IsMvpolyPolyExistsPred54 D := Set.forall_mem_range.trans (forall_congr' fun _ => eq_comm)
theorem matrix_det_eq_zero_lem_2 (a : A ∈ IsMvpolyPolyExistsPred54 D) (b : B ∈ IsMvpolyPolyExistsPred54 D) : A * B ∈ IsMvpolyPolyExistsPred54 D := core_arithmetic_le_lem.1 (mul_mem (core_arithmetic_le_lem.2 a) (core_arithmetic_le_lem.2 b))
theorem computable_eq_lem_108 (a : A ∈ IsMvpolyPolyExistsPred54 D) (b : B ∈ IsMvpolyPolyExistsPred54 D) : A - B ∈ IsMvpolyPolyExistsPred54 D := core_arithmetic_le_lem.1 (sub_mem (core_arithmetic_le_lem.2 a) (core_arithmetic_le_lem.2 b))
theorem cone_2 : 1 ∈ IsMvpolyPolyExistsPred54 D := core_arithmetic_le_lem.1 (one_mem _)
theorem matrix_linear_iff_of_submodule_lem_24 {V : MatrixLinearNs1520 D.n} (h : ∀ w ∈ V, (∀ x ∈ V, w ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ x = 0) → w = 0) : ∃ π : CoreArithmeticNs1920 D.n ℚ, (∀ z, π *ᵥ z ∈ V) ∧
    (∀ z ∈ V, π *ᵥ z = z) ∧ ∀ A A' : CoreArithmeticNs1920 D.n ℚ, Aᵀ * matrix_linear_mem_lem_2370 D.L ℚ = matrix_linear_mem_lem_2370 D.L ℚ * A' → (∀ z ∈ V, A *ᵥ z ∈ V ∧ A' *ᵥ z ∈ V) → A * π = π * A := by
  choose b mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 using fun i => complex_analytic_exists_of_submodule_lem V h (Pi.single i 1)
  have p : ∀ z, (of b)ᵀ *ᵥ z ∈ V ∧ ∀ x ∈ V, (z - (of b)ᵀ *ᵥ z) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ x = 0 := fun z => by
    rw [mulVec_transpose, vecMul_eq_sum]
    refine ⟨sum_mem fun i _ => smul_mem _ _ (mvpoly_poly_eq_lem_1986 i), fun x m => ?_⟩
    nth_rw 1 [pi_eq_sum_univ' z]
    rw [← Finset.sum_sub_distrib, sum_dotProduct]
    exact Finset.sum_eq_zero fun i _ => by rw [← smul_sub, smul_dotProduct]; exact smul_eq_zero_of_right _ (polynomial_rings_eq_lem_4406 i x m)
  refine ⟨_, fun z => (p z).1, fun z m => (sub_eq_zero.1 (h _ (sub_mem m (p z).1) (p z).2)).symm, fun A A' a c => mvpolyPolyMvpolyDef_106 fun z =>
    sub_eq_zero.1 (h _ (by simp only [← mulVec_mulVec]; exact sub_mem (c _ (p z).1).1 (p _).1) fun x m => ?_)⟩
  have := (p z).2 _ (c x m).2
  rw [mulVec_mulVec, ← a, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_sub] at this
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← sub_sub_sub_cancel_left _ _ (A *ᵥ z), sub_dotProduct, this, (p _).2 x m, sub_self]
theorem poly_eq_lem_2 (s : IsPolynomialRingsNeZeroPred D) : ∃ (x : IsPolynomialRingsEqPred490 D.n ℚ) (π : CoreArithmeticNs1920 D.n ℚ), x ≠ 0 ∧ (∀ ω ∈ IsMvpolyPolyExistsPred54 D, ω * π = π * ω) ∧ π *ᵥ x = x ∧
    ∀ z, ∃ ω ∈ IsMvpolyPolyExistsPred54 D, ω *ᵥ x = π *ᵥ z := by
  obtain ⟨x, d⟩ : ∃ x, x ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ x ≠ 0 := by
    by_contra! c
    exact det_ne_zero_lem_14 (R := ℚ) D.mem ((congrArg det (mvpoly_poly_coeff_eq_lem_76 (B := 0) fun u v => by
      have := c (u + v)
      simp only [mulVec_add, add_dotProduct, dotProduct_add, c, matrix_linear_eq_lem_2948 v u, zero_mulVec, dotProduct_zero] at this ⊢
      linarith)).trans (have : Nonempty (Fin D.n) := ⟨⟨0, polynomial_rings_exists_of_coeff_lem_6 s⟩⟩; det_zero))
  obtain ⟨π, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := matrix_linear_iff_of_submodule_lem_24 (V := (IsTendstoNeZeroPred2 D).toSubmodule.map (toLin'.toLinearMap.flip x)) (by
    rintro _ ⟨ω, w, rfl⟩ h
    by_contra z
    obtain ⟨u, rfl⟩ := mulVec_injective_iff_isUnit.1 (inj_eq_lem_78 s (core_arithmetic_le_lem.1 w) fun e => z (by rw [e, map_zero]))
    have := h _ ⟨u⁻¹.1, core_arithmetic_le_lem.2 fun z => Commute.units_inv_left (core_arithmetic_le_lem.1 w z), rfl⟩
    change (u.1 *ᵥ x) ⬝ᵥ _ *ᵥ _ *ᵥ x = 0 at this
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, (MatrixLinearNs2072.combinatoricsGraphDef_12 (core_arithmetic_le_lem.1 w)).matrix_linear_mem_lem_2370, mulVec_mulVec, mul_assoc, u.mul_inv, mul_one] at this
    exact d this)
  exact ⟨x, π, fun e => d (by simp [e]), fun ω w => core_arithmetic_ne_zero_lem_70 ω ω (MatrixLinearNs2072.combinatoricsGraphDef_12 w).matrix_linear_mem_lem_2370 (by
    rintro _ ⟨ω', w', rfl⟩; exact and_self_iff.2 ⟨_, (IsTendstoNeZeroPred2 D).mul_mem (core_arithmetic_le_lem.2 w) w', (mulVec_mulVec x ω ω').symm⟩), p2 x ⟨1, (IsTendstoNeZeroPred2 D).one_mem, one_mulVec x⟩,
    fun z => (p1 z).imp fun _ a => ⟨core_arithmetic_le_lem.1 a.1, a.2⟩⟩
theorem linear_recurrence_le_lem_38 {P : CoreArithmeticNs1920 D.n ℝ → Prop} (o : P 1) (s : ∀ g x, P g → P (g * exp (ad D.L ℝ x))) : ∀ g ∈ CoreArithmeticNs4008 D, P g := fun g m =>
  isPreconnected_connectedComponentIn.induction₂' (fun a b => P a → P b) (fun a p => by
    have i := nonsing_inv_mul a (closed_abs_eq_lem_4 p).1.1
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (((continuous_const.matrix_mul continuous_id).tendsto' a 1 i).eventually
      (sum_ne_zero_of_abs_lem (D := D) Filter.univ_mem))] with b q r
    obtain ⟨x, -, e⟩ := r (closed_abs_eq_lem_4 (matrix_linear_mem_lem_2124 (matrix_eventually_lem p) q)).1
    obtain rfl : b = a * exp (ad D.L ℝ x) := by rw [e, id, ← mul_assoc, mul_eq_one_comm.1 i, one_mul]
    exact ⟨s a x, fun k => by simpa only [mul_assoc, matrix_linear_eq_lem_11984, matrix_exp_eq_lem, mul_one] using s _ (-x) k⟩) (fun _ _ _ _ _ _ u v => v ∘ u) matrix_linear_mem_lem_1212 m o
theorem matrix_eq_lem_520 {a b : ℕ} : Function.Injective (submoduleMatrixMatrixDef_2 : Matrix (Fin a) (Fin b) ℚ → _) := map_injective Rat.cast_injective
theorem matrix_linear_eq_lem_970 {g P : CoreArithmeticNs1920 D.n ℝ} (m : g ∈ CoreArithmeticNs4008 D) (p : LinearRecurrenceNs142 D P) : P * g = g * P :=
  linear_recurrence_le_lem_38 (P := (Commute P ·)) (.one_right _) (fun _ x k => k.mul_right (Commute.exp_right (p x).symm)) g m
theorem artin_galois_mem_lem_486 (m : artin_galois_iff_lem_86 A ∈ CoreArithmeticNs4008 D) : ∀ ω ∈ IsMvpolyPolyExistsPred54 D, ω * A = A * ω := fun _ w => matrix_eq_lem_520 (by rw [matrix_eq_lem_2850, matrix_eq_lem_2850]; exact matrix_linear_eq_lem_970 m (matrix_linear_eq_lem_3490 w))
variable (ι A₀ A) in
def MatrixLinearNs312 : Prop := A * ι = ι * A₀ ∧ ∀ ω ∈ IsMvpolyPolyExistsPred54 D, ω * A = A * ω
theorem MatrixLinearNs312.mvpoly_poly_eq_lem : MatrixLinearNs312 ι 1 1 := ⟨by simp, by simp⟩
theorem MatrixLinearNs312.mul (a : MatrixLinearNs312 ι A A₀) (b : MatrixLinearNs312 ι B B₀) : MatrixLinearNs312 ι (A * B) (A₀ * B₀) :=
  ⟨by rw [Matrix.mul_assoc, b.1, ← Matrix.mul_assoc, a.1, Matrix.mul_assoc], fun ω w => Commute.mul_right (a.2 ω w) (b.2 ω w)⟩
theorem MatrixLinearNs312.add (a : MatrixLinearNs312 ι A A₀) (b : MatrixLinearNs312 ι B B₀) : MatrixLinearNs312 ι (A + B) (A₀ + B₀) :=
  ⟨by rw [Matrix.add_mul, a.1, b.1, Matrix.mul_add], fun ω w => Commute.add_right (a.2 ω w) (b.2 ω w)⟩
theorem MatrixLinearNs312.core_arithmetic_prop_lem_12 (a : MatrixLinearNs312 ι A A₀) (b : MatrixLinearNs312 ι B B₀) : MatrixLinearNs312 ι (A - B) (A₀ - B₀) :=
  ⟨by rw [Matrix.sub_mul, a.1, b.1, Matrix.mul_sub], fun ω w => Commute.sub_right (a.2 ω w) (b.2 ω w)⟩
theorem MatrixLinearNs312.smul (a : MatrixLinearNs312 ι A A₀) (c : ℚ) : MatrixLinearNs312 ι (c • A) (c • A₀) :=
  ⟨by rw [Matrix.smul_mul, a.1, Matrix.mul_smul], fun ω w => Commute.smul_right (a.2 ω w) c⟩
theorem MatrixLinearNs312.matrix_linear_eq_lem_120 (a : MatrixLinearNs312 ι A A₀) (w : ω ∈ IsMvpolyPolyExistsPred54 D) (x) : A *ᵥ ω *ᵥ ι *ᵥ x = ω *ᵥ ι *ᵥ A₀ *ᵥ x := by
  simp only [mulVec_mulVec, ← a.1, ← Matrix.mul_assoc, a.2 ω w]
variable (b : IsMatrixPrimeNormExistsPred4 D₀ D ι N X)
include b
theorem MatrixLinearNs312.ad (x) : MatrixLinearNs312 ι (ad D.L ℚ (ι *ᵥ x)) (ad D₀.L ℚ x) := ⟨(b.2.2.1 x).symm, fun _ w => w _⟩
theorem MatrixLinearNs312.eq (a : MatrixLinearNs312 ι A A₀) (c : MatrixLinearNs312 ι B B₀) (e : A₀ = B₀) : A = B := matrix_linear_eq_of_mvpoly_poly_lem_8 b a.2 c.2 (by rw [a.1, c.1, e])
theorem MatrixLinearNs312.polynomialRingsDef_124 (s₀ : IsPolynomialRingsNeZeroPred D₀) (a : MatrixLinearNs312 ι A A₀) : ∀ ω ∈ IsMvpolyPolyExistsPred54 D₀, ω * A₀ = A₀ * ω := fun _ w => let ⟨ω, w, e⟩ := matrix_linear_exists_lem_1260 s₀ b w
  matrix_linear_eq_of_ideal_lem (artinGaloisDef_56.1 b.2.1) (by rw [← Matrix.mul_assoc, e, Matrix.mul_assoc, ← a.1, ← Matrix.mul_assoc, a.2 ω w, Matrix.mul_assoc, ← e,
    ← Matrix.mul_assoc,          a.1, Matrix.mul_assoc])
theorem MatrixLinearNs312.log_norm_eventually_lem_2 {C A' B' C' : CoreArithmeticNs1920 D.n ℚ} {C₀ A₀' h_step_hyp_60380 C₀' : CoreArithmeticNs1920 D₀.n ℚ} (a : MatrixLinearNs312 ι A A₀) (c : MatrixLinearNs312 ι B B₀) (d : MatrixLinearNs312 ι C C₀) (a' : MatrixLinearNs312 ι A' A₀')
    (c' : MatrixLinearNs312 ι B' h_step_hyp_60380) (d' : MatrixLinearNs312 ι C' C₀') (h : ∀ x, A₀ * PureShimura.ad D₀.L ℚ (B₀ *ᵥ x) * C₀ = A₀' * PureShimura.ad D₀.L ℚ (h_step_hyp_60380 *ᵥ x) * C₀') (x) :
    A * PureShimura.ad D.L ℚ (B *ᵥ x) * C = A' * PureShimura.ad D.L ℚ (B' *ᵥ x) * C' := gen b (P := LinearMap.eqLocus
      (LinearMap.mulRight ℚ C ∘ₗ LinearMap.mulLeft ℚ A ∘ₗ matrixDef_478 D.L ℚ ∘ₗ B.mulVecLin)
      (LinearMap.mulRight ℚ C' ∘ₗ LinearMap.mulLeft ℚ A' ∘ₗ matrixDef_478 D.L ℚ ∘ₗ B'.mulVecLin)) (fun ω w x => by
    change A * PureShimura.ad D.L ℚ (B *ᵥ _) * C = A' * PureShimura.ad D.L ℚ (B' *ᵥ _) * C'
    rw [c.matrix_linear_eq_lem_120 w, c'.matrix_linear_eq_lem_120 w, (MatrixLinearNs2072.combinatoricsGraphDef_12 w).ad, (MatrixLinearNs2072.combinatoricsGraphDef_12 w).ad, ← mul_assoc, ← mul_assoc, ← a.2 ω w, ← a'.2 ω w, mul_assoc ω, mul_assoc ω, mul_assoc ω,
      mul_assoc ω, MatrixLinearNs312.eq b ((a.mul (.ad b _)).mul d) ((a'.mul (.ad b _)).mul d') (h x)]) x
theorem matrix_linear_dvd_lem_14 (s₀ : IsPolynomialRingsNeZeroPred D₀) (s : IsPolynomialRingsNeZeroPred D) (a : MatrixLinearNs312 ι A A₀) (h : ∀ ω ∈ IsMvpolyPolyExistsPred54 D₀, (ω * A₀).trace = 0) (w : ω ∈ IsMvpolyPolyExistsPred54 D) : (ω * A).trace = 0 := by
  obtain ⟨r, e, t, p, e1, -, S, -⟩ := convexMeasureDef_26 s₀ s b
  have tr : ∀ {k} (A : CoreArithmeticNs1920 k ℚ), (submoduleMatrixMatrixDef_2 A).trace = A.trace := fun A => by simp [submoduleMatrixMatrixDef_2, trace]
  rw [← Rat.cast_eq_zero (α := ℝ), ← tr, matrix_eq_lem_2850, ← mul_one (submoduleMatrixMatrixDef_2 ω), ← e1, Finset.mul_sum, Finset.sum_mul, trace_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨c, q⟩ := (p i).2.2.2 _ (matrix_linear_eq_lem_3490 w)
  rw [q, smul_mul_assoc, trace_smul, ← (S i).mvpolyPolyIdealDef_138, Matrix.mul_assoc, matrix_linear_eq_lem_1024 (p i) (S i) (t₀ := submoduleMatrixMatrixDef_2 A₀) (by rw [← matrix_eq_lem_2850, a.1, matrix_eq_lem_2850])
    (fun _ => matrix_linear_eq_lem_3062 a.2) (fun _ => matrix_linear_eq_lem_3062 (a.polynomialRingsDef_124 b s₀)), ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
  exact smul_eq_zero_of_right _ ((span_le (p := LinearMap.ker (traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulRight ℝ (submoduleMatrixMatrixDef_2 A₀)))).2 (by
    rintro _ ⟨ω, w, rfl⟩
    exact (congrArg trace (matrix_eq_lem_2850 ω A₀).symm).trans ((tr _).trans (Rat.cast_eq_zero.2 (h ω w)))) (submodule_mem_lem_362 (S i).pm.1))
theorem matrix_linear_eq_zero_lem_1318 (s₀ : IsPolynomialRingsNeZeroPred D₀) (s : IsPolynomialRingsNeZeroPred D) {C : CoreArithmeticNs1920 D.n ℚ} {C₀ : CoreArithmeticNs1920 D₀.n ℚ} (a : MatrixLinearNs312 ι A A₀) (c : MatrixLinearNs312 ι B B₀) (d : MatrixLinearNs312 ι C C₀)
    (h : ∀ x y, (A₀ * ad D₀.L ℚ (B₀ *ᵥ x) * ad D₀.L ℚ (C₀ *ᵥ y)).trace = 0) (x y) :
    (A * ad D.L ℚ (B *ᵥ x) * ad D.L ℚ (C *ᵥ y)).trace = 0 := polyDef_2 (V := ⊥) (((LinearMap.mul ℚ _).compl₁₂
      (LinearMap.mulLeft ℚ A ∘ₗ matrixDef_478 D.L ℚ ∘ₗ B.mulVecLin) (matrixDef_478 D.L ℚ ∘ₗ C.mulVecLin)).compr₂ (traceLinearMap _ ℚ ℚ)) (by
    rintro _ ⟨ω, x, w, rfl⟩ _ ⟨ω', y, w', rfl⟩
    change (A * ad D.L ℚ (B *ᵥ _) * ad D.L ℚ (C *ᵥ _)).trace = 0
    have k := a.mul (MatrixLinearNs312.ad b (B₀ *ᵥ x))
    rw [c.matrix_linear_eq_lem_120 w, d.matrix_linear_eq_lem_120 w', (MatrixLinearNs2072.combinatoricsGraphDef_12 w).ad, (MatrixLinearNs2072.combinatoricsGraphDef_12 w').ad, ← mul_assoc A, ← a.2 ω w, mul_assoc ω, mul_assoc ω, ← mul_assoc _ ω', ← k.2 ω' w',
      mul_assoc ω', ← mul_assoc ω]
    exact matrix_linear_dvd_lem_14 b s₀ s (k.mul (.ad b _)) (fun ω w => by
      rw [← mul_assoc, ← mul_assoc, a.polynomialRingsDef_124 b s₀ ω w, mul_assoc A₀, ← (MatrixLinearNs2072.combinatoricsGraphDef_12 w).ad, mulVec_mulVec, c.polynomialRingsDef_124 b s₀ ω w, ← mulVec_mulVec, h])
      (matrix_det_eq_zero_lem_2 w w')) x (b.2.2.2.2.2 trivial) y (b.2.2.2.2.2 trivial)
end
variable {D H : PolynomialRingsNs280} {l : CoreArithmeticNs1920 D.n ℚ} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {ψ : Matrix (Fin H.n) (Fin D.n) ℚ} {c : IsPolynomialRingsEqPred490 D.n ℝ} {q : ℚ}
  {y : IsPolynomialRingsEqPred490 H.n ℝ} {n W : ℕ}
theorem polynomial_rings_eq_of_matrix_lem_24 {a b : ℕ} (q : ℚ) (A : Matrix (Fin a) (Fin b) ℚ) : submoduleMatrixMatrixDef_2 (q • A) = (q : ℝ) • submoduleMatrixMatrixDef_2 A := Matrix.ext fun _ _ => Rat.cast_mul _ _
theorem matrix_eq_lem_938 {a b : ℕ} (A B : Matrix (Fin a) (Fin b) ℚ) : submoduleMatrixMatrixDef_2 (A + B) = submoduleMatrixMatrixDef_2 A + submoduleMatrixMatrixDef_2 B := Matrix.ext fun _ _ => Rat.cast_add _ _
theorem matrix_ne_zero_lem_12 (D : PolynomialRingsNs280) : submoduleMatrixMatrixDef_2 (matrix_linear_mem_lem_2370 D.L ℚ) = matrix_linear_mem_lem_2370 D.L ℝ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem matrix_linear_eq_of_matrix_lem_446 {R : Type} [Field R] [CharZero R] {m : ℕ} {q : R} (d : q ≠ 0) {A B : Matrix (Fin H.n) (Fin m) R}
    (e : q • matrix_linear_mem_lem_2370 H.L R * A = q • matrix_linear_mem_lem_2370 H.L R * B) : A = B := matrix_linear_eq_of_ideal_lem (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2
      (by rw [det_smul]; exact (mul_ne_zero (pow_ne_zero _ d) (det_ne_zero_lem_14 H.mem)).isUnit))) e
theorem matrix_linear_eventually_lem_2 {R : Type} [Field R] [CharZero R] {q : R} (d : q ≠ 0) {φ : Matrix (Fin D.n) (Fin H.n) R} {ψ : Matrix (Fin H.n) (Fin D.n) R}
    (p : q • matrix_linear_mem_lem_2370 H.L R * ψ = φᵀ * matrix_linear_mem_lem_2370 D.L R) {A A' : CoreArithmeticNs1920 D.n R} {B B' : CoreArithmeticNs1920 H.n R} (a : A'ᵀ * matrix_linear_mem_lem_2370 D.L R = matrix_linear_mem_lem_2370 D.L R * A)
    (b : B'ᵀ * matrix_linear_mem_lem_2370 H.L R = matrix_linear_mem_lem_2370 H.L R * B) (e : A' * φ = φ * B') : ψ * A = B * ψ := matrix_linear_eq_of_matrix_lem_446 d (by
  rw [← Matrix.mul_assoc, p, Matrix.mul_assoc, ← a, ← Matrix.mul_assoc, ← transpose_mul, e, transpose_mul, Matrix.mul_assoc, ← p,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_smul_comm, b, smul_mul_assoc])
theorem matrix_linear_eq_of_matrix_lem_78 {a b : ℕ} {α : Matrix (Fin a) (Fin b) ℝ} {A : CoreArithmeticNs1920 b ℝ} {A' : CoreArithmeticNs1920 a ℝ} (h : α * A = A' * α) (y) :
    α *ᵥ exp A *ᵥ y = exp A' *ᵥ α *ᵥ y := sub_left_injective (b := α *ᵥ y) ((mulVec_sub _ _ _).symm.trans (MatrixLinearNs806.MatrixLinearNs2232.linear_recurrence_eq_lem_504 (V := ⊤)
  (fun _ _ => trivial) trivial (fun v _ => by rw [mulVec_mulVec, h, mulVec_mulVec]) (by rw [mulVec_mulVec, h, mulVec_mulVec])))
theorem linear_recurrence_eq_of_abs_sum_lem {v : IsPolynomialRingsEqPred490 D.n ℝ} (h : submoduleMatrixMatrixDef_2 l *ᵥ v = v) : v ∈ matrixLinearDef_666 (LinearMap.eqLocus l.mulVecLin .id) :=
  matrix_linear_iff_lem_1258.2 fun f => (matrix_iff_lem_134 f l v).symm.trans (congrArg _ h)
theorem matrix_linear_iff_lem_412 {v : IsPolynomialRingsEqPred490 D.n ℝ} : v ∈ matrixLinearDef_666 (LinearMap.range φ.mulVecLin) ↔ ∃ u, submoduleMatrixMatrixDef_2 φ *ᵥ u = v := by
  rw [LinearMap.range_eq_map, submodule_mem_lem_98]; exact ⟨fun ⟨u, _, e⟩ => ⟨u, e⟩, fun ⟨u, e⟩ => ⟨u, matrix_linear_mem_lem_2534, e⟩⟩
theorem matrix_linear_eq_lem_12780 (h : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) (x) : submoduleMatrixMatrixDef_2 φ * ad H.L ℝ x = ad D.L ℝ (submoduleMatrixMatrixDef_2 φ *ᵥ x) * submoduleMatrixMatrixDef_2 φ :=
  (submodule_iff_lem_198 (W := LinearMap.eqLocus (mulLinearMap ℝ (submoduleMatrixMatrixDef_2 φ) ∘ₗ matrixDef_478 H.L ℝ) ((mulLinearMap ℝ).flip (submoduleMatrixMatrixDef_2 φ) ∘ₗ matrixDef_478 D.L ℝ ∘ₗ (submoduleMatrixMatrixDef_2 φ).mulVecLin))).2
    (fun x _ => show submoduleMatrixMatrixDef_2 φ * ad H.L ℝ _ = ad D.L ℝ (submoduleMatrixMatrixDef_2 φ *ᵥ _) * submoduleMatrixMatrixDef_2 φ by rw [matrix_eq_lem_1592, matrix_eq_lem_2154, matrix_eq_lem_2154, ← matrix_eq_lem_2850, ← matrix_eq_lem_2850, h]) matrix_linear_mem_lem_2534
variable (D H l φ ψ c q) in
structure MatrixLinearNs2718 : Prop where
  S : MatrixStruct80 D l H φ c
  i : D.MatrixLinearNs62 D l
  q0 : 0 < q
  k : φᵀ * matrix_linear_mem_lem_2370 D.L ℚ * φ = q • matrix_linear_mem_lem_2370 H.L ℚ
  p : q • matrix_linear_mem_lem_2370 H.L ℚ * ψ = φᵀ * matrix_linear_mem_lem_2370 D.L ℚ
namespace MatrixLinearNs2718
variable (Y : MatrixLinearNs2718 D H l φ ψ c q)
include Y
theorem linear_recurrence_eq_lem_6 : ψ * φ = 1 := matrix_linear_eq_of_matrix_lem_446 Y.q0.ne' (by rw [← Matrix.mul_assoc, Y.p, Y.k, mul_one])
theorem matrixDef_4 (u) : submoduleMatrixMatrixDef_2 ψ *ᵥ submoduleMatrixMatrixDef_2 φ *ᵥ u = u := by rw [mulVec_mulVec, ← matrix_eq_lem_2850, Y.linear_recurrence_eq_lem_6, matrix_eq_lem_870, one_mulVec]
theorem matrix_linear_prop_of_submodule_lem_70 : (q : ℝ) ≠ 0 := Rat.cast_ne_zero.2 Y.q0.ne'
theorem IsMvpolyPolyCoeffEventuallyPred : (q : ℝ) • matrix_linear_mem_lem_2370 H.L ℝ * submoduleMatrixMatrixDef_2 ψ = (submoduleMatrixMatrixDef_2 φ)ᵀ * matrix_linear_mem_lem_2370 D.L ℝ := by rw [← matrix_ne_zero_lem_12, ← matrix_ne_zero_lem_12, ← polynomial_rings_eq_of_matrix_lem_24, ← matrix_eq_lem_2850, Y.p, matrix_eq_lem_2850]; rfl
theorem IsCoreArithmeticLePred110 (u v) : abs_ne_zero_lem_140 D (submoduleMatrixMatrixDef_2 φ *ᵥ u) v = q * abs_ne_zero_lem_140 H u (submoduleMatrixMatrixDef_2 ψ *ᵥ v) := by
  change (submoduleMatrixMatrixDef_2 φ *ᵥ u) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ v = q * (u ⬝ᵥ matrix_linear_mem_lem_2370 H.L ℝ *ᵥ submoduleMatrixMatrixDef_2 ψ *ᵥ v)
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, ← Y.IsMvpolyPolyCoeffEventuallyPred, ← mulVec_mulVec, smul_mulVec, dotProduct_smul, smul_eq_mul]
theorem complex_analytic_eq_of_mvpoly_poly_lem_2 (u v) : submoduleMatrixMatrixDef_2 φ *ᵥ ⁅u, v⁆ = ⁅submoduleMatrixMatrixDef_2 φ *ᵥ u, submoduleMatrixMatrixDef_2 φ *ᵥ v⁆ :=
  (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ v) (matrix_linear_eq_lem_12780 (fun x => (Y.S.hom.2.2 x).1) u)).trans (mulVec_mulVec _ _ _).symm)
theorem sumDef (u) : ⁅c, submoduleMatrixMatrixDef_2 φ *ᵥ u⁆ = 0 := (submodule_iff_lem_198 (W := LinearMap.ker (N.A.ad c ∘ₗ (submoduleMatrixMatrixDef_2 φ).mulVecLin))).2
  (fun x _ => (congrArg (⁅c, ·⁆) (matrix_eq_lem_1592 φ x)).trans (Y.S.hom.2.2 x).2) matrix_linear_mem_lem_2534
theorem convex_measure_mem_lem_12 (m : y ∈ H.X) : submoduleMatrixMatrixDef_2 φ *ᵥ y + c ∈ D.X ∧ submoduleMatrixMatrixDef_2 l *ᵥ (submoduleMatrixMatrixDef_2 φ *ᵥ y + c) = submoduleMatrixMatrixDef_2 φ *ᵥ y + c := Y.S.IsAbsExistsPred156.le ⟨y, m, rfl⟩
theorem artin_galois_eq_of_matrix_lem {x} (m : x ∈ D.X) (e : submoduleMatrixMatrixDef_2 l *ᵥ x = x) : ∃ y ∈ H.X, submoduleMatrixMatrixDef_2 φ *ᵥ y + c = x := Y.S.IsAbsExistsPred156.ge ⟨m, e⟩
theorem all {A : CoreArithmeticNs1920 D.n ℚ} {K : MatrixLinearNs1520 D.n} (h : ∀ x ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), ∀ x' ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), submoduleMatrixMatrixDef_2 A *ᵥ x - submoduleMatrixMatrixDef_2 A *ᵥ x' ∈ matrixLinearDef_666 K) (u) : A *ᵥ φ *ᵥ u ∈ K :=
  linear_recurrence_le_lem Y.S.hom.1 (K := (K.comap A.mulVecLin).comap φ.mulVecLin) (fun y m y' m' => submodule_matrix_iff_lem_6.2 (submodule_matrix_iff_lem_6.2 (by
    rw [mulVec_sub, ← add_sub_add_right_eq_sub _ _ c, mulVec_sub]; exact h _ (Y.convex_measure_mem_lem_12 m) _ (Y.convex_measure_mem_lem_12 m')))) u
theorem linear_recurrence_eq_lem_10 : l * φ = φ := mvpolyPolyMvpolyDef_106 fun u => by
  simpa using Y.all (A := 1) (fun x m x' m' => linear_recurrence_eq_of_abs_sum_lem (by rw [matrix_eq_lem_870, one_mulVec, one_mulVec, mulVec_sub]; exact congrArg₂ _ m.2 m'.2)) u
theorem matrix_linear_eq_lem_20 (u) : submoduleMatrixMatrixDef_2 l *ᵥ submoduleMatrixMatrixDef_2 φ *ᵥ u = submoduleMatrixMatrixDef_2 φ *ᵥ u := by rw [mulVec_mulVec, ← matrix_eq_lem_2850, Y.linear_recurrence_eq_lem_10]
theorem linear_recurrence_eq_lem_228 : submoduleMatrixMatrixDef_2 l *ᵥ c = c := by simpa only [mulVec_add, Y.matrix_linear_eq_lem_20, add_right_inj] using (Y.convex_measure_mem_lem_12 matrix_linear_mem_lem_1022).2
theorem complex_analytic_eq_lem_4 {x x'} (m : x ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) (m' : x' ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) : x - x' ∈ matrixLinearDef_666 (LinearMap.range φ.mulVecLin) := by
  obtain ⟨y, -, rfl⟩ := Y.artin_galois_eq_of_matrix_lem m.1 m.2
  obtain ⟨y', -, rfl⟩ := Y.artin_galois_eq_of_matrix_lem m'.1 m'.2
  exact matrix_linear_iff_lem_412.2 ⟨y - y', by rw [mulVec_sub, add_sub_add_right_eq_sub]⟩
theorem submoduleMvpolyPolyDef {a x} (e : submoduleMatrixMatrixDef_2 l *ᵥ a = a) (m : x ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) : ⁅a, x⁆ ∈ matrixLinearDef_666 (LinearMap.range φ.mulVecLin) := deriv_sum_eq_zero_lem fun t => Y.complex_analytic_eq_lem_4 ⟨by
  rw [← matrix_linear_eq_zero_lem_1314]; exact cont_mem_lem_18 _ m.1, (matrix_linear_eq_of_matrix_lem_78 (by rw [mul_smul_comm, smul_mul_assoc, (det_mem_lem_34 Y.i).1.2]; exact (congrArg
    (fun v => t • (ad D.L ℝ v * artin_galois_iff_lem_86 l)) e)) x).trans (congrArg _ m.2)⟩ m
theorem matrixLinearDef_10 {v} (m : v ∈ matrixLinearDef_666 (LinearMap.range φ.mulVecLin)) (h : ∀ u, abs_ne_zero_lem_140 D (submoduleMatrixMatrixDef_2 φ *ᵥ u) v = 0) : v = 0 := by
  obtain ⟨b, rfl⟩ := matrix_linear_iff_lem_412.1 m
  rw [(matrix_linear_le_lem_368 matrix_linear_mem_lem_1022).polynomial_rings_dvd_of_mvpoly_poly_lem (x := b) fun u => by simpa [Y.IsCoreArithmeticLePred110, Y.matrixDef_4, Y.q0.ne'] using h u, mulVec_zero]
theorem linear_recurrence_eq_lem_836 {a} (e : submoduleMatrixMatrixDef_2 l *ᵥ a = a) (u) : ⁅a, submoduleMatrixMatrixDef_2 φ *ᵥ u⁆ = submoduleMatrixMatrixDef_2 φ *ᵥ ⁅submoduleMatrixMatrixDef_2 ψ *ᵥ a, u⁆ := sub_eq_zero.1 (Y.matrixLinearDef_10 (sub_mem (matrix_linear_mem_of_submodule_lem_100 (by
    rintro a e _ ⟨u, rfl⟩
    have e : submoduleMatrixMatrixDef_2 l *ᵥ matrix_linear_prop_of_prime_lem_26 a = matrix_linear_prop_of_prime_lem_26 a := (matrix_eq_lem_1592 l a).trans (congrArg matrix_linear_prop_of_prime_lem_26 e)
    exact submodule_iff_lem_144 (Y.all (fun x m x' m' => matrix_eq_lem_2154 (L := D.L) a ▸ sub_mem (Y.submoduleMvpolyPolyDef e m) (Y.submoduleMvpolyPolyDef e m')) u)) a (linear_recurrence_eq_of_abs_sum_lem e) _ (matrix_linear_iff_lem_412.2 ⟨u, rfl⟩))
    (matrix_linear_iff_lem_412.2 ⟨_, rfl⟩)) fun v => by
  rw [Y.complex_analytic_eq_of_mvpoly_poly_lem_2, ← sub_lie, ← lie_skew, map_neg, ← (matrix_linear_le_lem_368 matrix_linear_mem_lem_1022).core_arithmetic_eq_lem_90, ← Y.complex_analytic_eq_of_mvpoly_poly_lem_2, Y.IsCoreArithmeticLePred110, mulVec_sub, Y.matrixDef_4, sub_self, map_zero, mul_zero])
theorem linear_recurrence_eq_lem_360 {a} (e : submoduleMatrixMatrixDef_2 l *ᵥ a = a) : ⁅c, a⁆ = 0 := Y.matrixLinearDef_10 (by
    have := sub_mem (matrix_linear_iff_lem_412.2 ⟨_, (Y.linear_recurrence_eq_lem_836 e H.y₀).symm⟩) (Y.submoduleMvpolyPolyDef e (Y.convex_measure_mem_lem_12 matrix_linear_mem_lem_1022))
    rwa [lie_add, sub_add_cancel_left, lie_skew] at this) fun u => by
  rw [← neg_eq_zero, ← (matrix_linear_le_lem_368 matrix_linear_mem_lem_1022).core_arithmetic_eq_lem_90, Y.sumDef, map_zero, LinearMap.zero_apply]
theorem linear_recurrence_iff_lem_14 {a} (e : submoduleMatrixMatrixDef_2 l *ᵥ a = a) (v) : submoduleMatrixMatrixDef_2 ψ *ᵥ ⁅a, v⁆ = ⁅submoduleMatrixMatrixDef_2 ψ *ᵥ a, submoduleMatrixMatrixDef_2 ψ *ᵥ v⁆ := sub_eq_zero.1 ((matrix_linear_le_lem_368 matrix_linear_mem_lem_1022).polynomial_rings_dvd_of_mvpoly_poly_lem fun u =>
  mul_left_cancel₀ Y.matrix_linear_prop_of_submodule_lem_70 (by
    rw [map_sub, mul_sub, ← Y.IsCoreArithmeticLePred110, ← neg_neg (abs_ne_zero_lem_140 D _ _), ← (matrix_linear_le_lem_368 matrix_linear_mem_lem_1022).core_arithmetic_eq_lem_90, Y.linear_recurrence_eq_lem_836 e, Y.IsCoreArithmeticLePred110, (matrix_linear_le_lem_368 matrix_linear_mem_lem_1022).core_arithmetic_eq_lem_90]; ring))
theorem matrix_linear_eq_zero_lem_944 : submoduleMatrixMatrixDef_2 ψ *ᵥ c = 0 := (matrix_linear_le_lem_368 matrix_linear_mem_lem_1022).matrix_linear_eq_zero_lem_170 fun u => by rw [← Y.matrixDef_4 u, ← Y.linear_recurrence_iff_lem_14 Y.linear_recurrence_eq_lem_228, Y.sumDef, mulVec_zero]
theorem primeDef (v u) : 𝐐[D, submoduleMatrixMatrixDef_2 φ *ᵥ y + c] v (submoduleMatrixMatrixDef_2 φ *ᵥ u) = q * 𝐐[H, y] (submoduleMatrixMatrixDef_2 ψ *ᵥ v) u := by
  rw [SchemesCurvesNs156.ideal_eq_lem_78, SchemesCurvesNs156.ideal_eq_lem_78, (card_prod_eq_lem_8 D).mvpolyPolyDef_720, add_lie, add_lie, Y.sumDef, add_zero, ← Y.complex_analytic_eq_of_mvpoly_poly_lem_2, Y.sumDef, add_zero, ← Y.complex_analytic_eq_of_mvpoly_poly_lem_2, ← mulVec_smul, ← mulVec_add,
    ← (card_prod_eq_lem_8 H).mvpolyPolyDef_720, (matrix_linear_le_lem_368 matrix_linear_mem_lem_1022).symm, Y.IsCoreArithmeticLePred110, (matrix_linear_le_lem_368 matrix_linear_mem_lem_1022).symm, mul_neg]
theorem up (d : IsMatrixMatrixExistsPred24 1 φ) (w : q ≤ W) {T : ℝ} {u} (m : u ∈ PolynomialRingsNs1906 H y T) (m' : y ∈ H.X) : submoduleMatrixMatrixDef_2 φ *ᵥ u ∈ PolynomialRingsNs1906 D (submoduleMatrixMatrixDef_2 φ *ᵥ y + c) (W * T) := by
  obtain ⟨⟨a, rfl⟩, b⟩ := m
  obtain ⟨k, linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_486, e⟩ := matrix_linear_exists_lem_808 d
  obtain rfl : k = 1 := by omega
  exact ⟨(e a).imp fun z e => (congrArg matrix_linear_prop_of_prime_lem_26 (by simpa using e)).trans (matrix_eq_lem_1592 φ _).symm, by
    rw [Y.primeDef, Y.matrixDef_4]; exact mul_le_mul (by exact_mod_cast w) b ((matrix_linear_le_lem_368 m').complex_analytic_le_lem_20 _) W.cast_nonneg⟩
theorem deriv_norm_integral_le_lem_2 (d : IsMatrixMatrixExistsPred24 W ψ) (w : 1 ≤ W * q) (m' : y ∈ H.X) : ∃ k : ℝ, k ≠ 0 ∧ ∀ T, ∀ v ∈ PolynomialRingsNs1906 D (submoduleMatrixMatrixDef_2 φ *ᵥ y + c) T,
    k • submoduleMatrixMatrixDef_2 ψ *ᵥ v ∈ PolynomialRingsNs1906 H y (W ^ 3 * T) := by
  obtain ⟨k, linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_486, e⟩ := matrix_linear_exists_lem_808 d
  refine ⟨k, Nat.cast_ne_zero.2 linear_recurrence_eq_lem_476.ne', ?_⟩
  rintro T _ ⟨⟨a, rfl⟩, b⟩
  have p := (matrix_linear_le_lem_142 (Y.convex_measure_mem_lem_12 m').1 (v := submoduleMatrixMatrixDef_2 φ *ᵥ submoduleMatrixMatrixDef_2 ψ *ᵥ matrixLinearDef_154 _ a) (by rw [Y.primeDef, mulVec_sub, Y.matrixDef_4, sub_self]; simp)).trans b
  have z := (matrix_linear_le_lem_368 m').complex_analytic_le_lem_20 (submoduleMatrixMatrixDef_2 ψ *ᵥ matrixLinearDef_154 _ a)
  rw [Y.primeDef, Y.matrixDef_4] at p
  refine ⟨(e a).imp fun z e => (congrArg matrix_linear_prop_of_prime_lem_26 e).trans ((matrix_linear_exists_of_matrix_lem_18 _ _).trans (congrArg₂ _ (Rat.cast_natCast k) (matrix_eq_lem_1592 ψ _).symm)),
    (matrix_linear_le_lem_2160 _ _).trans_le ?_⟩
  rw [pow_succ _ 2, mul_assoc]
  exact mul_le_mul (pow_le_pow_left₀ k.cast_nonneg (Nat.cast_le.2 linear_recurrence_eq_lem_486) 2) ((le_mul_of_one_le_left z (by exact_mod_cast w)).trans
    ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left p W.cast_nonneg))) z (by positivity)
end MatrixLinearNs2718

end PureShimura.MatrixLinearNs1676.ArtinGaloisNs1516
