import Proofs.MatrixLinear.MatrixLinearNs150SuppCoeffTot

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.MatrixLinearNs150
open Matrix Finset CoreArithmeticNs170 PureShimura.L PureShimura.Top.U Polynomial
open NormedSpace (exp)
open W (coreArithmeticDef_224 artin_galois_iff_lem_86 IsMvpolyPolyExistsPred54 IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 Pair)
open CoreArithmeticNs3740 (euclid_norm_eq_lem_8 ArtinGaloisNs2300)
open E.MatrixLinearNs1048 (coeff_eq_lem_6 mvpoly_poly_eq_lem_914 submodule_matrix_mem_lem_6 log_height_eq_zero_lem_26 matrix_linear_lt_lem_236)
variable {F : Type} [Field F] [NumberField F] {D₀ D : PolynomialRingsNs280} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {ω : F →+* CoreArithmeticNs1920 D.n ℚ} {ε : CoreArithmeticNs1920 D₀.n F}
  {G : Matrix (Fin D₀.n) (Fin D.n) F} {y₀ : IsPolynomialRingsEqPred490 D₀.n ℝ} {y v : IsPolynomialRingsEqPred490 D.n ℝ}
variable (ε G y₀) in
def IsConvexMeasureExistsPred2 (τ : F →+* ℝ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : IsPolynomialRingsEqPred490 D₀.n ℝ := G.map τ *ᵥ y + (1 - ε.map τ) *ᵥ y₀
section
variable (g : MatrixLinearNs556 D₀ D ι ω ε G) (τ : F →+* ℝ)
include g
theorem MatrixLinearNs556.combinatoricsGraphDef_12 : 1 - ε.map τ ∈ coeff_eq_lem_6 D₀.L ℝ := sub_mem (one_mem _) (mvpoly_poly_eq_lem_914.2 fun x =>
  (MatrixLinearNs826.MatrixLinearNs1796.LinearRecurrenceNs142.map (D := D₀) (fun x => (mvpoly_poly_eq_lem_914.1 g.c x).symm) τ x).symm)
theorem MatrixLinearNs556.norm_ne_zero_of_deriv_inj_lem : (1 - ε.map τ) * G.map τ = 0 := by rw [Matrix.sub_mul, ← Matrix.map_mul, g.g.fix, Matrix.one_mul, sub_self]
theorem MatrixLinearNs556.polynomial_rings_eq_lem_3212 : IsConvexMeasureExistsPred2 ε G y₀ τ (coreArithmeticDef_224 ι y₀) = y₀ := by
  rw [IsConvexMeasureExistsPred2, coreArithmeticDef_224, mulVec_mulVec, show ι.map _ = _ from (matrix_mem_lem_174 τ ι).symm, ← Matrix.map_mul, g.i, ← add_mulVec, add_sub_cancel, one_mulVec]
theorem MatrixLinearNs556.ad : G.map τ * ad D.L ℝ y = ad D₀.L ℝ (IsConvexMeasureExistsPred2 ε G y₀ τ y) * G.map τ := by
  rw [IsConvexMeasureExistsPred2, matrix_linear_eq_lem_7480, submodule_matrix_mem_lem_6 (g.combinatoricsGraphDef_12 τ), mvpoly_poly_eq_lem_914.1 (g.combinatoricsGraphDef_12 τ), Matrix.add_mul, Matrix.mul_assoc, g.norm_ne_zero_of_deriv_inj_lem, Matrix.mul_zero, add_zero, log_height_eq_zero_lem_26 τ g.l]
theorem MatrixLinearNs556.pp (h : v ∈ D.pp y) : G.map τ *ᵥ v ∈ D₀.pp (IsConvexMeasureExistsPred2 ε G y₀ τ y) := by
  obtain ⟨w, rfl⟩ := h
  exact ⟨G.map τ *ᵥ w, by simp only [mulVecLin_apply, mulVec_mulVec, g.ad (y₀ := y₀)]⟩
theorem MatrixLinearNs556.convex_measure_mem_lem_12 (h₀ : y₀ ∈ D₀.X) (h₁ : coreArithmeticDef_224 ι y₀ ∈ D.X) (h : y ∈ D.X) : IsConvexMeasureExistsPred2 ε G y₀ τ y ∈ D₀.X := by
  obtain ⟨v, -, rfl, -⟩ := CoreArithmeticNs3740.A.combinatorics_graph_exists_lem_98 h₁ h
  have a := matrix_linear_eq_lem_4822.1 (matrix_linear_mem_lem_556 (matrix_linear_eq_lem_4822.2 (log_height_eq_zero_lem_26 τ g.l v) :) :)
  have b := matrix_linear_eq_lem_4822.1 (matrix_linear_mem_lem_556 (matrix_linear_eq_lem_4822.2 (show (1 - ε.map τ) * 0 = PureShimura.ad D₀.L ℝ (G.map τ *ᵥ v) * (1 - ε.map τ) by
    rw [mul_zero, ← mvpoly_poly_eq_lem_914.1 (g.combinatoricsGraphDef_12 τ), ← submodule_matrix_mem_lem_6 (g.combinatoricsGraphDef_12 τ), mulVec_mulVec, g.norm_ne_zero_of_deriv_inj_lem, zero_mulVec, sum_eq_zero_lem_176]) :) :)
  rw [NormedSpace.exp_zero, mul_one] at b
  rw [IsConvexMeasureExistsPred2, b, mulVec_mulVec, a, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_add]
  exact cont_mem_lem_18 _ ((g.polynomial_rings_eq_lem_3212 τ).symm ▸ h₀ : IsConvexMeasureExistsPred2 ε G y₀ τ _ ∈ _)
omit g in
theorem core_arithmetic_eq_lem_24436 {t₀ t} (h : (mvpolyPolyMvpolyDef_106 F t₀, t) ∈ PolynomialRingsNs756 G ∧ Commute (mvpolyPolyMvpolyDef_106 F t₀) ε) (f₀ : coreArithmeticDef_224 t₀ y₀ = y₀) (f : coreArithmeticDef_224 t y = y) :
    coreArithmeticDef_224 t₀ (G.map τ *ᵥ y) = G.map τ *ᵥ y ∧ coreArithmeticDef_224 t₀ (IsConvexMeasureExistsPred2 ε G y₀ τ y) = IsConvexMeasureExistsPred2 ε G y₀ τ y := by
  have a : artin_galois_iff_lem_86 t₀ *ᵥ G.map τ *ᵥ y = G.map τ *ᵥ y := by
    rw [mulVec_mulVec, show artin_galois_iff_lem_86 t₀ = _ from (matrix_mem_lem_174 τ t₀).symm, ← matrix_eq_lem_184 τ h.1, ← mulVec_mulVec]; exact congrArg _ f
  have b : Commute (artin_galois_iff_lem_86 t₀) (1 - ε.map τ) := (Commute.one_right _).sub_right (matrix_mem_lem_174 τ t₀ ▸ h.2.map τ.mapMatrix : Commute (mvpolyPolyMvpolyDef_106 ℝ t₀) _)
  exact ⟨a, (mulVec_add _ _ _).trans (congrArg₂ _ a ((mulVec_mulVec _ _ _).trans
    ((congrArg (· *ᵥ y₀) b).trans ((mulVec_mulVec _ _ _).symm.trans (congrArg _ f₀)))))⟩
end
variable {κ : Type} [Fintype κ] {τ : κ → F →+* ℝ} (hτ : ∀ x, (IsSuppCoeffTotDegExistsPred F x : ℝ) = ∑ i, τ i x)
section
variable {n m : ℕ} {P : Matrix (Fin n) (Fin m) F} {ψ : CoreArithmeticNs1920 n ℚ} {X : CoreArithmeticNs1920 m ℝ} {Y : κ → CoreArithmeticNs1920 n ℝ}
include hτ
theorem matrix_sum_eq_lem_208 (h : ∀ i, P.map (τ i) * X = Y i * P.map (τ i)) : artin_galois_iff_lem_86 (polynomial_rings_iff_lem_218 P ψ) * X = ∑ i, (P.map (τ i))ᵀ * (artin_galois_iff_lem_86 ψ * Y i) * P.map (τ i) := by
  simp only [sum_eq_lem_494 hτ, sum_mul, Matrix.mul_assoc, h]
theorem sum_eq_lem_380 (h : ∀ i, P.map (τ i) * X = Y i * P.map (τ i)) (u v) :
    u ⬝ᵥ (artin_galois_iff_lem_86 (polynomial_rings_iff_lem_218 P ψ) * X) *ᵥ v = ∑ i, (P.map (τ i) *ᵥ u) ⬝ᵥ (artin_galois_iff_lem_86 ψ * Y i) *ᵥ P.map (τ i) *ᵥ v := by
  simp only [matrix_sum_eq_lem_208 hτ h, sum_mulVec, dotProduct_sum, ← mulVec_mulVec, dotProduct_mulVec u _ᵀ, vecMul_transpose]
variable (d : (polynomial_rings_iff_lem_218 P ψ).det ≠ 0)
include d
theorem matrix_inj_eq_lem_10 {X' : CoreArithmeticNs1920 m ℝ} (h : ∀ i, P.map (τ i) * X = P.map (τ i) * X') : X = X' :=
  (((isUnit_iff_isUnit_det _).2 d.isUnit).map matrixDef_730).mul_left_cancel (by simp only [← sum_eq_lem_954, sum_eq_lem_494 hτ, sum_mul, Matrix.mul_assoc, h])
theorem IsSumLePred (h : ∀ i, P.map (τ i) * X = Y i * P.map (τ i)) {v : IsPolynomialRingsEqPred490 m ℝ} (n : v ≠ 0)
    (k : ∀ i, P.map (τ i) *ᵥ v ≠ 0 → 0 < (P.map (τ i) *ᵥ v) ⬝ᵥ (artin_galois_iff_lem_86 ψ * Y i) *ᵥ P.map (τ i) *ᵥ v) : 0 < v ⬝ᵥ (artin_galois_iff_lem_86 (polynomial_rings_iff_lem_218 P ψ) * X) *ᵥ v := by
  rw [sum_eq_lem_380 hτ h]
  refine sum_pos' (fun i _ => (em _).elim (fun e => by rw [e, zero_dotProduct]) fun e => (k i e).le) (by_contra fun z => n
    (mulVec_injective_of_isUnit (((isUnit_iff_isUnit_det _).2 d.isUnit).map matrixDef_730) ?_))
  simp only [← sum_eq_lem_954, sum_eq_lem_494 hτ, sum_mulVec, ← mulVec_mulVec, fun i => by_contra fun e => z ⟨i, mem_univ i, k i e⟩, mulVec_zero,
    sum_const_zero]
end
include hτ in
theorem MatrixLinearNs556.euclid_norm_eq_lem_8 (g : MatrixLinearNs556 D₀ D ι ω ε G) : v ⬝ᵥ PureShimura.matrix_linear_mem_lem_2370 D.L ℝ *ᵥ v = ∑ i, (G.map (τ i) *ᵥ v) ⬝ᵥ PureShimura.matrix_linear_mem_lem_2370 D₀.L ℝ *ᵥ G.map (τ i) *ᵥ v ∧
    euclid_norm_eq_lem_8 D (coreArithmeticDef_224 ι y₀) v = ∑ i, euclid_norm_eq_lem_8 D₀ y₀ (G.map (τ i) *ᵥ v) := by
  have k : ∀ D : PolynomialRingsNs280, PureShimura.matrix_linear_mem_lem_2370 D.L ℝ = artin_galois_iff_lem_86 (PureShimura.matrix_linear_mem_lem_2370 D.L ℚ) := fun D => Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
  refine ⟨by simpa only [mul_one, k, g.matrix_linear_mem_lem_2370] using sum_eq_lem_380 hτ (X := 1) (Y := fun _ => 1) (by simp) v v, ?_⟩
  simp only [CoreArithmeticNs3740.euclid_norm_eq_lem_8, PolynomialRingsNs280.exp_norm_exists_lem_6, ← mul_neg, k, g.matrix_linear_mem_lem_2370]
  refine sum_eq_lem_380 hτ (fun i => ?_) v v
  have := matrix_linear_eq_lem_4822.2 (g.ad (y := coreArithmeticDef_224 ι y₀) (y₀ := y₀) (τ i))
  rw [g.polynomial_rings_eq_lem_3212] at this
  exact matrix_linear_eq_lem_4822.1 (matrix_linear_mem_lem_2188 (core_arithmetic_eq_lem_14088 matrix_linear_mem_lem_242 (matrix_linear_mem_lem_394 (matrix_linear_mem_lem_62 this 2) 2)) :)
variable {m₀ m : ℕ} {ρ₀ : Fin D₀.n → CoreArithmeticNs1920 m₀ ℚ} {h_eq_hyp_6376 a₀ : CoreArithmeticNs1920 m₀ ℚ} {z₀ : CoreArithmeticNs1920 m₀ ℝ} {t₀ : Fin 2 → CoreArithmeticNs1920 D₀.n ℚ} {e₀ : Fin 2 → CoreArithmeticNs1920 m₀ ℚ}
  {η : CoreArithmeticNs1920 m₀ F} {P : Matrix (Fin m₀) (Fin m) F} {s j : F} {ρ : Fin D.n → CoreArithmeticNs1920 m ℚ} {a : CoreArithmeticNs1920 m ℚ}
variable (ε G ρ₀ a₀ η P s j ρ a) in
structure LinearRecurrenceNs162 : Prop where
  v : MatrixLinearNs2718 η P
  a2 : η ∈ Algebra.adjoin F {mvpolyPolyMvpolyDef_106 F a₀ * mvpolyPolyMvpolyDef_106 F a₀}
  h : (ε, η) ∈ mvpoly_poly_lin_indep_le_lem F ρ₀
  core_arithmetic_eq_lem_9840 : mvpolyPolyMvpolyDef_106 F a₀ * mvpolyPolyMvpolyDef_106 F a₀ * η = j • η
  r : ∀ k, (prod_eq_of_mvpoly_poly_lem_28 F ρ₀ (Gᵀ k), ρ k) ∈ PolynomialRingsNs756 P
  a : (s • mvpolyPolyMvpolyDef_106 F a₀, a) ∈ PolynomialRingsNs756 P
  s : s ≠ 0 ∧ η ≠ 0 ∧ Algebra.adjoin ℚ {s ^ 2 * j} = ⊤
namespace LinearRecurrenceNs162
variable (V : LinearRecurrenceNs162 ε G ρ₀ a₀ η P s j ρ a) {A : CoreArithmeticNs1920 m₀ F} {c : CoreArithmeticNs1920 m ℚ}
include V
theorem core_arithmetic_eq_lem_22240 (h : Commute A (mvpolyPolyMvpolyDef_106 F a₀)) : Commute A η := linear_recurrence_eq_of_matrix_lem_16 h (det_eq_of_matrix_lem_74 V.a2)
theorem matrix_linear_prop_of_prime_lem_26 {b : CoreArithmeticNs1920 m₀ ℚ} (h : a₀ * b = b * a₀) : Commute (mvpolyPolyMvpolyDef_106 F b) η := V.core_arithmetic_eq_lem_22240 (Commute.map h.symm (coeff_sum_mem_lem_80 F))
theorem r' (x : IsPolynomialRingsEqPred490 D.n ℚ) : (prod_eq_of_mvpoly_poly_lem_28 F ρ₀ (G *ᵥ polynomialRingsDef_1212 F x), ∑ k, x k • ρ k) ∈ PolynomialRingsNs756 P := matrix_linear_iff_lem_120.2 (by rw [matrix_sum_eq_lem_72]; exact matrix_linear_prop_of_mvpoly_poly_lem_16 (fun k => matrix_linear_iff_lem_120.1 (V.r k)) _)
theorem core_arithmetic_eq_lem_25836 (τ : F →+* ℝ) (x) : P.map τ * combinatoricsGraphDef_26 ρ x = combinatoricsGraphDef_26 ρ₀ (G.map τ *ᵥ x) * P.map τ :=
  matrix_linear_prop_of_mvpoly_poly_lem_16 (R := ℝ) (fun k => (matrix_eq_lem_184 τ (V.r k)).trans (by rw [matrix_eq_lem_2130]; rfl)) x
theorem absAbsDef_14 : mvpolyPolyMvpolyDef_106 F a₀ * mvpolyPolyMvpolyDef_106 F a₀ * P = j • P := by rw [← V.v.fix, ← Matrix.mul_assoc, V.core_arithmetic_eq_lem_9840, Matrix.smul_mul]
theorem matrix_linear_eq_lem_2192 : ((s ^ 2 * j) • 1, a * a) ∈ PolynomialRingsNs756 P := matrix_linear_iff_lem_120.2 <| (matrix_linear_iff_lem_120.1 (artin_galois_le_lem_212 V.a V.a :)).trans (by
  rw [smul_mul_smul_comm, Matrix.smul_mul, V.absAbsDef_14, Matrix.smul_mul, Matrix.one_mul, smul_smul, pow_two])
theorem artinGaloisDef_26 (f : F) : ∃ Ω ∈ Algebra.adjoin ℚ {a}, (f • 1, Ω) ∈ PolynomialRingsNs756 P := by
  obtain ⟨Q, rfl⟩ := Algebra.adjoin_mem_exists_aeval _ _ (V.s.2.2.ge (Algebra.mem_top (x := f)))
  have := matrix_linear_mem_lem_2152 V.matrix_linear_eq_lem_2192 Q
  rw [← Algebra.algebraMap_eq_smul_one, aeval_algebraMap_apply, Algebra.algebraMap_eq_smul_one] at this
  exact ⟨_, det_eq_of_matrix_lem_74 (aeval_mem_adjoin_singleton _ _), this⟩
theorem up (h : A ∈ Algebra.adjoin F {mvpolyPolyMvpolyDef_106 F a₀}) : ∃ B ∈ Algebra.adjoin ℚ {a}, (A, B) ∈ PolynomialRingsNs756 P := by
  induction h using Algebra.adjoin_induction with
  | mem x h =>
    obtain ⟨Ω, u, w⟩ := V.artinGaloisDef_26 s⁻¹
    exact ⟨_, mul_mem u (Algebra.self_mem_adjoin_singleton _ _), matrix_linear_iff_lem_120.2 <| (matrix_linear_iff_lem_120.1 (artin_galois_le_lem_212 w V.a :)).trans (by
      rw [smul_mul_assoc, one_mul, inv_smul_smul₀ V.s.1, h])⟩
  | algebraMap r => exact Algebra.algebraMap_eq_smul_one (A := CoreArithmeticNs1920 m₀ F) r ▸ V.artinGaloisDef_26 r
  | add x y _ _ u w => exact let ⟨_, a, b⟩ := u; let ⟨_, c, d⟩ := w; ⟨_, add_mem a c, core_arithmetic_eq_lem_14088 b d⟩
  | mul x y _ _ u w => exact let ⟨_, a, b⟩ := u; let ⟨_, c, d⟩ := w; ⟨_, mul_mem a c, artin_galois_le_lem_212 b d⟩
theorem ideal_prime_eq_zero_lem (h : c * a = a * c) : ∃ C, (C, c) ∈ PolynomialRingsNs756 P ∧ C * mvpolyPolyMvpolyDef_106 F a₀ = mvpolyPolyMvpolyDef_106 F a₀ * C ∧
    ∀ b B, (mvpolyPolyMvpolyDef_106 F b, B) ∈ PolynomialRingsNs756 P → a₀ * b = b * a₀ → c * B = B * c → ∀ φ : F →ₗ[ℚ] ℚ, C.map φ * b = b * C.map φ := by
  obtain ⟨C, u, w⟩ := V.v.ideal_prime_eq_zero_lem fun f => (V.artinGaloisDef_26 f).imp fun _ k => ⟨k.2, linear_recurrence_eq_of_matrix_lem_16 h k.1⟩
  obtain ⟨a', k, l⟩ := V.up (Algebra.self_mem_adjoin_singleton _ _)
  exact ⟨C, u, V.v.matrix_linear_eq_lem_1240 u l w (V.matrix_linear_prop_of_prime_lem_26 rfl) (linear_recurrence_eq_of_matrix_lem_16 h k), fun b B p q r φ => polynomial_rings_eq_lem_4618 φ (V.v.matrix_linear_eq_lem_1240 u p w (V.matrix_linear_prop_of_prime_lem_26 q) r)⟩
theorem CoreArithmeticNs20 : P ≠ 0 := fun e => V.s.2.1 (by simpa using V.v.matrix_linear_eq_lem_3186 (A := 1) (B := 0) (by simp [e]))
variable (p : Pair D₀ m₀ ρ₀ h_eq_hyp_6376 a₀ z₀ t₀ e₀)
include p
theorem polynomialRingsDef_692 : ηᵀ * mvpolyPolyMvpolyDef_106 F h_eq_hyp_6376 = mvpolyPolyMvpolyDef_106 F h_eq_hyp_6376 * η := abs_eq_lem_298 (matrix_linear_eq_lem_13628 p.cm.2.2.1) V.a2
theorem det : (polynomial_rings_iff_lem_218 P h_eq_hyp_6376).det ≠ 0 := V.v.det (V.polynomialRingsDef_692 p) p.cm.2.1
theorem tensor_liouville_prop_lem_2 {σ : F →+* ℝ} (n : σ j < 0) : a ≠ 0 ∧ ∀ c ∈ Algebra.adjoin ℚ {a}, c ≠ 0 → IsUnit c := by
  refine ⟨fun e => smul_ne_zero (mul_ne_zero (pow_ne_zero 2 V.s.1) fun e : j = 0 => n.ne (by rw [e, map_zero])) V.CoreArithmeticNs20 (by
    simpa [e, matrix_sum_eq_zero_lem_10] using (matrix_linear_iff_lem_120.1 V.matrix_linear_eq_lem_2192).symm), fun c h c0 => ?_⟩
  have k : ∀ x y x' y' : F, (x • 1 + y • mvpolyPolyMvpolyDef_106 F a₀) * (x' • 1 + y' • mvpolyPolyMvpolyDef_106 F a₀) * P = ((x * x' + y * y' * j) • 1 + (x * y' + y * x') • mvpolyPolyMvpolyDef_106 F a₀) * P :=
    fun x y x' y' => by
      simp only [mul_add, add_mul, smul_mul_smul_comm, Matrix.add_mul, Matrix.smul_mul, V.absAbsDef_14, mul_one, one_mul, Matrix.one_mul]; module
  obtain ⟨x, y, h⟩ : ∃ x y : F, (x • 1 + y • mvpolyPolyMvpolyDef_106 F a₀, c) ∈ PolynomialRingsNs756 P := by
    clear c0
    induction h using Algebra.adjoin_induction with
    | mem x h => exact ⟨0, s, by rw [h, zero_smul, zero_add]; exact V.a⟩
    | algebraMap r => exact ⟨algebraMap ℚ F r, 0, by
        rw [zero_smul, add_zero, algebraMap_smul, ← Algebra.algebraMap_eq_smul_one]; exact algebraMap_mem (PolynomialRingsNs756 P) r⟩
    | add _ _ _ _ u w => exact let ⟨x, y, b⟩ := u; let ⟨x', y', d⟩ := w; ⟨x + x', y + y', by
        rw [add_smul, add_smul, add_add_add_comm]; exact core_arithmetic_eq_lem_14088 b d⟩
    | mul _ _ _ _ u w => exact let ⟨x, y, b⟩ := u; let ⟨x', y', d⟩ := w; ⟨_, _, matrix_linear_iff_lem_120.2 ((matrix_linear_iff_lem_120.1 (artin_galois_le_lem_212 b d :)).trans (k _ _ _ _))⟩
  have d : x ^ 2 - y ^ 2 * j ≠ 0 := fun e => c0 (V.v.cont_eq_zero_lem h polynomial_rings_iff_lem_170 (by
    have := congrArg σ e
    rw [map_sub, map_mul, map_pow, map_pow, map_zero] at this
    obtain rfl : y = 0 := by_contra fun k => by nlinarith [sq_nonneg (σ x), mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ((map_ne_zero σ).2 k)) n]
    obtain rfl : x = 0 := by simpa using e
    simp))
  obtain ⟨c', -, h'⟩ := V.up (add_mem (Subalgebra.smul_mem _ (one_mem _) (x / (x ^ 2 - y ^ 2 * j))) (Subalgebra.smul_mem _
    (Algebra.self_mem_adjoin_singleton _ _) (-y / (x ^ 2 - y ^ 2 * j))))
  refine .of_mul_eq_one c' (V.v.cont_eq_zero_lem (matrix_linear_iff_lem_120.2 ((matrix_linear_iff_lem_120.1 (artin_galois_le_lem_212 h h' :)).trans (k _ _ _ _))) matrix_linear_mem_lem_242 ?_)
  rw [show x * _ + _ = 1 by field_simp; ring, show x * _ + _ = 0 by ring, one_smul, zero_smul, add_zero]
variable (g : MatrixLinearNs556 D₀ D ι ω ε G)
include g
theorem sum_mem_lem_1598 (x) : prod_eq_of_mvpoly_poly_lem_28 F ρ₀ (G *ᵥ x) * η = prod_eq_of_mvpoly_poly_lem_28 F ρ₀ (G *ᵥ x) := by rw [(V.core_arithmetic_eq_lem_22240 (matrix_linear_exists_lem_314 p _)).eq, ← V.h, g.polynomial_rings_exists_lem]
theorem sum_le_lem_556 (u : IsPolynomialRingsEqPred490 D₀.n ℚ) : (mvpolyPolyMvpolyDef_106 F (∑ k, u k • ρ₀ k), ∑ k, (ι *ᵥ u) k • ρ k) ∈ PolynomialRingsNs756 P := matrix_linear_iff_lem_120.2 <| (matrix_linear_iff_lem_120.1 (V.r' _)).trans (by
  rw [← matrix_linear_eq_of_matrix_lem_294, mulVec_mulVec, g.i, V.h, ← (V.core_arithmetic_eq_lem_22240 (matrix_linear_exists_lem_314 p _)).eq, Matrix.mul_assoc, V.v.fix, matrix_sum_eq_lem_72])
theorem sum_mem_lem_1294 (k) : (mvpolyPolyMvpolyDef_106 F (ρ₀ k), ∑ i, ι i k • ρ i) ∈ PolynomialRingsNs756 P := by simpa [Pi.single_apply] using V.sum_le_lem_556 p g (Pi.single k 1)
omit g in
theorem J (τ : F →+* ℝ) {z} (h : P.map τ * z = z₀ * P.map τ) : P.map τ * matrixDef_326 ρ z y = matrixDef_326 ρ₀ z₀ (IsConvexMeasureExistsPred2 ε G y₀ τ y) * P.map τ := by
  have a : prod_eq_of_mvpoly_poly_lem_28 ℝ ρ₀ ((1 - ε.map τ) *ᵥ y₀) = (1 - η.map τ) * _ := matrix_linear_mem_lem_2824 matrix_linear_mem_lem_242 (matrix_sum_mem_lem_6 τ V.h) y₀
  have b : prod_eq_of_mvpoly_poly_lem_28 ℝ ρ₀ y₀ * η.map τ = η.map τ * prod_eq_of_mvpoly_poly_lem_28 ℝ ρ₀ y₀ := sum_eq_lem_786 ρ₀ y₀ ▸ Commute.sum_left univ _ _ fun k _ => Commute.smul_left
    (matrix_mem_lem_174 τ (ρ₀ k) ▸ (V.matrix_linear_prop_of_prime_lem_26 (p.lie k k).2.2).map τ.mapMatrix : Commute (mvpolyPolyMvpolyDef_106 ℝ (ρ₀ k)) (η.map τ)) _
  rw [matrixDef_326, matrixDef_326, Matrix.mul_add, Matrix.add_mul, h, Matrix.mul_smul, Matrix.smul_mul, V.core_arithmetic_eq_lem_25836, IsConvexMeasureExistsPred2, show combinatoricsGraphDef_26 ρ₀ (_ + _) = _ from map_add (prod_eq_of_mvpoly_poly_lem_28 ℝ ρ₀) _ _,
    a, sub_mul, ← b, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc _ (η.map τ), ← Matrix.map_mul, V.v.fix, one_mul, sub_self, add_zero]
  rfl
include hτ in
theorem mvpoly_poly_eq_lem_1896 {b B} (h : (mvpolyPolyMvpolyDef_106 F b, B) ∈ PolynomialRingsNs756 P) (c : a₀ * b = b * a₀) (v) :
    (combinatoricsGraphDef_26 ρ v ^ 2 * artin_galois_iff_lem_86 B).trace = ∑ i, (combinatoricsGraphDef_26 ρ₀ (G.map (τ i) *ᵥ v) ^ 2 * artin_galois_iff_lem_86 b).trace := by
  have k : ∀ k l, (artin_galois_iff_lem_86 (ρ k) * artin_galois_iff_lem_86 (ρ l) * artin_galois_iff_lem_86 B).trace = ∑ i, (prod_eq_of_mvpoly_poly_lem_28 ℝ ρ₀ ((G.map (τ i))ᵀ k) * prod_eq_of_mvpoly_poly_lem_28 ℝ ρ₀ ((G.map (τ i))ᵀ l) * artin_galois_iff_lem_86 b).trace := fun k l => by
    have := V.sum_mem_lem_1598 p g (Pi.single l 1)
    rw [mulVec_single_one] at this
    rw [sum_eq_lem_954, sum_eq_lem_954, sum_eq_lem_954, ← map_mul, ← map_mul, show (matrixDef_730 _).trace = _ from (AddMonoidHom.map_trace (Rat.castHom ℝ) _).symm,
      V.v.mvpoly_poly_eq_lem_4 (artin_galois_le_lem_212 (artin_galois_le_lem_212 (V.r k) (V.r l)) h), mul_assoc, (V.matrix_linear_prop_of_prime_lem_26 c).eq, ← mul_assoc, mul_assoc _ _ η, show prod_eq_of_mvpoly_poly_lem_28 F ρ₀ (Gᵀ l) * η = _ from this]
    refine (hτ _).trans (sum_congr rfl fun i _ => ?_)
    rw [AddMonoidHom.map_trace (τ i), Matrix.map_mul, Matrix.map_mul, matrix_eq_lem_2130, matrix_eq_lem_2130, matrix_mem_lem_174]; rfl
  simp only [show ∀ x, combinatoricsGraphDef_26 ρ₀ x = prod_eq_of_mvpoly_poly_lem_28 ℝ ρ₀ x from fun _ => rfl, matrix_sum_eq_lem_82]
  simp only [combinatoricsGraphDef_26, pow_two, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, trace_sum,
    trace_smul, k, smul_sum]
  exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
variable {t : Fin 2 → CoreArithmeticNs1920 D.n ℚ} {e : Fin 2 → CoreArithmeticNs1920 m ℚ} (he : ∀ i, (mvpolyPolyMvpolyDef_106 F (e₀ i), e i) ∈ PolynomialRingsNs756 P)
  (ht : ∀ i, (mvpolyPolyMvpolyDef_106 F (t₀ i), t i) ∈ PolynomialRingsNs756 G ∧ Commute (mvpolyPolyMvpolyDef_106 F (t₀ i)) ε) (f₀ : ∀ i, coreArithmeticDef_224 (t₀ i) y₀ = y₀)
include hτ he ht f₀
theorem matrix_linear_prop_lem_1924 {q : ℝ} {i} (h : ∀ k, ∀ u ∈ D₀.pp (IsConvexMeasureExistsPred2 ε G y₀ (τ k) y), coreArithmeticDef_224 (t₀ i) u = u →
    (combinatoricsGraphDef_26 ρ₀ u ^ 2 * artin_galois_iff_lem_86 (e₀ i)).trace = q * (u ⬝ᵥ matrix_linear_mem_lem_2370 D₀.L ℝ *ᵥ u)) (m : v ∈ D.pp y) (f : coreArithmeticDef_224 (t i) v = v) :
    (combinatoricsGraphDef_26 ρ v ^ 2 * artin_galois_iff_lem_86 (e i)).trace = q * (v ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ v) := by
  rw [V.mvpoly_poly_eq_lem_1896 hτ p g (he i) (p.inv i).2.2.2.2.2.1, (g.euclid_norm_eq_lem_8 hτ (y₀ := y₀)).1, mul_sum]
  exact sum_congr rfl fun k _ => h k _ (g.pp _ m) (core_arithmetic_eq_lem_24436 _ (ht i) (f₀ i) f).1
theorem mvpoly_poly_eq_lem_28 {σ : F →+* ℝ} (n : σ j < 0) {z} (hz : ∀ i, P.map (τ i) * z = z₀ * P.map (τ i)) (norm_abs_le_lem_50 : z ∈ Algebra.adjoin ℝ {artin_galois_iff_lem_86 a})
    (h₀ : y₀ ∈ D₀.X) (h₁ : coreArithmeticDef_224 ι y₀ ∈ D.X) (core_arithmetic_iff_lem_206 : ∀ i, D.MatrixLinearNs62 D (t i) ∧ t i * t i = 1 ∧ (∀ w ∈ IsMvpolyPolyExistsPred54 D, w * t i = t i * w) ∧ coreArithmeticDef_224 (t i) (coreArithmeticDef_224 ι y₀) = coreArithmeticDef_224 ι y₀)
    (absMeasurableDef : ∀ v ∈ D.pp (coreArithmeticDef_224 ι y₀), (∀ i, coreArithmeticDef_224 (t i) v = -v) → v = 0) (rk : (e 0).trace = (e 1).trace) : Pair D m ρ (polynomial_rings_iff_lem_218 P h_eq_hyp_6376) a z t e := by
  have sk : ∀ A B, (A, B) ∈ PolynomialRingsNs756 P → Aᵀ * mvpolyPolyMvpolyDef_106 F h_eq_hyp_6376 = -(mvpolyPolyMvpolyDef_106 F h_eq_hyp_6376 * A) → Bᵀ * polynomial_rings_iff_lem_218 P h_eq_hyp_6376 + polynomial_rings_iff_lem_218 P h_eq_hyp_6376 * B = 0 := fun A B h k => by
    rw [matrix_linear_eventually_lem_2 h (matrix_linear_mem_lem_2188 h) (k.trans (mul_neg _ _).symm), mul_neg, neg_add_cancel]
  have complexAnalyticDef_42 : ∀ i, e i * e i = e i := fun i => V.v.cont_eq_zero_lem (artin_galois_le_lem_212 (he i) (he i)) (he i) ((matrix_eq_lem_2100 _ _).symm.trans (congrArg _ (p.inv i).2.2.2.1))
  have matrix_linear_eq_lem_13958 := fun i => (p.inv i).2.2.2.2.2.1
  have h_step_hyp_22512 : ∀ i k, P.map (τ k) * artin_galois_iff_lem_86 (e i) = artin_galois_iff_lem_86 (e₀ i) * P.map (τ k) := fun i k => (matrix_eq_lem_184 _ (he i)).trans (by rw [matrix_mem_lem_174]; rfl)
  have d := V.det p
  refine ⟨fun i k => ⟨V.v.cont_eq_zero_lem (matrix_linear_mem_lem_2824 (artin_galois_le_lem_212 (V.r i) (V.r k)) (artin_galois_le_lem_212 (V.r k) (V.r i))) (V.r' fun l => D.L.c i l k) ?_,
    sk _ _ (V.r i) (matrix_linear_eq_lem_11754 p _), V.v.polynomialRingsDef_124 V.a (V.r i) ((matrix_linear_exists_lem_314 p _).symm.smul_left s)⟩, ⟨?_, d, sk _ _ V.a (by
      rw [transpose_smul, smul_mul_assoc, matrix_linear_eq_lem_13628 p.cm.2.2.1, mul_smul_comm, smul_neg]), complex_analytic_eq_zero_of_mvpoly_poly_lem_12 (V.tensor_liouville_prop_lem_2 p n).1 (V.tensor_liouville_prop_lem_2 p n).2, ?_, norm_abs_le_lem_50, ω (s ^ 2 * j),
      (g.cen _).2 ⟨_, rfl⟩, fun i => V.v.cont_eq_zero_lem (V.r' _) (artin_galois_le_lem_212 V.matrix_linear_eq_lem_2192 (V.r i)) ?_, fun w m => ?_⟩, fun i => ⟨(core_arithmetic_iff_lem_206 i).1, (core_arithmetic_iff_lem_206 i).2.1, (core_arithmetic_iff_lem_206 i).2.2.1,
      complexAnalyticDef_42 i, matrix_linear_eventually_lem_2 (he i) (he i) ((matrix_eq_lem_2100 _ᵀ _).symm.trans ((congrArg _ (p.inv i).2.2.2.2.1).trans (matrix_eq_lem_2100 _ _))),
      V.v.polynomialRingsDef_124 V.a (he i) ((Commute.map (matrix_linear_eq_lem_13958 i) (coeff_sum_mem_lem_80 F)).smul_left s), fun x => ?_⟩, fun i y hy f => ?_,
    p.prop.imp fun q h => ⟨h.1, fun i y hy f v => V.matrix_linear_prop_lem_1924 hτ p g he ht f₀ fun k => h.2 i _ (g.convex_measure_mem_lem_12 _ h₀ h₁ hy) (core_arithmetic_eq_lem_24436 _ (ht i) (f₀ i) f).2⟩,
    Nat.cast_injective ((matrix_linear_eq_lem_11092 (complexAnalyticDef_42 0)).symm.trans (rk.trans (matrix_linear_eq_lem_11092 (complexAnalyticDef_42 1)))), ?_, _, h₁, fun i => (core_arithmetic_iff_lem_206 i).2.2.2, absMeasurableDef⟩
  · rw [show polynomialRingsDef_1212 F _ = ad D.L F (Pi.single i 1) *ᵥ Pi.single k 1 by ext; simp [ad, polynomialRingsDef_1212, Pi.single_apply], mulVec_mulVec, g.l, ← mulVec_mulVec,
      matrix_linear_eq_zero_lem_1684 p, mulVec_single_one, mulVec_single_one]; rfl
  · rw [polynomial_rings_iff_lem_218, ← transpose_map, transpose_mul, transpose_mul, transpose_transpose, show (mvpolyPolyMvpolyDef_106 F h_eq_hyp_6376)ᵀ = -mvpolyPolyMvpolyDef_106 F h_eq_hyp_6376 from
      (congrArg (mvpolyPolyMvpolyDef_106 F) p.cm.1).trans (map_neg (coeff_sum_mem_lem_80 F) _), Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    exact Matrix.map_neg _ (map_neg _) _
  · rw [matrix_sum_eq_lem_208 hτ hz, sum_eq_lem_494 hτ, mul_sum, ← sum_add_distrib]
    exact sum_eq_zero fun i _ => by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, hz, transpose_mul, Matrix.mul_assoc _ z₀ᵀ, ← Matrix.add_mul, ← Matrix.mul_add,
        p.cm.2.2.2.2.1, Matrix.mul_zero, Matrix.zero_mul]
  · rw [smul_mul_assoc, one_mul, ← map_smul]
    exact congrArg _ (funext fun k => congrFun₂ (g.o _) k i)
  · obtain ⟨f, rfl⟩ := (g.cen w).1 m
    obtain ⟨Q, rfl⟩ := Algebra.adjoin_mem_exists_aeval _ _ (V.s.2.2.ge (Algebra.mem_top (x := f)))
    exact (aeval_algHom_apply ω.toRatAlgHom _ Q ▸ aeval_mem_adjoin_singleton ℚ _ : ω.toRatAlgHom _ ∈ Algebra.adjoin ℚ _)
  · have k : mvpolyPolyMvpolyDef_106 F (t₀ i) *ᵥ G *ᵥ polynomialRingsDef_1212 F x = G *ᵥ polynomialRingsDef_1212 F (t i *ᵥ x) := by rw [mulVec_mulVec, ← matrix_linear_iff_lem_120.1 (ht i).1, ← matrix_linear_eq_of_matrix_lem_294, mulVec_mulVec]
    exact ⟨fun h => V.v.polynomialRingsDef_124 (V.r' x) (he i) ((matrix_linear_iff_lem_1178 p i _).1 (by rw [k,        h])), fun h => g.g.matrix_eq_lem_410 (k.symm.trans ((matrix_linear_iff_lem_1178 p i _).2
      (V.v.matrix_linear_eq_lem_1240 (V.r' x) (he i) (V.sum_mem_lem_1598 p g _) (V.matrix_linear_prop_of_prime_lem_26 (matrix_linear_eq_lem_13958 i)) h)))⟩
  · have k := fun k => p.two i _ (g.convex_measure_mem_lem_12 (τ k) h₀ h₁ hy) (core_arithmetic_eq_lem_24436 _ (ht i) (f₀ i) f).2
    have J := fun k => V.J (y := y) (y₀ := y₀) p (τ k) (hz k)
    exact ⟨matrix_inj_eq_lem_10 hτ d fun l => (matrix_linear_eq_lem_4822.1 (artin_galois_le_lem_212 (matrix_linear_mem_lem_62 (matrix_linear_eq_lem_4822.2 (J l) :) 2) (matrix_linear_eq_lem_4822.2 (h_step_hyp_22512 i l) :) :)).trans
      ((congrArg (· * _) (k l).1).trans (by rw [Matrix.mul_neg, Matrix.neg_mul, h_step_hyp_22512])), fun v u n => IsSumLePred hτ d J n fun l =>
      (k l).2 _ (by rw [mulVec_mulVec, ← h_step_hyp_22512, ← mulVec_mulVec, u])⟩
  have e0 := (p.inv 0).2.2.2.1
  obtain ⟨w, -, hw⟩ := matrix_linear_exists_of_finrank_submodule_lem_4 (fun _ => polynomialRingsDef_528 p.cm.2.2.2.1) (W := tensorKronecker (e₀ 1) (e₀ 0)) (fun c m v h => by
    rw [abs_sum_iff_lem_2 e0] at h ⊢
    simp only [mulVec_mulVec, fun i => linear_recurrence_eq_of_matrix_lem_16 (matrix_linear_eq_lem_13958 i).symm m]
    rw [← mulVec_mulVec, ← mulVec_mulVec, h.1, h.2]; exact ⟨rfl, mulVec_zero _⟩) (by have := finrank_eq_lem_188 (e₀ 1) (e₀ 0); have := p.cross.2.1; omega)
  obtain ⟨x₀, hx⟩ := V.v.combinatorics_graph_eq_lem_462 (polynomialRingsDef_1212 F w)
  refine (finrank_eq_lem_188 (e 1) _).trans_le (Nat.add_le_add_left (prime_le_lem_8 (w := x₀) fun x h => ?_) _)
  rw [abs_sum_iff_lem_2 (complexAnalyticDef_42 0)] at h
  have k : ∀ A B x, (A, B) ∈ PolynomialRingsNs756 P → A *ᵥ P *ᵥ polynomialRingsDef_1212 F x = P *ᵥ polynomialRingsDef_1212 F (B *ᵥ x) := fun A B x h => by
    rw [mulVec_mulVec, ← matrix_linear_iff_lem_120.1 h, ← matrix_linear_eq_of_matrix_lem_294, mulVec_mulVec]
  obtain ⟨A, m, u⟩ := artin_galois_exists_lem_598 (W := mvpolyPolyDef_42 (mvpolyPolyMvpolyDef_106 F a₀) (polynomialRingsDef_1212 F w)) (x := P *ᵥ polynomialRingsDef_1212 F x) fun φ => by
    obtain ⟨c, m, u⟩ := hw ((abs_sum_iff_lem_2 e0).2 ⟨(matrix_linear_eq_of_matrix_lem_968 φ _ _).symm.trans (by rw [k _ _ x (he 0), h.1]), (matrix_linear_eq_of_matrix_lem_968 φ _ _).symm.trans (by
      rw [k _ _ x (he 1), h.2]; ext; simp [polynomialRingsDef_1212, mulVec, dotProduct])⟩)
    exact ⟨_, matrix_linear_mem_lem_538 m, (matrix_linear_eq_of_matrix_lem_294 _ _).trans (congrArg (polynomialRingsDef_1212 F) u)⟩
  obtain ⟨B, m', h'⟩ := V.up m
  refine ⟨B, m', V.v.matrix_eq_lem_410 ((k _ _ _ h').symm.trans ?_)⟩
  rw [hx, mulVec_mulVec, (V.core_arithmetic_eq_lem_22240 (linear_recurrence_eq_of_matrix_lem_16 rfl m).symm).eq, ← mulVec_mulVec, show A *ᵥ _ = _ from u, mulVec_mulVec, V.v.fix]
end LinearRecurrenceNs162

end PureShimura.MatrixLinearNs1676.MatrixLinearNs150
