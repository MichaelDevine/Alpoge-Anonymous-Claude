import Proofs.MatrixLinear.MatrixLinearNs1282LinearRecurrenceNs94

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568.MatrixLinearNs1282
open Matrix Polynomial
open L (MatrixLinearNs2814)
open E (AlgClosureLoc10)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)

theorem core_arithmetic_eq_lem_9924 {R : Type} [Ring R] {e k d : R} (a : e * k = k * e) (b : e * d = d * e) (c : k * (1 - e) = 1 - e)
    (h : e * (d * k) = e * (k * d) ∨ d * k * e = k * d * e) : d * k = k * d := by
  have p : e * (d * k) = d * k * e := by rw [← mul_assoc, b, mul_assoc, a, mul_assoc]
  have q : e * (k * d) = k * d * e := by rw [← mul_assoc, a, mul_assoc, b, mul_assoc]
  rw [p, q, or_self] at h
  calc d * k = d * (k * (1 - e)) + d * k * e := by noncomm_ring
    _ = k * (1 - e) * d + k * (e * d) := by rw [c, h, b, mul_sub, sub_mul, b, mul_one, one_mul, mul_assoc]
    _ = k * d := by noncomm_ring
theorem core_arithmetic_lt_lem_20 {u : ℂ} {c : ℕ} (u0 : u ≠ 0) (h : ∀ k, 0 < k → k ≤ 2 * c → u ^ k ≠ 1) : Set.InjOn (fun i : ℤ => u ^ i) (Set.Icc (-c) c) := by
  have p : ∀ i ∈ Set.Icc (-c : ℤ) c, ∀ j ∈ Set.Icc (-c : ℤ) c, u ^ i = u ^ j → ¬ i < j := fun i a j b e n =>
    h (j - i).toNat (by omega) (by have := a.1; have := b.2; omega) (by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_sub₀ u0, e, div_self (zpow_ne_zero _ u0)])
  exact fun i a j b e => le_antisymm (not_lt.1 (p j b i a e.symm)) (not_lt.1 (p i a j b e))
theorem norm_le_lem_1184 {l : ℕ} [Fact l.Prime] {a : ℤ} {q : ℕ} (h : a ∣ q) (q0 : 0 < q) : 0 < ‖(a : ℚ_[l])‖ ∧ ‖(a : ℚ_[l])‖⁻¹ ≤ ‖(q : ℚ_[l])‖⁻¹ := by
  obtain ⟨k, e⟩ := h
  have p : 0 < ‖(q : ℚ_[l])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 q0.ne')
  have : ‖(q : ℚ_[l])‖ ≤ ‖(a : ℚ_[l])‖ := by
    rw [← Int.cast_natCast, e, Int.cast_mul, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (Padic.norm_int_le_one _)
  exact ⟨p.trans_le this, inv_anti₀ p this⟩

variable {D D₁ : PolynomialRingsNs280} {F : AlgClosureLoc10} {ε : CoreArithmeticNs1920 D.n ℂ} {q : ℕ} (b : MatrixLinearNs2072 D D₁ F ε q) {l : ℕ} [Fact l.Prime] (v : CoreArithmeticNs226 l) {a : Type}
def mvpolyPolyDef_720 (y : IsPolynomialRingsEqPred490 D₁.n ℚ_[l]) : IsPolynomialRingsEqPred490 D.n ℂ := b.J' *ᵥ (v.κ ∘ y)
def PolynomialRingsNs756 (A : CoreArithmeticNs1920 D₁.n ℚ_[l]) (A₀ : CoreArithmeticNs1920 D.n ℂ) : Prop := b.J' * A.map v.κ = A₀ * b.J'
def CoreArithmeticNs3204 (y : IsPolynomialRingsEqPred490 D₁.n ℚ_[l]) (y₀ : IsPolynomialRingsEqPred490 D.n ℂ) (F₀ : AlgClosureLoc10) : Prop :=
  ∀ σ : LinearRecurrenceNs94, b.J'.map σ *ᵥ (v.κ ∘ y) = 0 ∨ ∃ ρ, v.ArtinGaloisNs78 ρ ∧ CoreArithmeticNs3388 F₀ σ ρ ∧ b.J'.map σ *ᵥ (v.κ ∘ y) = ρ ∘ y₀
variable {b v} {A B e₁ e : CoreArithmeticNs1920 D₁.n ℚ_[l]} {A₀ B₀ e₀ : CoreArithmeticNs1920 D.n ℂ} {x y h : IsPolynomialRingsEqPred490 D₁.n ℚ_[l]} {y₀ : IsPolynomialRingsEqPred490 D.n ℂ} {F₀ : AlgClosureLoc10}
theorem PolynomialRingsNs756.mul (p : PolynomialRingsNs756 b v A A₀) (r : PolynomialRingsNs756 b v B B₀) : PolynomialRingsNs756 b v (A * B) (A₀ * B₀) := by
  unfold PolynomialRingsNs756 at *; rw [complexAnalyticDef_6, ← Matrix.mul_assoc, p, Matrix.mul_assoc, r, Matrix.mul_assoc]
theorem PolynomialRingsNs756.suppCoeffDef (p : PolynomialRingsNs756 b v A A₀) (y : IsPolynomialRingsEqPred490 D₁.n ℚ_[l]) : mvpolyPolyDef_720 b v (A *ᵥ y) = A₀ *ᵥ mvpolyPolyDef_720 b v y := by
  unfold PolynomialRingsNs756 mvpolyPolyDef_720 at *; rw [matrix_linear_eq_lem_120, mulVec_mulVec, p, mulVec_mulVec]
theorem PolynomialRingsNs756.threeSiteGhzOrWittVar (p : PolynomialRingsNs756 b v A A₀) (r : PolynomialRingsNs756 b v A B₀) : A₀ * ε = B₀ * ε := by
  rw [← b.combinatoricsGraphDef_306.1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← p, ← r]
theorem matrix_eq_lem_2988 : PolynomialRingsNs756 b v 0 0 := by unfold PolynomialRingsNs756; rw [matrix_abs_lt_lem_2, Matrix.mul_zero, Matrix.zero_mul]
theorem core_arithmetic_eq_zero_lem_656 {g : MatrixLinearNs1452 D₁.n} (h : b.CoreArithmeticNs3786 g A₀) : PolynomialRingsNs756 b v (convexMeasureDef_662 l g).1 A₀ := by unfold PolynomialRingsNs756; rw [matrix_eq_lem_396, h.2]
theorem core_arithmetic_eq_zero_lem_948 : mvpolyPolyDef_720 b v 0 = 0 := by unfold mvpolyPolyDef_720; rw [artin_galois_eq_zero_lem, mulVec_zero]
theorem core_arithmetic_le_lem_2116 : mvpolyPolyDef_720 b v (x - y) = mvpolyPolyDef_720 b v x - mvpolyPolyDef_720 b v y := by unfold mvpolyPolyDef_720; rw [IsArtinGaloisIffPred126, mulVec_sub]
theorem CoreArithmeticNs3204.convex_measure_le_lem_54 (p : CoreArithmeticNs3204 b v y y₀ F₀) {r : ℝ} (abelianHeightsDef_526 : 0 ≤ r) (h : ConvexMeasureSitesNs v.toVal r y₀) : ConvexMeasureSitesNs (polynomialRingsDef_1212 l) (l ^ q.factorization l * r) y :=
  matrix_iff_lem_16.1 <| convex_measure_prop_of_abs_lem_18 b abelianHeightsDef_526 fun σ => by
    rcases p σ with e | ⟨ρ, d, -, e⟩ <;> rw [e]
    exacts [fun i => (map_zero _).trans_le abelianHeightsDef_526, (matrix_iff_lem_136 d).2 h]
theorem CoreArithmeticNs3204.sum_prop_of_coeff_lem (hε : ε ∈ cen D.L ℂ) (p : CoreArithmeticNs3204 b v y y₀ F₀) {c : ℕ} (h : MatrixLinearNs2588 D.L c y₀) : MatrixLinearNs2588 D₁.L c y :=
  (matrix_iff_lem_164 v.κ).1 <| matrix_prime_abs_le_lem b hε fun σ => by
    rcases p σ with e | ⟨ρ, -, -, e⟩ <;> rw [e]
    exacts [matrix_linear_eq_lem_3968 c, (matrix_iff_lem_164 ρ).2 h]
theorem core_arithmetic_mem_lem_1170 (hε : ε ∈ cen D.L ℂ) (y : IsPolynomialRingsEqPred490 D₁.n ℚ_[l]) : PolynomialRingsNs756 b v (ad D₁.L ℚ_[l] y) (ad D.L ℂ (mvpolyPolyDef_720 b v y)) := by
  unfold PolynomialRingsNs756; rw [val_eq_lem_8]; exact hom b hε (.refl ℂ) _
theorem core_arithmetic_ne_zero_lem_338 (hε : ε ∈ cen D.L ℂ) {i : ℤ} (m : y ∈ wt D₁.L h i) : mvpolyPolyDef_720 b v y ∈ wt D.L (mvpolyPolyDef_720 b v h) i :=
  matrix_linear_mem_of_matrix_lem_32 (hom b hε (.refl ℂ) _) ((matrix_linear_mem_lem_306 v.κ).2 m)
theorem CoreArithmeticNs3204.polynomial_rings_exists_lem (p : CoreArithmeticNs3204 b v y y₀ F₀) (sumDef_200 : y₀ ≠ 0) (f : ∀ i j, y₀ i * y₀ j ∈ F₀) {δ : MatrixLinearNs1452 D₁.n} (u : b.CoreArithmeticNs3786 δ A₀) {P : ℂ[X]}
    (e : aeval A₀ P = ad D.L ℂ y₀) {k : PolynomialRingsNs2040 D₁.n l} (g : k ∈ G D₁.L ℚ_[l]) (c : (convexMeasureDef_662 l δ).1 * k.1 = k.1 * (convexMeasureDef_662 l δ).1) : k.1 *ᵥ y = y := by
  have H (K) (g : K ∈ G D₁.L ℂ) (c : K.1 * polynomial_rings_eq_of_matrix_lem_166 δ.1 = polynomial_rings_eq_of_matrix_lem_166 δ.1 * K.1) : K.1 *ᵥ b.J *ᵥ y₀ = b.J *ᵥ y₀ := by
    refine PureShimura.L.matrix_inj_exists_lem D₁.mem (K.isUnit.mul_right_cancel ?_)
    rw [← (submodule_iff_lem_66.1 g).1, b.combinatoricsGraphDef_306.2.2.2.2.2.2, ← e, Matrix.mul_assoc b.J, ← absDef_436 u.2 P, ← Matrix.mul_assoc b.J, ← mul_assoc,
      ← (submodule_iff_lem_66.1 g).2 _ b.combinatoricsGraphDef_306.2.2.2.2.1, mul_assoc, absDef_436 c P, mul_assoc]
  have c' : k.1.map v.κ * polynomial_rings_eq_of_matrix_lem_166 δ.1 = polynomial_rings_eq_of_matrix_lem_166 δ.1 * k.1.map v.κ := by rw [← matrix_eq_lem_396 (v := v), ← complexAnalyticDef_6, ← complexAnalyticDef_6, c]
  refine artin_galois_mem_lem_416 v.κ ?_
  rw [matrix_linear_eq_lem_120, zmodZmodDef_68 b (v.κ ∘ y), mulVec_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rcases p σ with e | ⟨ρ, -, r, e⟩ <;> rw [e]
  · rw [mulVec_zero, mulVec_zero]
  obtain ⟨j, hj⟩ := Function.ne_iff.1 sumDef_200
  have s : ρ ∘ y₀ = (σ (y₀ j) / ρ (y₀ j)) • σ ∘ y₀ := funext fun i => by
    rw [Pi.smul_apply, Function.comp_apply, Function.comp_apply, smul_eq_mul, div_mul_eq_mul_div, ← map_mul, r _ (f j i), map_mul,
      mul_div_cancel_left₀ _ ((_root_.map_ne_zero ρ).2 hj)]
  have : (k.1.map v.κ).map σ.symm *ᵥ b.J *ᵥ y₀ = b.J *ᵥ y₀ := H _ (matrix_linear_mem_lem_1398 (σ.symm : ℂ →+* ℂ) (matrix_linear_mem_lem_1398 v.κ g))
    (show (k.1.map v.κ).map σ.symm * _ = _ * (k.1.map v.κ).map σ.symm by rw [← matrix_eq_lem_348 σ.symm, ← complexAnalyticDef_6, ← complexAnalyticDef_6, c'])
  rw [s, mulVec_smul, mulVec_smul, ← matrix_linear_eq_lem_120, ← submodule_le_lem_138 σ (k.1.map v.κ), ← matrix_linear_eq_lem_120, this]

variable (t : CoreArithmeticNs3552 b v e₁)
include t
theorem CoreArithmeticNs3552.core_arithmetic_eq_lem_7968 (p : e₁ *ᵥ x = x) (r : e₁ *ᵥ y = y) (h : mvpolyPolyDef_720 b v x = mvpolyPolyDef_720 b v y) : x = y := by rw [← p, ← r]; exact t.matrix_linear_eq_lem_4294 h
theorem CoreArithmeticNs3552.core_arithmetic_le_lem_2538 (p : e₁ * A = A) (r : e₁ * B = B) (h : PolynomialRingsNs756 b v A A₀) (h' : PolynomialRingsNs756 b v B B₀) (e : A₀ = B₀) : A = B := by
  rw [← p, ← r]; exact t.matrix_abs_lt_lem_52 (h.trans (e ▸ h'.symm))
theorem CoreArithmeticNs3552.val_lt_lem_128 (p : e₁ *ᵥ y = y) (le : F₀ ≤ F) : CoreArithmeticNs3204 b v y (mvpolyPolyDef_720 b v y) F₀ := fun σ =>
  (t.cases p σ).imp_right fun ⟨ρ, a, c, d⟩ => ⟨ρ, a, fun z m => c z (le m), d⟩
theorem CoreArithmeticNs3552.artinGaloisDef_58 (p : e₁ * A = A) {r : ℝ} (abelianHeightsDef_526 : 0 ≤ r) (h : MatrixLinearNs2280 v.toVal r (b.J' * A.map v.κ)) : MatrixLinearNs2280 (polynomialRingsDef_1212 l) (l ^ q.factorization l * r) A :=
  fun i j => (t.val_lt_lem_128 (y := fun i => A i j) (funext fun i => congrFun (congrFun p i) j) le_rfl).convex_measure_le_lem_54 abelianHeightsDef_526 (fun i => h i j) i
variable (hε : ε ∈ cen D.L ℂ)
include hε
theorem CoreArithmeticNs3552.abs_lt_lem_228 {i : ℤ} (p : e₁ *ᵥ y = y) (m : mvpolyPolyDef_720 b v y ∈ wt D.L (mvpolyPolyDef_720 b v h) i) : y ∈ wt D₁.L h i :=
  matrix_linear_iff_lem_1094.2 <| t.core_arithmetic_eq_lem_7968 (by rw [mulVec_mulVec, t.combinatoricsGraphDef_36 hε, ← mulVec_mulVec, p]) (by rw [mulVec_smul, p]) <| by
    rw [(core_arithmetic_mem_lem_1170 hε h).suppCoeffDef, matrix_linear_iff_lem_1094.1 m]; unfold mvpolyPolyDef_720; rw [submodule_mem_lem_406, mulVec_smul, map_intCast]
theorem CoreArithmeticNs3552.polynomial_rings_exists_lem {g : PolynomialRingsNs2040 D₁.n l} (m : g ∈ G D₁.L ℚ_[l]) (r : PolynomialRingsNs756 b v g.1 A₀) (p : e₁ *ᵥ y = y) (h : A₀ *ᵥ mvpolyPolyDef_720 b v y = mvpolyPolyDef_720 b v y) :
    g.1 *ᵥ y = y := t.core_arithmetic_eq_lem_7968 (by rw [mulVec_mulVec, (submodule_iff_lem_66.1 m).2 _ (t.combinatoricsGraphDef_36 hε), ← mulVec_mulVec, p]) p ((r.suppCoeffDef y).trans h)
theorem CoreArithmeticNs3552.core_arithmetic_eq_lem_276 {δ : MatrixLinearNs1452 D₁.n} (u : b.CoreArithmeticNs3786 δ A₀) {P : ℂ[X]} (e : aeval (ad D.L ℂ (mvpolyPolyDef_720 b v h)) P = A₀) {k : PolynomialRingsNs2040 D₁.n l}
    (g : k ∈ G D₁.L ℚ_[l]) (o : k.1 * (1 - e₁) = 1 - e₁) (f : k.1 *ᵥ h = h) : (convexMeasureDef_662 l δ).1 * k.1 = k.1 * (convexMeasureDef_662 l δ).1 := by
  refine core_arithmetic_eq_lem_9924 ((submodule_iff_lem_66.1 g).2 _ (t.combinatoricsGraphDef_36 hε)) ((submodule_iff_lem_66.1 (matrix_linear_mem_lem_1398 _ u.1)).2 _ (t.combinatoricsGraphDef_36 hε)) o (.inl (t.matrix_abs_lt_lem_52 ?_))
  have p : b.J' * polynomial_rings_eq_of_matrix_lem_166 δ.1 = b.J' * aeval (ad D₁.L ℂ (v.κ ∘ h)) P := by
    rw [u.2, ← e]; exact (absDef_436 (hom b hε (.refl ℂ) _) P).symm
  have r : k.1.map v.κ * ad D₁.L ℂ (v.κ ∘ h) = ad D₁.L ℂ (v.κ ∘ h) * k.1.map v.κ := by rw [← val_eq_lem_8, ← complexAnalyticDef_6, ← complexAnalyticDef_6, (submodule_iff_lem_66.1 g).1, f]
  obtain ⟨K, s⟩ : ∃ K : CoreArithmeticNs1920 D.n ℂ, b.J' * k.1.map v.κ = K * b.J' := ⟨_, val_mem_lem b (.refl ℂ) ((submodule_iff_lem_66.1 (matrix_linear_mem_lem_1398 v.κ g)).2 _ b.combinatoricsGraphDef_306.2.2.2.2.1)⟩
  rw [complexAnalyticDef_6, complexAnalyticDef_6, matrix_eq_lem_396, ← Matrix.mul_assoc, ← Matrix.mul_assoc, p, s, Matrix.mul_assoc, Matrix.mul_assoc, p, ← absDef_436 r P,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, s]
theorem CoreArithmeticNs3552.polynomial_rings_eq_lem_72 {c c' : ℕ} {E E' : IsPolynomialRingsEqPred490 D₁.n ℚ_[l]} {P : Prop} (T : SchemesCurvesNs588 D.L c e₀ (mvpolyPolyDef_720 b v h) (mvpolyPolyDef_720 b v x) (mvpolyPolyDef_720 b v E) (mvpolyPolyDef_720 b v E') P) (le : c ≤ c')
    (r : PolynomialRingsNs756 b v e e₀) (complexAnalyticDef_42 : ε * e₀ = e₀) (he : e₁ * e = e) (hh : e₁ *ᵥ h = h) (hx : e₁ *ᵥ x = x) (hE : e₁ *ᵥ E = E)
    (hF : e₁ *ᵥ E' = E') : SchemesCurvesNs588 D₁.L c' e h x E E' P := by
  have s1 {y} (h : e *ᵥ y = y) : e₁ *ᵥ y = y := by rw [← h, mulVec_mulVec, he]
  have deriv_norm_integral_le_lem_2 {y} (h : e *ᵥ y = y) : e₀ *ᵥ mvpolyPolyDef_720 b v y = mvpolyPolyDef_720 b v y := by rw [← r.suppCoeffDef, h]
  have up {y} (h : e₁ *ᵥ y = y) (p : e₀ *ᵥ mvpolyPolyDef_720 b v y = mvpolyPolyDef_720 b v y) : e *ᵥ y = y :=
    t.core_arithmetic_eq_lem_7968 (by rw [mulVec_mulVec, he]) h ((r.suppCoeffDef y).trans p)
  have nz {y} (h : e *ᵥ y = y) (p : mvpolyPolyDef_720 b v y = 0) : y = 0 := t.core_arithmetic_eq_lem_7968 (s1 h) (mulVec_zero _) (p.trans core_arithmetic_eq_zero_lem_948.symm)
  have s2 (a) : e₁ * (ad D₁.L ℚ_[l] a * e) = ad D₁.L ℚ_[l] a * e := by rw [← mul_assoc, t.combinatoricsGraphDef_36 hε, mul_assoc, he]
  have witt_subspace_eq_lem_2272 (a) : e₁ * (e * a) = e * a := by rw [← mul_assoc, he]
  have e' : e₀ * ε = e₀ := ((isUnit_iff_isUnit_det _).2 (PureShimura.L.det_ne_zero_lem_14 D.mem).isUnit).mul_left_cancel (by
    rw [← mul_assoc, ← T.ideal_mem_of_mvpoly_poly_lem_26.2.1, mul_assoc, ← matrix_linear_iff_lem_858 hε, ← mul_assoc, ← transpose_mul, complexAnalyticDef_42])
  refine ⟨⟨t.core_arithmetic_le_lem_2538 (witt_subspace_eq_lem_2272 _) he (r.mul r) r T.ideal_mem_of_mvpoly_poly_lem_26.1, matrix_iff_lem_90 v.κ ?_, fun a p => ⟨t.core_arithmetic_le_lem_2538 (s2 a) (witt_subspace_eq_lem_2272 _) ((core_arithmetic_mem_lem_1170 hε a).mul r) (r.mul (core_arithmetic_mem_lem_1170 hε a))
      (T.ideal_mem_of_mvpoly_poly_lem_26.2.2 _ (deriv_norm_integral_le_lem_2 p)).1, fun z => nz p ((T.ideal_mem_of_mvpoly_poly_lem_26.2.2 _ (deriv_norm_integral_le_lem_2 p)).2 ?_)⟩⟩, ⟨up hh T.mem.1, up hE T.mem.2.1, up hF T.mem.2.2.1,
      t.core_arithmetic_le_lem_2538 (s2 _) (mul_zero _) ((core_arithmetic_mem_lem_1170 hε _).mul r) matrix_eq_lem_2988 (by rw [core_arithmetic_le_lem_2116, r.suppCoeffDef, T.mem.2.2.2.1]),
      fun z => T.mem.2.2.2.2.1 (z ▸ core_arithmetic_eq_zero_lem_948), fun z => T.mem.2.2.2.2.2 (z ▸ core_arithmetic_eq_zero_lem_948)⟩,
    ⟨(t.val_lt_lem_128 hh le_rfl).sum_prop_of_coeff_lem hε (matrix_linear_eq_lem_10942 T.sum_prop_of_coeff_lem.1 le), (t.val_lt_lem_128 hx le_rfl).sum_prop_of_coeff_lem hε T.sum_prop_of_coeff_lem.2.1, t.abs_lt_lem_228 hε hx T.sum_prop_of_coeff_lem.2.2.1, t.abs_lt_lem_228 hε hE T.sum_prop_of_coeff_lem.2.2.2.1,
      t.abs_lt_lem_228 hε hF T.sum_prop_of_coeff_lem.2.2.2.2⟩, fun y i k p m m' n => T.IsConvexMeasureLtPred44 _ i k (deriv_norm_integral_le_lem_2 p) (core_arithmetic_ne_zero_lem_338 hε m) (core_arithmetic_ne_zero_lem_338 hε m') (mt (nz p) n),
    fun n => t.abs_lt_lem_228 hε hE (T.one n), fun n => ?_⟩
  · rw [complexAnalyticDef_6, complexAnalyticDef_6, matrix_eq_lem_1062, transpose_map]
    refine matrix_linear_eq_lem_11210 b hε fun σ => ?_
    by_cases n : ArtinGaloisNs2186 v F σ
    · obtain ⟨ρ, d, g⟩ := n
      exact ⟨e₀.map ρ, by rw [matrix_linear_eq_of_matrix_lem_454 b d g, r, complexAnalyticDef_6, matrix_eq_lem_1710 b.rat.2.1 g], by rw [← matrix_eq_lem_1062 ρ, ← transpose_map, ← complexAnalyticDef_6, ← complexAnalyticDef_6, T.ideal_mem_of_mvpoly_poly_lem_26.2.1]⟩
    · exact ⟨0, by rw [t.matrix_abs_iff_lem_6.1 he σ n, Matrix.zero_mul], by simp⟩
  · have := ((core_arithmetic_mem_lem_1170 hε a).mul r).threeSiteGhzOrWittVar (z ▸ matrix_eq_lem_2988)
    rwa [mul_assoc, e', zero_mul] at this
  · obtain ⟨a1, a2, a3, polynomial_rings_le_lem_1128, m, polynomial_rings_le_lem_1056⟩ := T.two n
    exact ⟨up hx a1, t.abs_lt_lem_228 hε hE a2, t.abs_lt_lem_228 hε hF a3, t.core_arithmetic_eq_lem_7968 (by rw [mulVec_mulVec, t.combinatoricsGraphDef_36 hε, ← mulVec_mulVec, hF]) hx
      (((core_arithmetic_mem_lem_1170 hε E).suppCoeffDef E').trans polynomial_rings_le_lem_1128), m, fun y i p w n => polynomial_rings_le_lem_1056 _ i (deriv_norm_integral_le_lem_2 p) (core_arithmetic_ne_zero_lem_338 hε w) (mt (nz p) n)⟩
end PureShimura.CoreArithmeticNs2568.MatrixLinearNs1282
