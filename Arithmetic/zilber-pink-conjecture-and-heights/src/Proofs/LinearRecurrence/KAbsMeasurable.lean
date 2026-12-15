import Proofs.MatrixLinear.KMvpolyPolyTot
import Proofs.ArtinGalois.TensorLiouvilleNs180CoeffSumMem

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura.ArtinGaloisNs3102.K
open Matrix Polynomial PureShimura.L
open Lie (matrix_linear_le_of_matrix_lem_2 MatrixLinearNs34)
open NormedSpace (exp)
open ArtinGaloisNs880 (MatrixLinearNs2040 MatrixLinearNs2044)
open TensorLiouvilleNs180 (ConvexMeasureConeNs2 One)
variable {D : PolynomialRingsNs280} {μ : IsPolynomialRingsEqPred490 D.n ℂ} {n k d : ℕ} {R : CoreArithmeticNs1920 d (MatrixLinearNs2040 D.n ℂ)} {derivDef_48 : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] CoreArithmeticNs1920 d ℂ} {P P' W W' : CoreArithmeticNs1920 D.n ℂ}

def absMeasurableDef (R : CoreArithmeticNs1920 d (MatrixLinearNs2040 n ℂ)) (g : CoreArithmeticNs1920 n ℂ) : ℕ ⊕ ℕ → ℂ := Sum.elim (fun j => (g ^ j).trace) fun j => (R.map (mvpoly_poly_eq_lem_1066 · g) ^ j).trace
def ConvexMeasureNs736 (J : Fin d → Fin k → Fin n) : ℕ ⊕ ℕ → MvPolynomial (Fin n) ℂ :=
  Sum.elim (fun j => ∑ i, .X i ^ j) fun j => ∑ s, (∏ l, .X (J s l)) ^ j
def rel (T : Set (Fin n → ℤ)) : Ideal (MvPolynomial (Fin n) ℂ) :=
  .span {f | ∃ m m' : Fin n → ℕ, (fun i => (m i : ℤ) - m' i) ∈ T ∧ f = ∏ i, .X i ^ m i - ∏ i, .X i ^ m' i}
theorem linear_recurrence_exists_of_mvpoly_poly_lem (R : CoreArithmeticNs1920 d (MatrixLinearNs2040 n ℂ)) (F : MvPolynomial (ℕ ⊕ ℕ) ℂ) : ∃ Q, ∀ g, mvpoly_poly_eq_lem_1066 Q g = F.eval (absMeasurableDef R g) :=
  have k : ∀ {d} (M : CoreArithmeticNs1920 d (MatrixLinearNs2040 n ℂ)) g (j : ℕ), mvpoly_poly_eq_lem_1066 (M ^ j).trace g = (M.map (mvpoly_poly_eq_lem_1066 · g) ^ j).trace := fun M g j =>
    (AddMonoidHom.map_trace (MvPolynomial.eval _) _).trans (congrArg trace (map_pow (RingHom.mapMatrix _) M j))
  ⟨F.aeval (Sum.elim (fun j => (of (fun a b => .X (a, b)) ^ j).trace) fun j => (R ^ j).trace), fun g =>
    (MvPolynomial.comp_aeval_apply _ (MvPolynomial.aeval _) F).trans (congrArg (F.eval ·) (funext (Sum.forall.2
      ⟨fun j => (k _ g j).trans (congrArg (fun M : CoreArithmeticNs1920 n ℂ => (M ^ j).trace) (Matrix.ext fun _ _ => by simp [mvpoly_poly_eq_lem_1066])), k R g⟩)))⟩
theorem matrix_eq_lem_1496 {A : CoreArithmeticNs1920 n ℂ} {B : CoreArithmeticNs1920 d ℂ} {G : Matrix (Fin n) (Fin d) ℂ} (h : A * G = G * B) (z : ℂ) : deriv_coeff_abs_mem_lem A z * G = G * deriv_coeff_abs_mem_lem B z := by
  simp only [deriv_coeff_abs_mem_lem, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, matrix_abs_eq_lem_8 h, h,
    Matrix.one_mul, Matrix.mul_one]
theorem linear_recurrence_eq_lem_654 (A : CoreArithmeticNs1920 n ℂ) (z : ℂ) : deriv_coeff_abs_mem_lem (-A) z = deriv_coeff_abs_mem_lem A z⁻¹ := by
  simp only [deriv_coeff_abs_mem_lem, neg_sq, inv_inv, sub_neg_eq_add, ← sub_eq_add_neg, add_right_comm]

section
variable (r : CoreArithmeticNs3162 D.L μ k R derivDef_48)
include r
theorem artin_galois_exists_lem_858 : R.map (mvpoly_poly_eq_lem_1066 · 1) = 1 := by simpa only [sum_eq_zero_lem_176, map_zero, NormedSpace.exp_zero] using r.ex 0
theorem linear_recurrence_eq_lem_352 (m : W ∈ MatrixLinearNs974 D.L) (m' : W' ∈ MatrixLinearNs974 D.L) (w : W * W' = 1) {g : CoreArithmeticNs1920 D.n ℂ} (a : g ∈ MatrixLinearNs974 D.L) : absMeasurableDef R (W' * g * W) = absMeasurableDef R g := by
  have k : ∀ {d} {W W' : CoreArithmeticNs1920 d ℂ}, W * W' = 1 → ∀ g (j : ℕ), ((W' * g * W) ^ j).trace = (g ^ j).trace := fun w g j =>
    (congrArg trace (Units.conj_pow' ⟨_, _, w, mul_eq_one_comm.1 w⟩ g j)).trans
      ((trace_mul_cycle _ _ _).trans (congrArg trace ((congrArg (· * _) w).trans (one_mul _))))
  refine funext (Sum.forall.2 ⟨k w g, fun j => ?_⟩)
  rw [absMeasurableDef, r.mul _ (mul_mem m' a), r.mul _ m']
  exact k ((r.mul _ m _).symm.trans (w ▸ artin_galois_exists_lem_858 r)) _ j
variable (u : P' * P = 1) {g : IsPolynomialRingsEqPred490 D.n ℂ} (m : P * diagonal g * P' ∈ MatrixLinearNs974 D.L)
include u m
theorem norm_le_of_matrix_abs_lem_2 : ∃ (S S' : CoreArithmeticNs1920 d ℂ) (J : Fin d → Fin k → Fin D.n), S' * S = 1 ∧
    R.map (mvpoly_poly_eq_lem_1066 · (P * diagonal g * P')) = S * diagonal (fun s => ∏ l, g (J s l)) * S' ∧
    ∀ s, MvPolynomial.eval g (ConvexMeasureNs736 J s) = absMeasurableDef R (P * diagonal g * P') s := by
  obtain ⟨S, S', b, v, e, f⟩ := prod_eq_lem_8 (s := Finset.univ.image fun J : Fin k → Fin D.n => ∏ l, g (J l)) ((r.wt P P' g 0 _ 0 u m
    (sum_eq_zero_lem_176.trans (map_zero (matrix_linear_le_lem_12 u)).symm) fun J => (eval_prod _ _ _).trans ((Finset.prod_eq_zero (Finset.mem_image_of_mem _
      (Finset.mem_univ J)) (by simp [eval_prod])).trans (by simp))).trans (map_zero derivDef_48))
  choose J _ matrix_eq_zero_lem_168 using fun s => Finset.mem_image.1 (f s)
  obtain rfl := funext matrix_eq_zero_lem_168
  refine ⟨S, S', J, v, e, Sum.forall.2 ⟨fun j => ?_, fun j => ?_⟩⟩ <;> simp [absMeasurableDef, ConvexMeasureNs736, e, tot_deg_le_of_mvpoly_poly_lem_204 u, tot_deg_le_of_mvpoly_poly_lem_204 v, sum_eq_lem_2066 u, sum_eq_lem_2066 v]
theorem IsConvexMeasureLtPred44 {S S' : CoreArithmeticNs1920 d ℂ} {J : Fin d → Fin k → Fin D.n} (v : S' * S = 1)
    (e : R.map (mvpoly_poly_eq_lem_1066 · (P * diagonal g * P')) = S * diagonal (fun s => ∏ l, g (J s l)) * S') {w : IsPolynomialRingsEqPred490 D.n ℤ} {h : IsPolynomialRingsEqPred490 D.n ℂ}
    (a : ad D.L ℂ h = P * diagonal (fun i => (w i : ℂ)) * P') (f : ∀ m m' : Fin D.n → ℕ, ∏ i, g i ^ m i = ∏ i, g i ^ m' i →
      ∏ i, Complex.exp (w i) ^ m i = ∏ i, Complex.exp (w i) ^ m' i) :
    (k : ℂ) ∈ spectrum ℂ (derivDef_48 h) ↔ ∃ s, ∏ l, Complex.exp (w (J s l)) = Complex.exp k := by
  have scheme_eq_lem_284 : (fun J : Fin k → Fin D.n => ∑ l, (w (J l) : ℂ)).FactorsThrough fun J => ∏ l, g (J l) := fun J J' e => by
    have := (prod_eq_lem_2 J).trans ((f _ _ ((prod_eq_lem_2 J).symm.trans (e.trans (prod_eq_lem_2 J')))).trans (prod_eq_lem_2 J').symm)
    simp only [← Complex.exp_sum, ← Int.cast_sum] at this ⊢
    rw [card_prod_eq_of_inj_lem this]
  obtain ⟨q, hq⟩ := artin_galois_eq_lem_6386 .univ (fun J : Fin k → Fin D.n => ∏ l, g (J l)) 
    (Function.extend (fun J : Fin k → Fin D.n => ∏ l, g (J l)) (fun J => ∑ l, (w (J l) : ℂ)) 0)
  replace hq := fun J => (hq J (Finset.mem_univ J)).trans (scheme_eq_lem_284.extend_apply _ J)
  rw [← r.wt P P' g _ q h u m a hq, e, matrix_linear_eq_lem_2862 v, polynomial_rings_lt_lem_142 v]
  simp only [hq, ← Complex.exp_sum, ← Int.cast_sum, ← Int.cast_natCast (R := ℂ) k]
  exact exists_congr fun s => ⟨congrArg _, fun e => congrArg _ (card_prod_eq_of_inj_lem e)⟩
theorem sum_eq_lem_20 (a : ArtinGaloisNs2546 D.L μ) {N : ℕ} (t : ∀ m m' : Fin D.n → ℕ, (∏ i, g i ^ m i) ^ N = (∏ i, g i ^ m' i) ^ N →
    ∏ i, g i ^ m i = ∏ i, g i ^ m' i) : ∃ J : Fin d → Fin k → Fin D.n,
    (∀ s, MvPolynomial.eval g (ConvexMeasureNs736 J s) = absMeasurableDef R (P * diagonal g * P') s) ∧ ∀ x : IsPolynomialRingsEqPred490 D.n ℂ, (∀ m m' : Fin D.n → ℕ,
      ∏ i, g i ^ m i = ∏ i, g i ^ m' i → ∏ i, x i ^ m i = ∏ i, x i ^ m' i) →
      (∀ s, MvPolynomial.eval x (ConvexMeasureNs736 J s) = absMeasurableDef R (exp (ad D.L ℂ μ)) s) → ∃ h, CoreArithmeticNs3204 (matrix_linear_le_of_matrix_lem_2 D.L ℂ) μ h ∧ ∀ W W' Q,
        (∀ i, mvpoly_poly_eq_lem_1066 Q (W * ((P * diagonal g * P') ^ N) ^ i * W') = 0) → ∀ z, z ≠ 0 → mvpoly_poly_eq_lem_1066 Q (W * deriv_coeff_abs_mem_lem (ad D.L ℂ h) z * W') = 0 := by
  obtain ⟨S, S', J, v, e, f⟩ := norm_le_of_matrix_abs_lem_2 r u m
  refine ⟨J, f, fun x b c => ?_⟩
  obtain ⟨P₀, h_eq_hyp_2252, w, u₀, e₀, abelianHeightsDef_260⟩ := matrix_exists_lem_290 a
  have m₀ := matrix_linear_mem_lem_1596 μ
  rw [e₀, matrix_exists_lem_258 u₀] at m₀ c
  obtain ⟨S₀, S₀', J₀, v₀, e₁, f₀⟩ := norm_le_of_matrix_abs_lem_2 r u₀ m₀
  obtain ⟨p1, p2⟩ := IsSumLePred (a := x) (b := fun i => Complex.exp (w i)) fun j => by simpa [ConvexMeasureNs736] using (c (.inl j)).trans (f₀ _).symm
  choose π hπ using p2
  obtain rfl := funext hπ
  have z : ∀ m m' : Fin D.n → ℕ, ∏ i, g i ^ m i = ∏ i, g i ^ m' i → ∑ i, m i * w (π i) = ∑ i, m' i * w (π i) := fun m m' k =>
    card_prod_eq_of_inj_lem (by simpa only [Int.cast_sum, Complex.exp_sum, Int.cast_mul, Int.cast_natCast, Complex.exp_nat_mul] using b m m' k)
  obtain ⟨h, artin_galois_eq_lem_8148⟩ := tor u (c := fun i => w (π i)) (sum_eq_lem_2258 m).1 fun i j l k => by
    have := z (Pi.single i 1 + Pi.single j 1) (Pi.single l 1) (by
      simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]; simpa [Pi.single_apply] using k)
    exact_mod_cast (by simpa [add_mul, Finset.sum_add_distrib, Pi.single_apply] using this : w (π i) + w (π j) = w (π l))
  refine ⟨h, r.top.2 h ?_ ?_ ((IsConvexMeasureLtPred44 r u m v e artin_galois_eq_lem_8148.symm b).2 ?_), fun W W' Q k y sumDef_200 => ?_⟩
  · rw [ArtinGaloisNs2546, ← artin_galois_eq_lem_8148, tot_deg_le_of_mvpoly_poly_lem_204 u]
    exact congrArg (matrix_linear_le_lem_12 u) (funext fun i => by rcases abelianHeightsDef_260 (π i) with e | e | e <;> norm_num [e])
  · rw [← artin_galois_eq_lem_8148, e₀, tot_deg_le_of_mvpoly_poly_lem_204 u, tot_deg_le_of_mvpoly_poly_lem_204 u₀, sum_eq_lem_2066 u, sum_eq_lem_2066 u₀]
    simpa only [card_prod_eq_of_inj_lem.extend_apply, Pi.pow_apply] using p1 (Function.extend (fun i : ℤ => Complex.exp i) (fun i => (i : ℂ) ^ 2) 0)
  · obtain ⟨s, e⟩ := (IsConvexMeasureLtPred44 r u₀ m₀ v₀ e₁ e₀ fun _ _ => id).1 r.top.1
    exact e ▸ (IsSumLePred (a := fun s => ∏ l, Complex.exp (w (J₀ s l))) (b := fun s => ∏ l, Complex.exp (w (π (J s l)))) fun j => by
      simpa [ConvexMeasureNs736] using (f₀ (.inr j)).trans (c _).symm).2 s
  have : deriv_coeff_abs_mem_lem (ad D.L ℂ h) y = P * diagonal (fun i => Complex.exp (w (π i) * Complex.log y)) * P' := by
    rw [← artin_galois_eq_lem_8148, show P * _ * P' = matrix_linear_le_lem_12 u fun i => w (π i) from rfl, deriv_coeff_abs_mem_lem, ← map_one (matrix_linear_le_lem_12 u)]
    simp only [← map_pow, ← map_add, ← map_sub, ← map_smul]
    exact congrArg (matrix_linear_le_lem_12 u) (funext fun i => by
      rcases abelianHeightsDef_260 (π i) with e | e | e <;> simp [e, Complex.exp_neg, Complex.exp_log sumDef_200] <;> ring)
  rw [this, ← mul_assoc, ← mul_assoc, mul_assoc _ P']
  refine IsAbsExistsPred14 (b := g ^ N) (fun m m' k => ?_) fun j => by
    simp only [tot_deg_le_of_mvpoly_poly_lem_204 u] at k; simpa only [mul_assoc, mvpoly_poly_eq_lem_1066] using k j
  simp only [← Complex.exp_nat_mul, ← Complex.exp_sum, ← mul_assoc, ← Finset.sum_mul]
  exact_mod_cast congrArg (fun i : ℤ => Complex.exp (i * Complex.log y)) (z m m' (t m m' (by
    simpa only [← Finset.prod_pow, Pi.pow_apply, pow_right_comm _ N] using k)))
end

def matrix_linear_ne_zero_lem_760 {p : ℕ} [Fact p.Prime] (j : ℚ_[p] →+* ℂ) : CoreArithmeticNs1920 n ℤ_[p] →+* CoreArithmeticNs1920 n ℂ := (j.comp PadicInt.Coe.ringHom).mapMatrix
theorem artin_galois_eq_lem_9362 {A : Type} [CommRing A] (φ : A →+* ℂ) {L : MatrixMatrixSumStruct n} {L' : MatrixMatrixSumStruct d} {g : Matrix (Fin d) (Fin n) A}
    (h : ∀ x, g * ad L A x = ad L' A (g *ᵥ x) * g) (x : IsPolynomialRingsEqPred490 n ℂ) : g.map φ * ad L ℂ x = ad L' ℂ (g.map φ *ᵥ x) * g.map φ := by
  rw [← Finset.univ_sum_single x, mulVec_sum, sum_mem_lem_2116, sum_mem_lem_2116, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_one (x i), ← smul_eq_mul, Pi.single_smul', mulVec_smul, matrix_linear_eq_zero_lem_1314, matrix_linear_eq_zero_lem_1314, Matrix.mul_smul, Matrix.smul_mul]
  refine congrArg _ (Matrix.ext fun a b => ?_)
  simpa [ad, Matrix.mul_apply, Matrix.sum_apply, Pi.single_apply] using congrArg φ (congrFun₂ (h (Pi.single i 1)) a b)

theorem sum_exists_of_mvpoly_poly_lem_4 {σ τ : Type} (x : τ → ℂ) (f : σ → MvPolynomial τ ℂ) (F : MvPolynomial σ ℂ) :
    (F.aeval f).eval x = F.eval fun s => (f s).eval x := MvPolynomial.comp_aeval_apply _ (MvPolynomial.aeval x) F
theorem linear_recurrence_eq_of_prime_lem_8 {p : ℕ} [Fact p.Prime] (j : ℚ_[p] →+* ℂ) {a : CoreArithmeticNs1920 D.n ℤ_[p]} (h : MatrixLinearNs34 D.L a) : MatrixLinearNs34 D.L (wittSubspaceDef_28 j a) :=
  show MatrixLinearNs34 D.L (matrix_linear_ne_zero_lem_760 j a) from ⟨h.1.map _, artin_galois_eq_lem_9362 _ h.2⟩
theorem core_arithmetic_eq_lem_1284 : IsLinearRecurrenceEqPred46 := fun fin ty mvpoly_poly_eq_lem_1152 tan sum_le_lem_864 ex rep inr cls schemes_curves_eq_lem_1218 S core_arithmetic_eq_lem_3584 polynomial_rings_le_lem_1402 D IsCoreArithmeticExistsPred526 r₀ _ r2 y k matrix_linear_le_lem_2338 hk l fl matrix_det_prod_ne_zero_lem => by
  classical
  obtain ⟨c, r, k₁, abelianHeightsDef_526, f1, core_arithmetic_eq_lem_3584⟩ := core_arithmetic_eq_lem_3584 D IsCoreArithmeticExistsPred526 r₀ r2 y k matrix_linear_le_lem_2338 hk
  obtain ⟨p, h_step_hyp_43354, j, θ, ε, -, h1, h2⟩ := polynomial_rings_le_lem_1402 D IsCoreArithmeticExistsPred526 y k hk 1 one_pos
  obtain ⟨-, E, f2, hE⟩ := fin D _ k y hk (p ^ 2) (pow_pos h_step_hyp_43354.1.pos 2)
  obtain ⟨ρ, a1, a2⟩ := schemes_curves_eq_lem_1218 D _ k y p hk
  obtain ⟨ρ', a3, -⟩ := schemes_curves_eq_lem_1218 D _ k y l hk
  have linear_recurrence_eq_lem_96 := hk.2.1
  have c0 := artin_galois_eq_lem_822 ((ex D).2.1 y hk.1).2
  obtain ⟨μ, e, coreArithmeticDef_2204, sg⟩ : ∃ μ, ε • Complex.I • mvpoly_poly_eq_lem_10 D.y₀ = μ ∧ ArtinGaloisNs2546 D.L μ ∧ (μ = core_arithmetic_le_lem_90 D.y₀ ∨ -μ = core_arithmetic_le_lem_90 D.y₀) := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    exacts [⟨_, by simp [core_arithmetic_le_lem_90], combinatorics_graph_eq_lem_5334 (matrix_linear_eq_lem_1486 D.mem), .inr (neg_neg _)⟩, ⟨_, by simp [core_arithmetic_le_lem_90], matrix_linear_eq_lem_1486 D.mem, .inl rfl⟩]
  rw [e] at h1
  suffices ∃ h, CoreArithmeticNs3204 (matrix_linear_le_of_matrix_lem_2 D.L ℂ) μ h ∧ ∀ Q, (∀ σ a, ConvexMeasureConeNs2 k σ → MatrixLinearNs2044 (S.C D) σ y y a → mvpoly_poly_eq_lem_1066 Q (wittSubspaceDef_28 matrix_det_prod_ne_zero_lem a) = 0) → ∀ z, z ≠ 0 →
      mvpoly_poly_eq_lem_1066 Q (deriv_coeff_abs_mem_lem (ad D.L ℂ h) z) = 0 from let ⟨h, a, b⟩ := this; sg.elim (fun e => ⟨h, c0.trans (e ▸ a), b⟩) fun e =>
    ⟨-h, c0.trans (e ▸ matrix_linear_eq_lem_11378 a), fun Q q z z0 => by rw [matrix_linear_eq_lem_11984, linear_recurrence_eq_lem_654]; exact b Q q _ (inv_ne_zero z0)⟩
  obtain ⟨κ, d, R, derivDef_48, IsMvpolyPolyCoeffEventuallyPred⟩ := rep D μ coreArithmeticDef_2204
  by_contra matrix_linear_eq_lem_8260
  choose F PolynomialRingsNs1186 MatrixLinearNs1124 using fun τ : Set (Fin D.n → ℤ) × (Fin d → Fin κ → Fin D.n) => show ∃ F : MvPolynomial _ ℂ,
      F.eval (absMeasurableDef R (exp (ad D.L ℂ μ))) ≠ 0 ∧ (F.aeval (ConvexMeasureNs736 τ.2) ∈ rel τ.1 ∨ ∃ x, (∀ f ∈ rel τ.1, MvPolynomial.eval x f = 0) ∧
        ∀ s, MvPolynomial.eval x (ConvexMeasureNs736 τ.2 s) = absMeasurableDef R (exp (ad D.L ℂ μ)) s) from by_contra fun z => z ⟨1, by simp, .inr
    (sum_le_lem_864 _ _ _ _ (fun _ => rfl) fun F a => by_contra fun b => z ⟨F, b, .inl a⟩)⟩
  obtain ⟨Q, hQ⟩ := linear_recurrence_exists_of_mvpoly_poly_lem R (∏ τ ∈ (ty D.n c).toFinset ×ˢ .univ, F τ)
  have le : k ≤ k ⊔ k₁ ⊔ E := le_sup_left.trans le_sup_left
  have A : ∀ q (v : PolynomialRingsNs1684.ArtinGaloisNs2550 q), ¬ q ∣ r * p * l → One v (k ⊔ k₁ ⊔ E) → mvpoly_poly_eq_lem_1066 Q (wittSubspaceDef_28 j (ρ v.σ)) = 0 := fun q v nd o => by
    obtain ⟨e, N, δ, e0, MatrixLinearNs996, d1, d2, d3, core_arithmetic_le_lem_3474⟩ := core_arithmetic_eq_lem_3584 q v (fun h => nd ((h.mul_right _).mul_right _))
      (o.mono (le_sup_right.trans le_sup_left))
    have fx := (o.mono le).polynomial_rings_exists_lem
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -, -⟩ := a1 _ fx
    obtain ⟨W, abelianHeightsDef_260, complexAnalyticDef_38⟩ := core_arithmetic_le_lem_3474 p j _ (fun h => nd (h ▸ (dvd_mul_left p r).mul_right l)) ((mvpoly_poly_eq_lem_1986 _).2 rfl)
    obtain ⟨V, v1, v2⟩ := core_arithmetic_le_lem_3474 l matrix_det_prod_ne_zero_lem _ (fun h => nd (h ▸ dvd_mul_left l _)) (((a3 _ fx).1 _).2 rfl)
    obtain ⟨-, ⟨W', complexAnalyticDef_128, w⟩, -⟩ := sum_eq_lem_2258 abelianHeightsDef_260
    obtain ⟨v3, ⟨V', -, matrix_linear_le_lem_1238⟩, primeSpectrumIdealPrimeDef_4⟩ := sum_eq_lem_2258 v1
    have mvpoly_poly_eq_lem_1152 := mvpoly_poly_eq_lem_1152 _ p j (ρ v.σ) fun a b => (sum_eq_zero_of_prime_lem p).trans (by
      obtain ⟨u, m, c⟩ := (mvpoly_poly_eq_lem_1986 _).2 rfl
      simpa [one_apply] using dvd_add (c 2 a b) (Int.cast_dvd_cast (α := ℤ_[p]) _ _ (hE _ u (o.mono le_sup_right).polynomial_rings_exists_lem m a b)))
    have m := inr D _ (linear_recurrence_eq_of_prime_lem_8 j polynomial_rings_eq_lem_4406) mvpoly_poly_eq_lem_1152
    generalize wittSubspaceDef_28 j (ρ v.σ) = γ at *
    obtain ⟨P₀, h_eq_hyp_2252, a, u₀, e₀, mvpoly_poly_tot_deg_exists_lem_18⟩ := matrix_exists_of_separable_lem (A := coeff_deg_sum_mem_lem δ) (d2.map (f := algebraMap ℚ ℂ)) (by
      rw [aeval_map_algebraMap]
      exact (aeval_algHom_apply (Algebra.ofId ℚ ℂ).mapMatrix δ _).trans ((congrArg _ (minpoly.aeval ℚ δ)).trans (map_zero _)))
    have a0 : ∀ i, a i ^ e ≠ 0 := fun i => pow_ne_zero _ fun z => spectrum.zero_notMem ℂ d1.1 (e₀ ▸ (polynomial_rings_lt_lem_142 u₀ a).ge ⟨i, z⟩)
    have e1 : (W' * γ * W) ^ N = coeff_deg_sum_mem_lem δ ^ e := (Units.conj_pow' ⟨_, _, w, mul_eq_one_comm.1 w⟩ γ N).trans
      (show W' * _ * W = _ by rw [mul_assoc, ← complexAnalyticDef_38, ← mul_assoc, mul_eq_one_comm.1 w, one_mul])
    obtain ⟨P, P', g, u, e2, pa⟩ := matrix_linear_exists_of_poly_lem u₀ MatrixLinearNs996 a0 (e1.trans (e₀ ▸ tot_deg_le_of_mvpoly_poly_lem_204 u₀ a e))
    choose π hπ using pa
    have matrixLinearDef_936 : ∀ i, g i ≠ 0 := fun i z => a0 _ ((hπ i).trans (by rw [z, zero_pow MatrixLinearNs996.ne']))
    have matrix_linear_eq_zero_of_norm_lem_2 := prod_eq_of_abs_lem_2 mvpoly_poly_eq_lem_1152 matrixLinearDef_936 fun i => (spectrum.units_conjugate' (u := ⟨_, _, w, mul_eq_one_comm.1 w⟩)).le
      ((congrArg (spectrum ℂ) e2).ge ((polynomial_rings_lt_lem_142 u g).ge ⟨i, rfl⟩))
    have tensorPower : ∀ (g : IsPolynomialRingsEqPred490 D.n ℂ) (ν : IsPolynomialRingsEqPred490 D.n ℤ) (N : ℕ), (∏ i, g i ^ ν i) ^ N = ∏ i, (g i ^ N) ^ ν i := fun g ν N => by
      rw [← Finset.prod_pow]; simp only [← _root_.zpow_natCast, ← _root_.zpow_mul, mul_comm]
    have polynomial_rings_eq_lem_4466 : ∀ ν : IsPolynomialRingsEqPred490 D.n ℤ, IsOfFinOrder (∏ i, a (π i) ^ ν i) ↔ ∏ i, g i ^ ν i = 1 := fun ν =>
      have e : (∏ i, a (π i) ^ ν i) ^ e = (∏ i, g i ^ ν i) ^ N := by simp only [tensorPower, hπ]
      ⟨fun h => matrix_linear_eq_zero_of_norm_lem_2 ν (.of_pow (e ▸ h.pow) MatrixLinearNs996.ne'), fun h => isOfFinOrder_iff_pow_eq_one.2 ⟨_, e0, by rw [e, h, one_pow]⟩⟩
    obtain ⟨J, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := sum_eq_lem_20 IsMvpolyPolyCoeffEventuallyPred u (e2 ▸ mul_mem (mul_mem complexAnalyticDef_128 m) abelianHeightsDef_260) coreArithmeticDef_2204 (N := N) fun s s' h => (prod_iff_lem_18 matrixLinearDef_936 s s').1 (matrix_linear_eq_zero_of_norm_lem_2 _
      (isOfFinOrder_iff_pow_eq_one.2 ⟨_, MatrixLinearNs996, (tensorPower _ _ _).trans ((prod_iff_lem_18 (fun i => pow_ne_zero N (matrixLinearDef_936 i)) s s').2 (by
        simpa only [← Finset.prod_pow, pow_right_comm _ N] using h))⟩))
    rw [hQ, ← linear_recurrence_eq_lem_352 IsMvpolyPolyCoeffEventuallyPred abelianHeightsDef_260 complexAnalyticDef_128 w m, e2, ← funext mvpolyPolyDef_950, map_prod]
    have mem := (ty D.n c).mem_toFinset.2 ⟨q, minpoly ℚ δ, fun i => a (π i), v.hp.1, (natDegree_le_of_dvd (minpoly_dvd_charpoly δ)
      δ.charpoly_monic.ne_zero).trans_eq (δ.charpoly_natDegree_eq_dim.trans (Fintype.card_fin _)), d3,
        fun i => mem_rootSet'.2 ((mem_roots'.1 (mvpoly_poly_tot_deg_exists_lem_18 _)).imp_right (eval_map_algebraMap _ _).symm.trans), rfl⟩
    refine Finset.prod_eq_zero (Finset.mk_mem_product mem (Finset.mem_univ J)) ?_
    rcases MatrixLinearNs1124 ({ν | IsOfFinOrder (∏ i, a (π i) ^ ν i)}, J) with h | ⟨x, x1, core_arithmetic_le_lem_5742⟩
    · rw [← sum_exists_of_mvpoly_poly_lem_4]
      refine RingHom.mem_ker.1 (Ideal.span_le.2 ?_ h)
      rintro _ ⟨s, s', h, rfl⟩
      simpa [sub_eq_zero] using (prod_iff_lem_18 matrixLinearDef_936 s s').1 ((polynomial_rings_eq_lem_4466 _).1 h)
    obtain ⟨h, c1, c2⟩ := core_arithmetic_eq_lem_9840 x (fun s s' h => by
      simpa [sub_eq_zero] using x1 _ (Ideal.subset_span ⟨s, s', (polynomial_rings_eq_lem_4466 _).2 ((prod_iff_lem_18 matrixLinearDef_936 s s').2 h), rfl⟩)) core_arithmetic_le_lem_5742
    refine (matrix_linear_eq_lem_8260 ⟨_, c1.trans (primeSpectrumIdealPrimeDef_4 h (abs_eq_lem_666 c1 coreArithmeticDef_2204).1), fun Q q z z0 => ?_⟩).elim
    rw [← mul_one (deriv_coeff_abs_mem_lem _ z), ← matrix_linear_le_lem_1238, ← mul_assoc, matrix_eq_lem_1496 (v3 h).symm]
    refine c2 V V' Q (fun i => ?_) z z0
    rw [← e2, e1, ← matrix_abs_eq_lem_8 v2.symm, mul_assoc, matrix_linear_le_lem_1238, mul_one, ← pow_mul]
    exact (congrArg _ (map_pow (matrix_linear_ne_zero_lem_760 matrix_det_prod_ne_zero_lem) _ _).symm).trans (q _ _ ((TensorLiouvilleNs180.abs_exists_lem k).pow_mem fx _)
      (((a3 _ ((TensorLiouvilleNs180.abs_exists_lem k).pow_mem fx _)).1 _).2 ((a3 _ fx).2.2.1 _).symm))
  have B := (tan _ p j {a | ∃ σ, ConvexMeasureConeNs2 (k ⊔ k₁ ⊔ E) σ ∧ MatrixLinearNs2044 (S.C D) σ y y a} Q fun a ⟨σ, f, m⟩ => (tan _ p j
    {a | mvpoly_poly_eq_lem_1066 Q (wittSubspaceDef_28 j a) = 0} Q fun _ => id).1 a fun i =>
      let ⟨q, v, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := a2 _ _ i σ inferInstance le (mul_pos (mul_pos abelianHeightsDef_526 h_step_hyp_43354.1.pos) fl.1.pos) f
      ⟨_, A q v mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406, ((a1 σ fun z h => f z (le h)).1 a).1 m ▸ polynomial_rings_eq_lem_3516⟩).2 _
    (fun Q' h => h2 _ Q' inferInstance fun σ a f m => h a ⟨σ, f, m⟩) 1
  rw [hQ, one_smul, show absMeasurableDef R _ = absMeasurableDef R (exp (ad D.L ℂ μ)) from funext (Sum.forall.2 ⟨fun i => ?_, fun i => ?_⟩), map_prod] at B
  · exact Finset.prod_ne_zero_iff.2 (fun τ _ => PolynomialRingsNs1186 τ) B
  · simpa only [absMeasurableDef, Sum.elim_inl, Nat.cast_smul_eq_nsmul, Matrix.exp_nsmul, matrix_linear_eq_lem_13338] using cls D _ (matrixDef_478 D.L ℂ) θ μ matrix_linear_eq_lem_4996 h1 i
  simpa only [absMeasurableDef, Sum.elim_inr, Nat.cast_smul_eq_nsmul, Matrix.exp_nsmul, IsMvpolyPolyCoeffEventuallyPred.ex] using cls D _ derivDef_48 θ μ IsMvpolyPolyCoeffEventuallyPred.lie h1 i

end PureShimura.ArtinGaloisNs3102.K
