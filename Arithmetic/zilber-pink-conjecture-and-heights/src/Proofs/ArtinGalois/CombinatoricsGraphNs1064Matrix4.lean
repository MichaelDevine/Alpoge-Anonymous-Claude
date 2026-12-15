import Proofs.ArtinGalois.CoreArithmeticNs870CoeffTotDeg
import Proofs.ArtinGalois.CoreArithmeticNs1482PolynomialRingsEq
import Proofs.PolynomialRings.UMvpolyPolyCard
import Proofs.MatrixLinear.PolynomialRingsNs274MatrixLinearLe
set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace MixedShimuraBounds.CombinatoricsGraphNs1064
open MvPolynomial PureShimuraBounds PureShimuraBounds.K PureShimuraBounds.U.CoreArithmeticNs1482 Set
open CoreArithmeticNs1418 (PolynomialRingsNs2300 PolynomialRingsNs232 Le)
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218)
open MatrixLinearNs2372.CurveReduction (MatrixLinearNs1270)
open ArtinGaloisNs298 (CoreArithmeticNs1386 TensorLiouvilleUltraNs ArtinGaloisNs1916 ArtinGaloisNs3186)
open PureShimura.AbelianHeightsNs16 (polynomial_rings_eq_of_mvpoly_poly_lem_856)
variable {B B' κ κ' : Type} {X V W : Set B} {θ : B → κ → ℂ} {θ' : B → κ' → ℂ} {R : ℕ}
theorem matrixDef_4 {a x : κ → ℂ} {b y : κ' → ℂ} (h : ConvexMeasureNs1122 (fun k : κ × κ' => a k.1 * b k.2) fun k => x k.1 * y k.2)
    (n : (fun k : κ × κ' => a k.1 * b k.2) ≠ 0) : ConvexMeasureNs1122 a x ∧ ConvexMeasureNs1122 b y := by
  obtain ⟨s, s0, e⟩ := h
  obtain ⟨k, n⟩ := Function.ne_iff.1 n
  obtain ⟨n1, polynomial_rings_not_lem_24⟩ := mul_ne_zero_iff.1 ((congrFun e k).trans_ne (mul_ne_zero s0 n))
  exact ⟨⟨_, div_ne_zero (mul_ne_zero s0 (right_ne_zero_of_mul n)) polynomial_rings_not_lem_24, funext fun i =>
    (eq_div_of_mul_eq polynomial_rings_not_lem_24 (congrFun e (i, k.2))).trans (by simp only [Pi.smul_apply, smul_eq_mul]; ring)⟩,
    _, div_ne_zero (mul_ne_zero s0 (left_ne_zero_of_mul n)) n1, funext fun i =>
      (eq_div_of_mul_eq n1 ((mul_comm _ _).trans (congrFun e (k.1, i)))).trans (by simp only [Pi.smul_apply, smul_eq_mul]; ring)⟩
variable [Fintype κ] [Fintype κ']
theorem lift (ζ : ℂ) {N d k : ℕ} {f : MvPolynomial κ ℂ} (h : f.totalDegree ≤ d) (w : f.IsHomogeneous k) (n : (κ →₀ ℕ) → ℕ → ℤ) (c : ℂ)
    (b : ∀ m i, |n m i| ≤ N) (e : ∀ m, c * f.coeff m = ∑ i ∈ Finset.range (d + 1), n m i * ζ ^ i) :
    ∃ F : MvPolynomial (Fin 1 ⊕ κ) ℤ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k ∧
      MatrixLinearNs1270 F (d + d) (f.support.card * ((d + 1) * N) : ℕ) ∧ ∀ w, aeval (Sum.elim (fun _ => ζ) w) F = c * eval w f := by
  refine ⟨∑ m ∈ f.support, ∑ i ∈ Finset.range (d + 1), C (n m i) * (MvPolynomial.X (.inl 0) ^ i * ∏ k ∈ m.support, MvPolynomial.X (.inr k) ^ m k),
    .sum _ _ _ fun m u => .sum _ _ _ fun i _ => ?_, fun t ρ r1 r2 => ?_, fun w => ?_⟩
  · convert (isWeightedHomogeneous_C _ _).mul (((isWeightedHomogeneous_X ℤ _ _).pow i).mul
      (IsWeightedHomogeneous.prod m.support (fun k => MvPolynomial.X (Sum.inr k : Fin 1 ⊕ κ) ^ m k) (fun k => m k • 1)
        (w := Sum.elim (fun _ => 0) fun _ => 1) fun k _ => (isWeightedHomogeneous_X ℤ _ (Sum.inr k)).pow (m k)))
    rw [← w (mem_support_iff.1 u)]
    simp [Finsupp.weight_apply, Finsupp.sum]
  · simp only [map_sum, map_mul, map_pow, map_prod, aeval_X, eq_intCast, map_intCast]
    refine ((norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ ((d + 1) * N * ρ ^ (d + d)) fun m u => ((norm_sum_le _ _).trans
      (Finset.sum_le_card_nsmul _ _ (N * ρ ^ (d + d)) fun i v => ?_)).trans (by simp [mul_assoc]))).trans (by simp [mul_assoc])
    have a : ‖∏ k ∈ m.support, t (.inr k) ^ m k‖ ≤ ρ ^ d := by
      rw [norm_prod]
      refine (Finset.prod_le_prod₀ (g := fun k => ρ ^ m k) (fun _ _ => norm_nonneg _) fun k _ => (norm_pow _ _).trans_le
        (pow_le_pow_left₀ (norm_nonneg _) (r2 _) _)).trans ?_
      rw [Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_right₀ r1 ((le_totalDegree u).trans h)
    have a' : ‖t (.inl 0) ^ i‖ ≤ ρ ^ d := ((norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) (r2 _) _)).trans
      (pow_le_pow_right₀ r1 (Nat.le_of_lt_succ (Finset.mem_range.1 v)))
    rw [norm_mul, norm_mul, pow_add, Complex.norm_intCast]
    exact mul_le_mul (by exact_mod_cast b m i) (mul_le_mul a' a (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
  · simp only [map_sum, map_mul, map_pow, map_prod, aeval_X, eq_intCast, map_intCast, Sum.elim_inl, Sum.elim_inr]
    rw [eval_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← mul_assoc, e, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
attribute [local irreducible] PureShimuraBounds.A
theorem mvpoly_poly_iff_lem_174 (norm_le_lem_130 : IsNormAbsNeZeroPred) (polynomialRingsDef_528 : IsPolyDiscrFinrankExistsPred2) (b : ContainsSpecialLinear R) (c : Fintype.card κ ≤ R) : ∃ ζ : ℂ, ArtinGaloisNs1916 (fun _ : Fin 1 => ζ) (A 1 R) (A 1 R) ∧
    ∀ (f : MvPolynomial κ ℂ) k, PolynomialRingsNs8 R f → f.IsHomogeneous k → ∃ F : MvPolynomial (Fin 1 ⊕ κ) ℤ, CoreArithmeticNs1386 (A 1 (A 1 R)) {F} ∧
      ∀ w, aeval (Sum.elim (fun _ => ζ) w) F = 0 ↔ eval w f = 0 := by
  obtain ⟨-, -, ζ, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616, polynomialRingsDef_754, h_step_hyp_15942⟩ := polynomialRingsDef_528 R {z | PolynomialRingsNs410 R z} b fun _ h => h
  have sqrtNormIntegralDef := PolynomialRingsNs274.matrix_linear_le_lem_576 1 R
  have AbelianHeightsNs314 : ContainsSpecialLinear (A 1 R) := b.trans sqrtNormIntegralDef
  generalize A 1 R = d at *
  have l1 := le_refl d
  refine ⟨ζ, ?_, fun g k ⟨g2, coreArithmeticDef_2204⟩ w => ?_⟩
  · rw [← matrix_linear_mem_lem_616] at h_step_hyp_15942
    have : NumberField (IntermediateField.adjoin ℚ {ζ}) :=
      { to_finiteDimensional := IntermediateField.adjoin.finiteDimensional matrix_linear_ne_zero_lem_38.tower_top }
    refine ⟨_, this, fun _ => ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩, h_step_hyp_15942.1.trans l1, fun _ => rfl, ?_⟩
    have h := PureShimura.PolynomialRingsNs606.PolynomialRingsNs402.val_iff_lem_104 (H := d + 1) (algebraMap (IntermediateField.adjoin ℚ {ζ}) ℂ)
      (x := (⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩ : IntermediateField.adjoin ℚ {ζ})) one_ne_zero (by
        rw [map_one, one_mul]
        rintro _ (rfl | rfl)
        · exact ⟨isIntegral_one, fun s => by rw [map_one, norm_one]; exact le_add_of_nonneg_left d.cast_nonneg⟩
        · exact ⟨matrix_linear_ne_zero_lem_38, fun s => (norm_le_lem_130 _ _ ((norm_le_lem_130 _ _ matrix_linear_mem_lem_1776).2.2.2.1 s)).1⟩)
    have h' := Real.log_le_log (Height.mulHeight₁_pos _) h
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < d + 1 by positivity)
    rw [Real.log_pow] at h'
    rw [OptimalSubvarieties.MatrixLinearNs1842.ht, Fintype.sum_unique, div_le_iff₀' (Nat.cast_pos.2 Module.finrank_pos)]
    exact h'.trans (mul_le_mul_of_nonneg_left (by linarith [(Nat.cast_le (α := ℝ)).2 l1]) (Nat.cast_nonneg _))
  choose q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 using fun m => polynomialRingsDef_754 _ (coreArithmeticDef_2204 m)
  choose n linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 using fun m i => CoreArithmeticNs870.linear_recurrence_le_lem norm_le_lem_130 (core_arithmetic_exists_lem_182 m i)
  obtain ⟨F, linear_recurrence_eq_lem_96, f1, f2⟩ := lift ζ (g2.trans sqrtNormIntegralDef) w n d.factorial linear_recurrence_eq_lem_486 fun m => by
    rw [← matrix_linear_ne_zero_lem_334, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (witt_subspace_eq_lem_336 m)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [linear_recurrence_eq_lem_500, Rat.smul_def, mul_assoc]
  have D : ∀ {j}, Le j d d := Le.coreArithmeticDef_56 le_rfl
  refine ⟨F, forall_eq.2 ⟨fun t ρ r1 r2 => (f1 t ρ r1 r2).trans (mul_le_mul (by
    exact_mod_cast (CoreArithmeticNs870.matrix_linear_le_lem_576 AbelianHeightsNs314 (Le.mul (Le.core_arithmetic_le_lem_78 (PolynomialRingsNs274.card_supp_le_of_tot_deg_lem_6 (c.trans sqrtNormIntegralDef) (g2.trans sqrtNormIntegralDef))
      (Le.pow (Le.add D Le.abelian_heights_le_lem_14) (Le.add D Le.abelian_heights_le_lem_14))) (Le.mul (Le.add D Le.abelian_heights_le_lem_14) (Le.mul (Le.core_arithmetic_eq_lem_178 D) D)))).trans
      Nat.lt_two_pow_self.le) (pow_le_pow_right₀ r1 (CoreArithmeticNs870.matrix_linear_le_lem_576 AbelianHeightsNs314 (Le.add D D))) (by positivity) (by positivity)), k, linear_recurrence_eq_lem_96⟩, fun w => ?_⟩
  rw [f2, mul_eq_zero, or_iff_right (Nat.cast_ne_zero.2 d.factorial_ne_zero)]
theorem mvpoly_poly_abs_exists_lem (p1 : MatrixLinearNs2372.CurveReduction.PolynomialRingsNs244) {r : ℕ} {𝒢 : Set (MvPolynomial (Fin 0 ⊕ κ) ℤ)} (h : CoreArithmeticNs1386 r 𝒢) (l : 2 ^ r ≤ R) :
    ∃ T : Set (MvPolynomial κ ℂ), (∀ P ∈ T, PolynomialRingsNs8 R P ∧ ∃ k, P.IsHomogeneous k) ∧ TensorLiouvilleUltraNs X θ 𝒢 0 = {p ∈ X | ∀ P ∈ T, eval (θ p) P = 0} := by
  refine ⟨(fun F => rename (Sum.elim Fin.elim0 id) (map (algebraMap ℤ ℂ) F)) '' 𝒢, forall_mem_image.2 fun F m => ⟨PolynomialRingsNs274.artin_galois_prop_of_mvpoly_poly_lem_46 (by
    rintro (i | i) (i' | i') e; exacts [i.elim0, i.elim0, i'.elim0, congrArg _ e]) ⟨((Finset.sup_mono (support_map_subset _ F)).trans
      (p1 _ F _ _ (h F m).1).1).trans (Nat.lt_two_pow_self.le.trans l), fun μ => ?_⟩, (h F m).2.imp fun k i => ?_⟩,
    Set.ext fun p => and_congr_right' ((forall₂_congr fun F _ => ?_).trans forall_mem_image.symm)⟩
  · rw [coeff_map]
    exact PolynomialRingsNs274.polynomial_rings_le_of_abs_lem_8 (by exact_mod_cast ((p1 _ F _ _ (h F m).1).2 μ).trans (show (2 : ℝ) ^ r ≤ R by exact_mod_cast l)) (Nat.one_le_two_pow.trans l)
  · rw [show (Sum.elim (fun _ => 0) fun _ => 1 : Fin 0 ⊕ κ → ℕ) = 1 from funext (Sum.rec (·.elim0) fun _ => rfl)] at i
    exact ((show F.IsHomogeneous k from i).map _).rename_isHomogeneous
  · rw [eval_rename, eval_map, aeval_def, show θ p ∘ Sum.elim Fin.elim0 id = Sum.elim (0 : Fin 0 → ℂ) (θ p) from funext (Sum.rec (·.elim0) fun _ => rfl)]

variable (matrixMatrixDef_114 : IsPolynomialRingsEqPred1502) (b : ContainsSpecialLinear R) (c : Fintype.card κ ≤ R) (c' : Fintype.card κ' ≤ R)
include matrixMatrixDef_114 b c c'
theorem self (ε : κ' ≃ κ) (e : ∀ p i, θ' p i = θ p (ε i)) (g : IsArtinGaloisEqPred1512 R fun x => ∃ p ∈ X, ConvexMeasureNs1122 (θ' p) x) : IsArtinGaloisEqPred1512 (A 9 R) (IsPolynomialRingsExistsPred280 X θ θ) := by
  have := MatrixLinearNs502.coreArithmeticDef_2880 matrixMatrixDef_114 b
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) (Fintype.card κ) 0 := ⟨c⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) (Fintype.card κ') 0 := ⟨c'⟩
  generalize hS : (fun x => ∃ p ∈ X, ConvexMeasureNs1122 (θ' p) x) = S at g
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := coreArithmeticDef_2880 b) g).comp
  have k : IsArtinGaloisEqPred1512 ((coreArithmeticDef_2880 b).convex_measure_le_lem_54 9) fun p : (κ → ℂ) × (κ → ℂ) => S (fun i => p.1 (ε i)) ∧ ∃ t : ℂ, ¬t = 0 ∧ ∀ i, p.2 i = t * p.1 i := polynomial_rings_mem_lem_620 (coreArithmeticDef_2880 b) 9
  subst hS
  unfold A
  refine (congrArg (IsArtinGaloisEqPred1512 _) (funext fun p => propext ⟨?_, fun ⟨⟨y, u, s, s0, o⟩, t, t0, o'⟩ => ?_⟩)).mpr k
  · rintro ⟨y, u, s, t, s0, t0, rfl⟩
    exact ⟨⟨y, u, s, s0, funext fun i => congrArg (s * ·) (e y i).symm⟩, t / s, div_ne_zero t0 s0, fun i => by
      simp only [Pi.smul_apply, smul_eq_mul]; field_simp⟩
  · have : p.1 = s • θ y := funext fun i => by simpa [e] using congrFun o (ε.symm i)
    exact ⟨y, u, s, t * s, s0, mul_ne_zero t0 s0, Prod.ext this (funext fun i => by rw [o', this]; exact (mul_assoc _ _ _).symm)⟩
variable (polyIdealPrimeDef : CardStruct106) (g : IsArtinGaloisEqPred1512 R (IsPolynomialRingsExistsPred280 X θ θ'))
include polyIdealPrimeDef g
theorem artin_galois_prop_lem_2776 (v : PolynomialRingsNs2300 X θ univ R V) (l : V ⊆ W) (h : ∀ q ∈ W, ∃ p ∈ V, ConvexMeasureNs1122 (θ' p) (θ' q)) {w ω : ℕ} (d : ArtinGaloisNs3186 θ' w ω W) :
    ArtinGaloisNs3186 θ' w (A 27 (A 9 R)) W := fun a => by
  have val_fld_3436 := PolynomialRingsNs274.matrix_linear_le_lem_576 9 R
  by_cases z : Fintype.card κ' < Fintype.card (Fin (w + 2))
  · obtain ⟨i, i', n, e⟩ := Fintype.exists_ne_map_eq_of_card_lt a z
    exact ⟨.X i - .X i', sub_ne_zero.2 (X_injective.ne n), ⟨⟨1, (P.IsCoreArithmeticEqPred2 b (k := 1)).trans (val_fld_3436.trans (PolynomialRingsNs274.matrix_linear_le_lem_576 27 _)), IsHomogeneous.sub
      (isHomogeneous_X ℂ i) (isHomogeneous_X ℂ i')⟩, fun _ => trivial⟩, fun p _ => by simp [e]⟩
  replace z := (not_lt.1 z).trans c'
  have k : IsArtinGaloisEqPred1512 (A 9 R) fun p : (κ → ℂ) × (Fin (w + 2) → ℂ) => ∃ u : κ' → ℂ, IsPolynomialRingsExistsPred280 X θ θ' (p.1, u) ∧ ∀ i, p.2 i = u (a i) := by
    have := MatrixLinearNs502.coreArithmeticDef_2880 matrixMatrixDef_114 b
    have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) (Fintype.card κ) 0 := ⟨c⟩
    have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) (Fintype.card κ') 0 := ⟨c'⟩
    have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) (Fintype.card (Fin (w + 2))) 0 := ⟨z⟩
    have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := coreArithmeticDef_2880 b) g).comp
    unfold A
    exact polynomial_rings_mem_lem_620 (coreArithmeticDef_2880 b) 9
  have g' : IsArtinGaloisEqPred1512 (A 9 R) (IsPolynomialRingsExistsPred280 X θ fun p => θ' p ∘ a) := by
    refine (congrArg (IsArtinGaloisEqPred1512 _) (funext fun p => propext ⟨?_, fun ⟨u, ⟨y, m, s, t, s0, t0, o⟩, o'⟩ => ⟨y, m, s, t, s0, t0,
      Prod.ext (congrArg Prod.fst o :) (funext fun i => (o' i).trans (congrFun (congrArg Prod.snd o :) _))⟩⟩)).mpr k
    rintro ⟨y, m, s, t, s0, t0, rfl⟩
    exact ⟨_, ⟨y, m, s, t, s0, t0, rfl⟩, fun _ => rfl⟩
  obtain ⟨f, linear_recurrence_eq_lem_96, ⟨⟨k, -, f1⟩, -⟩, f2⟩ := d a
  obtain ⟨x, n⟩ := U.abelian_heights_eventually_lem_10 linear_recurrence_eq_lem_96
  have := mt (fun h => artin_galois_eq_zero_of_mvpoly_poly_lem_48 (x := x) (b.trans val_fld_3436) (c.trans val_fld_3436) (z.trans val_fld_3436) polyIdealPrimeDef matrixMatrixDef_114 g' (v.imp fun _ u => ⟨fun P m => matrix_linear_prop_lem_1856 (u.1 P m) val_fld_3436, u.2⟩) h f1
    fun y m => f2 y (l m)) n
  simp only [not_forall] at this
  obtain ⟨P, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := this
  refine ⟨P, fun e => core_arithmetic_ne_zero_lem_70 (by rw [e, map_zero]), p1, fun q m => ?_⟩
  obtain ⟨p, m', s, -, e⟩ := h q m
  obtain ⟨k, -, o⟩ := p1.1
  rw [e, show (s • θ' p) ∘ a = s • (θ' p ∘ a) from rfl, polynomial_rings_eq_of_mvpoly_poly_lem_856 o, p2 p m', mul_zero]
theorem mvpoly_poly_exists_lem_276 (norm_le_lem_130 : IsNormAbsNeZeroPred) (polynomialRingsDef_528 : IsPolyDiscrFinrankExistsPred2) {T : Set (MvPolynomial κ ℂ)} (t : ∀ P ∈ T, PolynomialRingsNs8 R P ∧ ∃ k, P.IsHomogeneous k) {X' V' : Set B'} {Θ : B' → κ' → ℂ}
    (cl : MatrixLinearNs2372.F.Closed2 X' (polynomial_rings_iff_lem_218 Θ) V') (h : ∀ w ∈ V', ∃ p ∈ {p ∈ X | ∀ P ∈ T, eval (θ p) P = 0}, ConvexMeasureNs1122 (θ' p) (Θ w))
    (h' : ∀ p ∈ {p ∈ X | ∀ P ∈ T, eval (θ p) P = 0}, ∃ w ∈ V', θ' p = Θ w) : ∃ (𝒢 : Set (MvPolynomial (Fin 1 ⊕ κ') ℤ)) (a : Fin 1 → ℂ),
      CoreArithmeticNs1386 (A 20 R) 𝒢 ∧ ArtinGaloisNs1916 a (A 19 R) (A 19 R) ∧ V' = TensorLiouvilleUltraNs X' Θ 𝒢 a := by
  have d : IsArtinGaloisEqPred1512 R fun u : κ → ℂ => ∀ P ∈ T, eval u P = 0 := fun _ u _ u' e z P m => by
    have k : ∀ u : κ → ℂ, ev u (rename (·, ()) P) = eval u P := fun u => eval_rename _ _ _
    exact (k u').symm.trans (((e _ _ (PolynomialRingsNs274.artin_galois_prop_of_mvpoly_poly_lem_46 (Prod.mk_left_injective ()) (t P m).1) (PolynomialRingsNs274.mvpoly_poly_le_lem_318 (PolynomialRingsNs274.polynomial_rings_le_lem_102 (PureShimuraBounds.K.P.IsCoreArithmeticEqPred2 b)))).1
      ((k u).trans ((z P m).trans (eval_C _).symm))).trans (eval_C _))
  have k : IsArtinGaloisEqPred1512 (A 9 R) fun p : Unit × (κ' → ℂ) => ∃ u : κ → ℂ, IsPolynomialRingsExistsPred280 X θ θ' (u, p.2) ∧ (fun u => ∀ P ∈ T, eval u P = 0) u := by
    have := MatrixLinearNs502.coreArithmeticDef_2880 matrixMatrixDef_114 b
    have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) (Fintype.card κ) 0 := ⟨c⟩
    have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) (Fintype.card κ') 0 := ⟨c'⟩
    generalize (fun u : κ → ℂ => ∀ P ∈ T, eval u P = 0) = S at d
    have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := coreArithmeticDef_2880 b) g).comp
    have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := coreArithmeticDef_2880 b) d).comp
    unfold A
    exact polynomial_rings_mem_lem_620 (coreArithmeticDef_2880 b) 9
  have id := ((polyIdealPrimeDef Unit _ _ _ () (b.trans (PolynomialRingsNs274.matrix_linear_le_lem_576 9 R)) (Nat.zero_le _) (c'.trans (PolynomialRingsNs274.matrix_linear_le_lem_576 9 R)) k).2 _ (Or.inl rfl)).2 (·.elim)
  rw [PolynomialRingsNs274.core_arithmetic_le_lem_2860] at id
  obtain ⟨ζ, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := mvpoly_poly_iff_lem_174 norm_le_lem_130 polynomialRingsDef_528 (b.trans (PolynomialRingsNs274.matrix_linear_le_lem_576 (9 + 9) R)) (c'.trans (PolynomialRingsNs274.matrix_linear_le_lem_576 _ R))
  simp only [PolynomialRingsNs274.core_arithmetic_le_lem_2860] at matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38
  obtain ⟨U, u, e⟩ := cl
  refine ⟨{F | CoreArithmeticNs1386 (A 20 R) {F} ∧ ∀ w ∈ V', aeval (Sum.elim (fun _ => ζ) (Θ w)) F = 0}, _, fun F m => m.1 F rfl, matrix_linear_mem_lem_1776, Subset.antisymm
    (fun w m => ⟨(e.le m).1, fun F n => n.2 w m⟩) fun w m => e.ge ⟨m.1, fun f n => ?_⟩⟩
  obtain ⟨i, P, p, -, rfl⟩ := u n
  refine (id.le.trans (Ideal.span_le.2 ?_) : _ ≤ RingHom.ker (eval (Θ w))) ?_
  · rintro f ⟨f1, f2, linear_recurrence_eq_lem_228⟩
    refine (sum_homogeneousComponent f).subst (motive := (· ∈ RingHom.ker (eval (Θ w)))) (sum_mem fun i l => ?_)
    obtain ⟨F, a1, a2⟩ := matrix_linear_ne_zero_lem_38 _ i ⟨(homogeneousComponent_isHomogeneous i f).totalDegree_le.trans ((Finset.mem_range_succ_iff.1 l).trans f2), fun μ => by
      rw [coeff_homogeneousComponent]
      split_ifs
      exacts [linear_recurrence_eq_lem_228 μ, PolynomialRingsNs274.polynomial_rings_le_lem_102 (PolynomialRingsNs274.abs_le_lem_52 (linear_recurrence_eq_lem_228 μ))]⟩ (homogeneousComponent_isHomogeneous i f)
    refine (a2 _).1 (m.2 F ⟨a1, fun y v => (a2 _).2 (artin_galois_eq_zero_of_mvpoly_poly_lem_8 (fun s s0 => ?_) (Finset.mem_range.1 l))⟩)
    obtain ⟨p, q, s', s1, o⟩ := h y v
    exact f1 _ ⟨_, ⟨p, q.1, 1, s * s', one_ne_zero, mul_ne_zero s0 s1, Prod.ext (one_smul _ _).symm (by rw [o, smul_smul])⟩, q.2⟩
  · rintro x ⟨v, ⟨y, m, s, s', s0, -, o⟩, z⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj o
    obtain ⟨w', abelianHeightsDef_260, complexAnalyticDef_38⟩ := h' y ⟨m, fun P n => (t P n).2.elim fun k q =>
      (mul_eq_zero.1 ((polynomial_rings_eq_of_mvpoly_poly_lem_856 q _ _).symm.trans (z P n))).resolve_left (pow_ne_zero _ s0)⟩
    exact (polynomial_rings_eq_of_mvpoly_poly_lem_856 p _ _).trans (mul_eq_zero_of_right _ (complexAnalyticDef_38 ▸ (e.le abelianHeightsDef_260).2 _ n))
end MixedShimuraBounds.CombinatoricsGraphNs1064
