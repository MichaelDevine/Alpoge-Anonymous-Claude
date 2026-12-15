import Proofs.PolynomialRings.CoreArithmeticNs1968CoeffStruct6
import Proofs.CoreArithmetic.KArtinGaloisIff
import Proofs.CoreArithmetic.AbCoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1968.Q
open Matrix PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1734.K Filter
open MvPolynomial hiding funext
open PolynomialRingsNs1684 (ArtinGaloisNs2550 Eqv matrixMatrixDef_106 PolynomialRingsNs232 val_iff_lem_8)
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem)
open CombinatoricsGraphNs1064.P (CoreArithmeticNs3660)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p d d' M k κ j : ℕ} {α β : CoreArithmeticNs1920 D.n ℚ} {f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {x : IsPolynomialRingsEqPred490 D.n ℝ}

theorem sum_ne_zero_of_abs_lem (h : ArtinGaloisNs3002 D D d α) (h' : ArtinGaloisNs3002 D D d β) {A B : CoreArithmeticNs1920 D.n ℤ} (a : matrixMatrixDef_106 A = (d : ℚ) • α) (b : matrixMatrixDef_106 B = (d : ℚ) • β)
    (c : MatrixLinearNs774 (M * d ^ 2) A B) : ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, α = submoduleDef_162 γ * β := by
  have d0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h.1.ne'
  have k : ∀ {α β : CoreArithmeticNs1920 D.n ℚ} {A B : CoreArithmeticNs1920 D.n ℤ}, ArtinGaloisNs3002 D D d β → matrixMatrixDef_106 A = (d : ℚ) • α → matrixMatrixDef_106 B = (d : ℚ) • β → MatrixLinearNs774 (M * d ^ 2) A B →
      ∃ Z : CoreArithmeticNs1920 D.n ℤ, matrixMatrixDef_106 (1 + (M : ℤ) • Z) = α * β⁻¹ := fun {α β A B} h a b c => by
    obtain ⟨B', b'⟩ := (complex_analytic_iff_lem_66.1 h).2.2.2.2.2
    choose Z IsConvexMeasureExistsPred82 using c
    have e : α = β + ((M : ℚ) * d) • matrixMatrixDef_106 (of Z) := smul_right_injective _ d0 (Matrix.ext fun i j => by
      have := congrArg (Int.cast : ℤ → ℚ) (IsConvexMeasureExistsPred82 i j)
      simp only [smul_add, ← a, ← b]
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, matrixMatrixDef_106, map_apply, of_apply, smul_eq_mul] at this ⊢
      push_cast at this
      linear_combination this)
    refine ⟨of Z * B', (map_add (Int.castRingHom ℚ).mapMatrix _ _).trans ?_⟩
    rw [map_one, map_zsmul, map_mul, e, add_mul, core_arithmetic_eq_lem_13728 h, ← Int.cast_smul_eq_zsmul ℚ]
    change 1 + _ • (matrixMatrixDef_106 (of Z) * matrixMatrixDef_106 B') = _
    simp only [b', smul_mul_assoc, mul_smul_comm, smul_smul, Int.cast_natCast]
  obtain ⟨Z, e⟩ := k h' a b c
  obtain ⟨Z', e'⟩ := k h b a fun i j => dvd_sub_comm.1 (c i j)
  obtain ⟨γ, g1, g2⟩ := artin_galois_eq_lem_3544 (complex_analytic_prop_lem_10 h (core_arithmetic_eq_lem_25606 h')) e (e'.trans (by rw [Matrix.mul_inv_rev, inv_eq_left_inv (core_arithmetic_eq_lem_13728 h')]))
  exact ⟨γ, core_arithmetic_iff_lem_334.2 ⟨g1, fun i j => by rw [g2, add_sub_cancel_left]; exact Dvd.intro _ rfl⟩, by
    rw [show submoduleDef_162 γ = _ from (congrArg matrixMatrixDef_106 g2).trans e, mul_assoc, core_arithmetic_eq_lem_21856 h', mul_one]⟩
theorem abelian_heights_eq_lem_8 (S : Set (CoreArithmeticNs1920 D.n ℚ)) (N : ℕ) (MatrixLinearNs996 : 0 < N) (A : CoreArithmeticNs1920 D.n ℚ → CoreArithmeticNs1920 D.n ℤ)
    (h : ∀ α ∈ S, ∀ β ∈ S, MatrixLinearNs774 N (A α) (A β) → ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, α = submoduleDef_162 γ * β) : ∃ T : Finset (CoreArithmeticNs1920 D.n ℚ),
      T.card ≤ N ^ D.n ^ 2 ∧ ↑T ⊆ S ∧ ∀ α ∈ S, ∃! β, β ∈ T ∧ ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, α = submoduleDef_162 γ * β := by
  classical
  have : NeZero N := ⟨MatrixLinearNs996.ne'⟩
  let r : Setoid S := ⟨fun α β => ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, α.1 = submoduleDef_162 γ * β.1, fun α => ⟨1, one_mem _, by
    rw [show submoduleDef_162 1 = 1 from L.matrix_eq_lem_1670, one_mul]⟩, fun ⟨γ, g, e⟩ => ⟨γ⁻¹, inv_mem g, by
      rw [e, ← mul_assoc, show submoduleDef_162 γ⁻¹ * submoduleDef_162 γ = 1 from (L.matrix_linear_eq_lem_8980 γ).2, one_mul]⟩,
    fun ⟨γ, g, e⟩ ⟨δ, g', e'⟩ => ⟨γ * δ, mul_mem g g', by rw [e, e', core_arithmetic_eq_lem_18252, mul_assoc]⟩⟩
  have i : Function.Injective fun q : Quotient r => fun i : Fin D.n × Fin D.n => (A q.out.1 i.1 i.2 : ZMod N) :=
    fun q q' e => Quotient.out_equiv_out.1 (h _ q.out.2 _ q'.out.2 fun i j =>
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).1 (congrFun e (i, j)).symm)
  have := Fintype.ofInjective _ i
  refine ⟨Finset.univ.image fun q : Quotient r => q.out.1, Finset.card_image_le.trans ((Fintype.card_le_of_injective _ i).trans_eq
    (by simp [pow_two])), fun _ m => ?_, fun α m => ⟨_, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ ⟦⟨α, m⟩⟧),
      r.symm (Quotient.mk_out (s := r) ⟨α, m⟩)⟩, fun _ ⟨a, b⟩ => ?_⟩⟩
  · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 m
    exact q.out.2
  · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 a
    rw [(Quotient.sound (s := r) (a := ⟨α, m⟩) b).trans q.out_eq]
theorem polynomial_rings_exists_lem_730 : IsCoprimeCardExistsPred := fun D d M m => by
  have ch : ∀ d, ∃ A : CoreArithmeticNs1920 D.n ℚ → CoreArithmeticNs1920 D.n ℤ, ∀ α, ArtinGaloisNs3002 D D d α → matrixMatrixDef_106 (A α) = (d : ℚ) • α := fun d => by
    choose! A h using fun α (h : ArtinGaloisNs3002 D D d α) => (complex_analytic_iff_lem_66.1 h).2.2.2.2.1
    exact ⟨A, h⟩
  refine ⟨?_, fun p j κ c => ?_⟩
  · obtain ⟨A, h⟩ := ch d
    obtain rfl | d0 := d.eq_zero_or_pos
    · exact ⟨∅, fun α a => a.1.false.elim⟩
    exact (abelian_heights_eq_lem_8 {α | ArtinGaloisNs3002 D D d α} (M * d ^ 2) (by positivity) A fun α a β b => sum_ne_zero_of_abs_lem a b (h α a) (h β b)).imp
      fun T t α a => (t.2.2 α a).exists
  obtain ⟨A, h⟩ := ch (p ^ j)
  obtain d0 | d0 := (p ^ j).eq_zero_or_pos
  · exact ⟨∅, Nat.zero_le _, by simp, fun α a => (a.1.1.ne' d0).elim⟩
  rw [mul_comm 2, pow_mul, pow_mul]
  refine abelian_heights_eq_lem_8 _ _ (by positivity) A fun α ⟨a, e⟩ β ⟨b, e'⟩ k => sum_ne_zero_of_abs_lem a b (h α a) (h β b) fun r s => ?_
  obtain ⟨i, X, e⟩ := polynomial_rings_prop_of_abs_lem_30 m (norm_le_lem_270.2 fun q => (norm_le_lem_270.1 e q).trans (norm_le_lem_270.1 e' q).symm)
  rw [Nat.cast_mul]
  refine IsCoprime.mul_dvd (Nat.isCoprime_iff_coprime.2 ((c.pow_right j).pow_right 2)) (IsCoprime.dvd_of_dvd_mul_left
    (Nat.isCoprime_iff_coprime.2 (c.pow_right i)) ⟨p ^ j * X r s, Int.cast_injective (α := ℚ) ?_⟩) (k r s)
  have e1 := congrFun (congrFun e r) s
  have matrix_linear_eq_lem_9940 := congrFun (congrFun (h α a) r) s
  have matrix_linear_eq_lem_662 := congrFun (congrFun (h β b) r) s
  simp only [Matrix.sub_apply, Matrix.smul_apply, matrixMatrixDef_106, map_apply, smul_eq_mul] at e1 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 ⊢
  push_cast at matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 ⊢
  linear_combination (p : ℚ) ^ i * (matrix_linear_eq_lem_9940 - matrix_linear_eq_lem_662) + p ^ j * e1

theorem core_arithmetic_eq_lem_7758 (h : ArtinGaloisNs3002 D D d α) : D.MatrixLinearNs62 D α :=
  ⟨(rank_of_isUnit _ (IsUnit.of_mul_eq_one _ (core_arithmetic_eq_lem_13728 h))).trans (Fintype.card_fin _), rfl, h.2.1⟩
theorem polynomial_rings_ne_zero_lem_182 (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (h : ArtinGaloisNs3002 D D d α) (m : x ∈ D.X) : D.detDef_26 (coeff_deg_sum_mem_lem α) x ≠ 0 ∧
    ∀ β, D.detDef_26 (coeff_deg_sum_mem_lem (β * α)) x = D.detDef_26 (coeff_deg_sum_mem_lem β) (mvpoly_poly_eq_lem_4 α x) * D.detDef_26 (coeff_deg_sum_mem_lem α) x := by
  have a : N.MatrixLinearNs34 D (submoduleMatrixMatrixDef_2 α) := ⟨isUnit_det_of_right_inverse (B := submoduleMatrixMatrixDef_2 α⁻¹) (by rw [← L.matrix_eq_lem_2850, core_arithmetic_eq_lem_13728 h, L.matrix_eq_lem_870]),
    L.submodule_abs_mem_lem_16 h.2.1⟩
  have := (cn D).1 _ (MatrixLinearNs806.Ab.matrix_det_eq_lem_186 a) x m _ (((cn D).2.1 _ ⟨a, h.2.1.2⟩).2 x m)
  rw [show (submoduleMatrixMatrixDef_2 α).map Complex.ofReal = coeff_deg_sum_mem_lem α from Matrix.ext fun i j => Complex.ofReal_ratCast _] at this
  exact ⟨this.1, fun β => matrix_eq_lem_2252 β α ▸ this.2.1 _⟩
def cont_measurable_norm_eq_lem (k : ℕ) (α : CoreArithmeticNs1920 D.n ℚ) (f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (x : IsPolynomialRingsEqPred490 D.n ℝ) : ℂ := f (mvpoly_poly_eq_lem_4 α x) / D.detDef_26 (coeff_deg_sum_mem_lem α) x ^ k
theorem polynomial_rings_mem_lem_626 (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (h : ArtinGaloisNs3002 D D d α) (m : x ∈ D.X) : cont_measurable_norm_eq_lem k β f (mvpoly_poly_eq_lem_4 α x) = D.detDef_26 (coeff_deg_sum_mem_lem α) x ^ k * cont_measurable_norm_eq_lem k (β * α) f x := by
  rw [cont_measurable_norm_eq_lem, cont_measurable_norm_eq_lem, (polynomial_rings_ne_zero_lem_182 cn h m).2, core_arithmetic_eq_lem_9512, mul_pow, ← div_div, mul_div_cancel₀ _ (pow_ne_zero _ (polynomial_rings_ne_zero_lem_182 cn h m).1)]
theorem polynomial_rings_eq_lem_5958 (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (a : D.ArtinGaloisNs1316 M k f) {γ : matrixLinearDef_768 D.n} (g : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) (h : ArtinGaloisNs3002 D D d α) (m : x ∈ D.X) :
    cont_measurable_norm_eq_lem k (submoduleDef_162 γ * α) f x = cont_measurable_norm_eq_lem k α f x := by
  rw [cont_measurable_norm_eq_lem, cont_measurable_norm_eq_lem, (polynomial_rings_ne_zero_lem_182 cn h m).2, core_arithmetic_eq_lem_9512, core_arithmetic_eq_lem_4192, a.2 γ g (mvpoly_poly_eq_lem_4 α x) (h.2.1.2 x m), mul_pow, ← matrix_eq_lem_2290,
    mul_div_mul_left _ _ (pow_ne_zero _ (polynomial_rings_ne_zero_lem_182 cn (matrix_linear_mem_lem_924 g) (x := mvpoly_poly_eq_lem_4 α x) (h.2.1.2 x m)).1)]
theorem witt_subspace_eq_lem_688 (a : D.ArtinGaloisNs1316 M k f) (b : D.ArtinGaloisNs1316 M κ g) : D.ArtinGaloisNs1316 M (k + κ) fun x => f x * g x :=
  ⟨(CoreArithmeticNs3660 D).mul_mem a.1 b.1, fun γ c y m => by simp only [a.2 γ c y m, b.2 γ c y m]; ring⟩
theorem mvpoly_poly_weighted_homog_eq_lem_16 (a : D.ArtinGaloisNs1316 M k f) (n : ℕ) : D.ArtinGaloisNs1316 M (k * n) fun x => f x ^ n :=
  ⟨(CoreArithmeticNs3660 D).pow_mem a.1 n, fun γ c y m => by simp only [a.2 γ c y m]; ring⟩
theorem witt_subspace_eq_lem_1516 {M' : ℕ} (a : D.ArtinGaloisNs1316 M k f) (h : M ∣ M') : D.ArtinGaloisNs1316 M' k f := ⟨a.1, fun γ c => a.2 γ (core_arithmetic_le_lem_6248 h c)⟩
theorem polynomial_rings_le_lem_340 {ι : Type} {θ : IsPolynomialRingsEqPred490 D.n ℝ → ι → ℂ} (w : AbelianHeightsNs16.ConvexMeasureNs1494 D M θ k) (i : ι) : D.ArtinGaloisNs1316 M k fun y => θ y i :=
  mul_one k ▸ (w.2 1 _).2 ⟨X i, isHomogeneous_X _ i, fun _ _ => (eval_X i).symm⟩
variable (v : ArtinGaloisNs2550 p)
theorem polynomial_rings_le_lem_518 (x : IsPolynomialRingsEqPred490 D.n ℝ) (i) : v.ν (C.θ 3 x i) ≤ val_iff_lem_8 C v x :=
  le_ciSup (f := fun i => v.ν (C.θ 3 x i)) (Finite.bddAbove_range _) i
theorem fin_place_log_lt_lem (m : x ∈ D.X) : 0 < val_iff_lem_8 C v x ∧ ∃ i, val_iff_lem_8 C v x = v.ν (C.θ 3 x i) := by
  obtain ⟨i, e⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne x m)
  have : Nonempty _ := ⟨i⟩
  exact ⟨(v.ν.pos e).trans_le (polynomial_rings_le_lem_518 v x i), (exists_eq_ciSup_of_finite).imp fun _ => Eq.symm⟩
theorem matrix_coeff_eq_of_mvpoly_poly_lem (w : ∀ i, D.ArtinGaloisNs1316 3 k fun y => C.θ 3 y i) (h3 : 3 ∣ M) :
    PolynomialRingsNs232 C v M κ f ↔ D.ArtinGaloisNs1316 M (k * κ) f ∧ ∀ y ∈ D.X, v.ν (f y) ≤ val_iff_lem_8 C v y ^ κ := by
  have e := fun γ (g : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) y m => (funext fun i => (w i).2 γ (core_arithmetic_le_lem_6248 h3 g) y m :
    C.θ 3 (arithmeticAction γ y) = D.detDef_26 (γ.1.map Int.cast) y ^ k • C.θ 3 y)
  exact ⟨fun h => ⟨⟨h.1, fun γ g y m => by rw [pow_mul]; exact h.2.2 γ g y m _ (e γ g y m)⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2,
    fun γ g y m s q => by rw [h.1.2 γ g y m, pow_mul, smul_left_injective ℂ
      ((C.base 3 three_pos dvd_rfl).1.model.ne y m) (q.symm.trans (e γ g y m))]⟩⟩
theorem supp_coeff_le_of_mvpoly_poly_lem_38 {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} {n : ℕ} (h : P.IsHomogeneous n) {z : ι → ℂ} {r : ℝ}
    (b : ∀ i, v.ν (z i) ≤ r) : v.ν (eval z P) ≤ (∑ μ ∈ P.support, v.ν (P.coeff μ)) * r ^ n := by
  rw [eval_eq', Finset.sum_mul]
  refine (v.ν.sum_le _ _).trans (Finset.sum_le_sum fun μ m => ?_)
  rw [map_mul, map_prod, ← (DFunLike.congr_fun Finsupp.degree_eq_weight_one μ).trans (h (mem_support_iff.1 m)),
    Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => v.ν.nonneg _) fun i _ =>
    (map_pow _ _ _).trans_le (pow_le_pow_left₀ (v.ν.nonneg _) (b i) _)) (v.ν.nonneg _)
theorem polynomial_rings_iff_lem_234 (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (sl : MatrixLinearNs806.SL) (m : 0 < M) (a : D.ArtinGaloisNs1316 M k f) : ∃ S : Finset (D.X → ℂ),
    (∀ F, F ∈ S ↔ ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, F = D.X.restrict (cont_measurable_norm_eq_lem k (submoduleDef_162 γ) f)) ∧ D.X.restrict f ∈ S ∧
    ∀ F ∈ S, ∃ F' ∈ D.IsNormAbsExistsPred8, F = D.X.restrict F' ∧ ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, D.X.restrict (CombinatoricsGraphNs1064.idealIdealDef D γ k F') ∈ S := by
  obtain ⟨T, t⟩ := (polynomial_rings_exists_lem_730 D 1 M m).1
  have artin_galois_mem_lem_526 : {F | ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, F = D.X.restrict (cont_measurable_norm_eq_lem k (submoduleDef_162 γ) f)}.Finite :=
    (T.finite_toSet.image fun β => D.X.restrict (cont_measurable_norm_eq_lem k β f)).subset (by
      rintro _ ⟨γ, g, rfl⟩
      obtain ⟨β, b, δ, c, e⟩ := t _ (matrix_linear_mem_lem_924 g)
      refine ⟨β, b, funext fun x => Eq.trans ?_ (polynomial_rings_eq_lem_5958 cn a (inv_mem c) (matrix_linear_mem_lem_924 g) x.2)⟩
      rw [e, ← mul_assoc, show submoduleDef_162 δ⁻¹ * submoduleDef_162 δ = 1 from (L.matrix_linear_eq_lem_8980 δ).2, one_mul]
      rfl)
  refine ⟨artin_galois_mem_lem_526.toFinset, fun F => artin_galois_mem_lem_526.mem_toFinset, artin_galois_mem_lem_526.mem_toFinset.2 ⟨1, one_mem _, funext fun x => ?_⟩, fun F h => ?_⟩
  · show f x = cont_measurable_norm_eq_lem k (submoduleDef_162 1) f x
    rw [cont_measurable_norm_eq_lem, show submoduleDef_162 (1 : matrixLinearDef_768 D.n) = 1 from L.matrix_eq_lem_1670, matrix_linear_ne_zero_lem_240, matrix_mem_lem_142, CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_21562 cn x.2, one_pow, div_one]
  obtain ⟨γ, g, rfl⟩ := artin_galois_mem_lem_526.mem_toFinset.1 h
  refine ⟨_, (((sl D _ (core_arithmetic_eq_lem_7758 (matrix_linear_mem_lem_924 g))).1 M m).choose_spec.2 k f a).1, rfl, fun δ c => artin_galois_mem_lem_526.mem_toFinset.2
    ⟨γ * δ, mul_mem g c, funext fun x => ?_⟩⟩
  show cont_measurable_norm_eq_lem k (submoduleDef_162 γ) f (arithmeticAction δ x) / D.detDef_26 (δ.1.map Int.cast) x ^ k = _
  rw [← core_arithmetic_eq_lem_4192, polynomial_rings_mem_lem_626 cn (matrix_linear_mem_lem_924 c) x.2, ← matrix_eq_lem_2290, mul_div_cancel_left₀ _ (pow_ne_zero _ (polynomial_rings_ne_zero_lem_182 cn (matrix_linear_mem_lem_924 c) x.2).1), core_arithmetic_eq_lem_18252]
  rfl
theorem core_arithmetic_eq_lem_244 (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (sl : MatrixLinearNs806.SL) (IsMatrixSumEqPred2 : ArtinGaloisNs2080.IsMvpolyPolyAbsExistsPred12) (w : AbelianHeightsNs16.ConvexMeasureNs1494 D 3 (C.θ 3) k) (m : 0 < M) (a : D.ArtinGaloisNs1316 M (k * κ) f) :
    ∀ᶠ j : ℕ in atTop, ∀ y ∈ D.X, v.ν (f y) ≤ p ^ j * val_iff_lem_8 C v y ^ κ := by
  obtain ⟨S, -, s1, s2⟩ := polynomial_rings_iff_lem_234 cn sl m a
  obtain ⟨P, p1, -, p2, core_arithmetic_ne_zero_lem_70⟩ := IsMatrixSumEqPred2 D 3 k κ _ _ S w s2
  refine ((tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 v.hp.1.one_lt : (1 : ℝ) < p)).eventually_ge_atTop
    (1 + ∑ e ∈ Finset.range P.natDegree, ∑ μ ∈ (P.coeff e).support, v.ν ((P.coeff e).coeff μ))).mono fun j b y h =>
      le_trans ?_ (mul_le_mul_of_nonneg_right b (pow_pos (fin_place_log_lt_lem v h).1 κ).le)
  have z := (core_arithmetic_ne_zero_lem_70 ⟨y, h⟩ (f y)).trans (Finset.prod_eq_zero s1 (sub_self _))
  have r := pow_pos (fin_place_log_lt_lem (C := C) v h).1 κ
  have t : ∀ e, 0 ≤ ∑ μ ∈ (P.coeff e).support, v.ν ((P.coeff e).coeff μ) := fun e => Finset.sum_nonneg fun _ _ => v.ν.nonneg _
  by_contra! c
  have c1 := (le_mul_of_one_le_left r.le (le_add_of_nonneg_right (Finset.sum_nonneg fun e _ => t e))).trans_lt c
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, p1.coeff_natDegree, map_one, one_mul,
    add_eq_zero_iff_neg_eq] at z
  have u := pow_pos (r.trans c1) P.natDegree
  refine (mul_lt_mul_of_pos_right c u).not_ge (le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) r.le) u.le))
  rw [mul_assoc, Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_left (((map_pow v.ν _ _).symm.trans ((congrArg v.ν z.symm).trans (v.ν.map_neg _))).trans_le
    (v.ν.sum_le _ _)) (v.ν.nonneg _)).trans ((Finset.mul_sum _ _ _).trans_le (Finset.sum_le_sum fun e q => ?_))
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 q)
  have := supp_coeff_le_of_mvpoly_poly_lem_38 v (p2 e) (polynomial_rings_le_lem_518 v y)
  rw [hn, show e + n + 1 - e = n + 1 by omega, pow_mul, pow_succ] at this
  rw [map_mul, map_pow, hn]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (this.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ r.le c1.le n) r.le) (t e))) (by positivity)) (v.ν.nonneg _)).trans_eq ?_
  ring

end PureShimura.CoreArithmeticNs1968.Q
