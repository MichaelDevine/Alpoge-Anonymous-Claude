import Proofs.TensorLiouville.ConvexMeasureSitesNsMvpolyPolyIff
import Proofs.CoreArithmetic.KCoreArithmeticEqPart12
import Proofs.MatrixLinear.LMatrixLinear406

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.Z.ConvexMeasureSitesNs
open Matrix Complex MvPolynomial PureShimura.PolynomialRingsNs280 PureShimura.H PureShimura.L PureShimura.MatrixLinearNs806
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open MatrixLinearNs2372.F (linear_recurrence_le_lem AlgebraicNumbers)
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30)
open PureShimura.CombinatoricsGraphNs1064 (IsDiffAbsExistsPred)
open PureShimura.CombinatoricsGraphNs1064.P (CoreArithmeticNs3660)
variable {M k l : ℕ} {D : PolynomialRingsNs280} {α : CoreArithmeticNs1920 D.n ℚ} {γ : matrixLinearDef_768 D.n} {x y : IsPolynomialRingsEqPred490 D.n ℝ} {f f' : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {ι ι' : Type}

def MatrixLinearNs332 (E : Set (ι → ℂ)) (z : ι → ℂ) : Prop := ∀ P : MvPolynomial ι ℂ, (∀ e ∈ E, eval e P = 0) → eval z P = 0
theorem MatrixLinearNs332.map {E : Set (ι → ℂ)} {E' : Set (ι' → ℂ)} {z : ι → ℂ} (h : MatrixLinearNs332 E z) (g : ι' → ι) (m : ∀ e ∈ E, e ∘ g ∈ E') :
    MatrixLinearNs332 E' (z ∘ g) := fun P a => (eval_rename _ _ _).symm.trans (h _ fun e b => (eval_rename _ _ _).trans (a _ (m e b)))
theorem MatrixLinearNs332.eq {E : Set (ι → ℂ)} {z : ι → ℂ} (h : MatrixLinearNs332 E z) (P Q : MvPolynomial ι ℂ) (a : ∀ e ∈ E, eval e P = eval e Q) :
    eval z P = eval z Q := sub_eq_zero.1 ((map_sub _ _ _).symm.trans (h _ fun e b => (map_sub _ _ _).trans (sub_eq_zero.2 (a e b))))
theorem polynomial_rings_eq_of_mvpoly_poly_lem_856 [Fintype ι] {P : MvPolynomial ι ℂ} (h : P.IsHomogeneous k) (c : ℂ) (u : ι → ℂ) :
    eval (c • u) P = c ^ k * eval u P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d a => ?_
  rw [← h (mem_support_iff.1 a), Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, mul_left_comm,
    ← Finset.prod_mul_distrib]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => by simp [mul_pow])
theorem matrix_linear_eq_lem_7162 (θ : IsPolynomialRingsEqPred490 D.n ℝ → ι → ℂ) (c₀ : ι) (x : IsPolynomialRingsEqPred490 D.n ℝ) : linear_recurrence_le_lem θ c₀ x = (θ x c₀)⁻¹ • θ x :=
  _root_.funext fun _ => div_eq_inv_mul _ _
theorem artin_galois_exists_of_abs_prod_lem [Fintype ι] {θ : IsPolynomialRingsEqPred490 D.n ℝ → ι → ℂ} {𝒯} (h : D.Base M θ 𝒯) {c₀ : ι} {u : ι → ℂ}
    (z : MatrixLinearNs332 {e | ∃ x ∈ D.X, θ x c₀ ≠ 0 ∧ e = linear_recurrence_le_lem θ c₀ x} u) (t : ∃ T ∈ 𝒯, ∏ i ∈ T, u i ≠ 0) :
    ∃ x ∈ D.X, θ x c₀ ≠ 0 ∧ u = linear_recurrence_le_lem θ c₀ x := by
  have o : u c₀ = 1 := by
    simpa only [eval_X, map_one] using z.eq (MvPolynomial.X c₀) 1 (by
      rintro _ ⟨x, -, a, rfl⟩
      rw [eval_X, map_one]; exact div_self a)
  obtain ⟨x, m, p⟩ := h.model.image u (Function.ne_iff.2 ⟨c₀, o.trans_ne one_ne_zero⟩) t fun k P a b => z P (by
    rintro _ ⟨x, m, -, rfl⟩
    rw [matrix_linear_eq_lem_7162, polynomial_rings_eq_of_mvpoly_poly_lem_856 a, b x m, mul_zero])
  exact ⟨x, m, (core_arithmetic_ne_zero_lem_678 p c₀).1 (o.trans_ne one_ne_zero), _root_.funext fun b =>
    ((congrArg (u b / ·) o).trans (div_one _)).symm.trans (core_arithmetic_eq_lem_20128 p c₀ b)⟩

theorem witt_subspace_eq_lem_688 (h : D.ArtinGaloisNs1316 M k f) (h' : D.ArtinGaloisNs1316 M l f') : D.ArtinGaloisNs1316 M (k + l) fun y => f y * f' y :=
  ⟨(CoreArithmeticNs3660 D).mul_mem h.1 h'.1, fun γ g y m => by beta_reduce; rw [h.2 γ g y m, h'.2 γ g y m]; ring⟩
theorem mvpoly_poly_weighted_homog_eq_lem_16 (h : D.ArtinGaloisNs1316 M k f) (l : ℕ) : D.ArtinGaloisNs1316 M (k * l) fun y => f y ^ l :=
  ⟨(CoreArithmeticNs3660 D).pow_mem h.1 l, fun γ g y m => by beta_reduce; rw [h.2 γ g y m]; ring⟩
variable (cn : IsDiffAbsExistsPred) (c : ComplexAnalyticNs30 D) (I : D.MatrixLinearNs62 D α) (L : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, ∃ δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, α * submoduleDef_162 γ = submoduleDef_162 δ * α)
include cn c I L
theorem core_arithmetic_exists_lem_526 (h : D.ArtinGaloisNs1316 3 k f) : D.ArtinGaloisNs1316 M k (MatrixLinearNs826.idealIdealDef D (submoduleMatrixMatrixDef_2 α) k f) := by
  refine ⟨MatrixLinearNs826.K.core_arithmetic_mem_lem_978 cn matrix_linear_eq_lem_10916 submodule_eq_lem_448 c (MatrixLinearNs826.K.matrix_linear_mem_lem_54 I) h.1, fun γ g y m => ?_⟩
  obtain ⟨δ, d, e⟩ := L γ g
  have z : ∀ γ : matrixLinearDef_768 D.n, (artinGaloisDef_1108 ℝ γ).map ofReal = γ.1.map (Int.cast : ℤ → ℂ) := fun γ => Matrix.ext fun _ _ => ofReal_intCast _
  have e0 := congrArg (fun A => (submoduleMatrixMatrixDef_2 A).map ofRealHom) e
  simp only [matrix_eq_lem_2850, matrix_linear_eq_lem_8040, Matrix.map_mul] at e0
  have e1 := ((MatrixLinearNs826.K.IsAbsPropPred42 cn (MatrixLinearNs826.K.det_eq_lem_310 cn g) m).2 _).symm.trans ((congrArg (D.detDef_26 · y) e0).trans
    ((MatrixLinearNs826.K.IsAbsPropPred42 cn (MatrixLinearNs826.K.matrix_linear_mem_lem_54 I) m).2 _))
  have e2 : D.detDef_26 ((submoduleMatrixMatrixDef_2 α).map ofReal) (arithmeticAction γ y) * D.detDef_26 (γ.1.map Int.cast) y =
      D.detDef_26 (δ.1.map Int.cast) (matrix_linear_eq_lem_120 D α y) * D.detDef_26 ((submoduleMatrixMatrixDef_2 α).map ofReal) y := by rw [← z, ← z]; exact e1
  have matrix_linear_eq_lem_9940 : matrix_linear_eq_lem_120 D α (arithmeticAction γ y) = arithmeticAction δ (matrix_linear_eq_lem_120 D α y) := by rw [← core_arithmetic_mem_lem_614, ← core_arithmetic_mem_lem_614, ← submodule_eq_lem_418, e, submodule_eq_lem_418]
  change f (matrix_linear_eq_lem_120 D α (arithmeticAction γ y)) / _ = _ * (f (matrix_linear_eq_lem_120 D α y) / _)
  rw [matrix_linear_eq_lem_9940, h.2 δ d _ (core_arithmetic_mem_lem_602 I m), mul_div_assoc', div_eq_div_iff (pow_ne_zero _ (MatrixLinearNs826.K.IsAbsPropPred42 cn (MatrixLinearNs826.K.matrix_linear_mem_lem_54 I) (polynomial_rings_mem_lem_224 g m)).1)
    (pow_ne_zero _ (MatrixLinearNs826.K.IsAbsPropPred42 cn (MatrixLinearNs826.K.matrix_linear_mem_lem_54 I) m).1), mul_right_comm, ← mul_pow, ← e2, mul_pow]
  ring
theorem artin_galois_eq_of_abs_lem_20 (C : D.LinearRecurrenceNs6) (M0 : 0 < M) (LinearRecurrenceNs110 : 3 ∣ M) {c₀ : Fin (C.r M)} {a : Fin (C.r 3)} {z : Fin (C.r M) ⊕ Fin (C.r 3) → ℂ}
    (h : MatrixLinearNs332 {e | ∃ x ∈ D.X, C.θ M x c₀ ≠ 0 ∧ e ∘ .inl = linear_recurrence_le_lem (C.θ M) c₀ x ∧ e ∘ .inr = linear_recurrence_le_lem (C.θ 3) a (matrix_linear_eq_lem_120 D α x)} z)
    (m : x ∈ D.X) (n : C.θ M x c₀ ≠ 0) (e : z ∘ .inl = linear_recurrence_le_lem (C.θ M) c₀ x) : z ∘ .inr = linear_recurrence_le_lem (C.θ 3) a (matrix_linear_eq_lem_120 D α x) := by
  obtain ⟨k, -, h3⟩ := (polynomial_rings_eq_lem_3516 C).full
  obtain ⟨K, K0, hM⟩ := (C.base M M0 LinearRecurrenceNs110).1.full
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero K0.ne'
  have f := fun b => core_arithmetic_exists_lem_526 cn c I L ((h3 1 fun y => C.θ 3 y b).2 ⟨_, isHomogeneous_X ℂ b, fun y _ => (eval_X _).symm⟩)
  choose B mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 using fun a b => (hM (k * 1) _).1 ((show k * 1 * K + k * 1 = (K + 1) * (k * 1) by ring) ▸
    witt_subspace_eq_lem_688 (mvpoly_poly_weighted_homog_eq_lem_16 (f a) K) (f b))
  have linear_recurrence_eq_lem_476 : ∀ x ∈ D.X, C.θ M x c₀ ≠ 0 → ∃ J, J ≠ 0 ∧ ∀ a b,
      eval (linear_recurrence_le_lem (C.θ M) c₀ x) (B a b) = J * (C.θ 3 (matrix_linear_eq_lem_120 D α x) a ^ K * C.θ 3 (matrix_linear_eq_lem_120 D α x) b) := fun x m n =>
    ⟨_, mul_ne_zero (pow_ne_zero (k * 1) (inv_ne_zero n)) (pow_ne_zero (K + 1) (inv_ne_zero (pow_ne_zero (k * 1)
      (MatrixLinearNs826.K.IsAbsPropPred42 cn (MatrixLinearNs826.K.matrix_linear_mem_lem_54 I) m).1))), fun a b => by
        rw [matrix_linear_eq_lem_7162, polynomial_rings_eq_of_mvpoly_poly_lem_856 (mvpoly_poly_eq_lem_1986 a b), ← polynomial_rings_eq_lem_4406 a b x m]
        change _ * ((C.θ 3 (matrix_linear_eq_lem_120 D α x) a / _) ^ K * (C.θ 3 (matrix_linear_eq_lem_120 D α x) b / _)) = _
        generalize D.detDef_26 ((submoduleMatrixMatrixDef_2 α).map ofReal) x ^ (k * 1) = j
        ring⟩
  have r : ∀ (s t s' t' : Fin (C.r 3)) (P Q : MvPolynomial (Fin (C.r 3)) ℂ), (∀ w : Fin (C.r 3) → ℂ,
      w s ^ K * w t * eval (fun b => w b / w a) P = w s' ^ K * w t' * eval (fun b => w b / w a) Q) →
      C.θ 3 (matrix_linear_eq_lem_120 D α x) s ^ K * C.θ 3 (matrix_linear_eq_lem_120 D α x) t * eval (z ∘ .inr) P =
        C.θ 3 (matrix_linear_eq_lem_120 D α x) s' ^ K * C.θ 3 (matrix_linear_eq_lem_120 D α x) t' * eval (z ∘ .inr) Q := fun s t s' t' P Q w => by
    have := h.eq (rename .inl (B s t) * rename .inr P) (rename .inl (B s' t') * rename .inr Q) (by
      rintro y ⟨x, m, n, e, e'⟩
      obtain ⟨J, -, matrix_eq_zero_lem_168⟩ := linear_recurrence_eq_lem_476 x m n
      simp only [map_mul, eval_rename, e, e', matrix_eq_zero_lem_168, mul_assoc J]
      exact congrArg _ (w _))
    obtain ⟨J, ConvexMeasureNs1902, matrix_eq_zero_lem_168⟩ := linear_recurrence_eq_lem_476 x m n
    simp only [map_mul, eval_rename, e, matrix_eq_zero_lem_168, mul_assoc J] at this
    exact mul_left_cancel₀ ConvexMeasureNs1902 this
  funext b
  change z (.inr b) = C.θ 3 (matrix_linear_eq_lem_120 D α x) b / C.θ 3 (matrix_linear_eq_lem_120 D α x) a
  obtain ⟨s, s0⟩ := Function.ne_iff.1 ((polynomial_rings_eq_lem_3516 C).model.ne _ (core_arithmetic_mem_lem_602 I m))
  have r1 := r a a a b (MvPolynomial.X b) (MvPolynomial.X a) fun w => by simp only [eval_X]; ring
  have r2 := r a a a a (MvPolynomial.X a) 1 fun w => by by_cases o : w a = 0 <;> simp [o]
  have matrix_linear_le_lem_238 := r s s a a (MvPolynomial.X b) (MvPolynomial.X s ^ (K + 1) * MvPolynomial.X b) fun w => by
    by_cases o : w a = 0
    · simp [o]
    · simp only [map_mul, map_pow, eval_X, div_pow]
      field_simp
      ring
  simp only [eval_X, map_one, Function.comp_apply] at r1 r2 matrix_linear_le_lem_238
  generalize C.θ 3 (matrix_linear_eq_lem_120 D α x) = w at r1 r2 matrix_linear_le_lem_238 s0
  by_cases o : w a = 0
  · rw [o, mul_zero, zero_mul] at matrix_linear_le_lem_238
    rw [o, div_zero]
    exact (mul_eq_zero.1 matrix_linear_le_lem_238).resolve_left (mul_ne_zero (pow_ne_zero _ s0) s0)
  · rw [mul_left_cancel₀ (mul_ne_zero (pow_ne_zero K o) o) r2, mul_one, mul_assoc] at r1
    exact (eq_div_iff o).2 ((mul_comm _ _).trans (mul_left_cancel₀ (pow_ne_zero K o) r1))
omit cn c I L

variable (C : D.LinearRecurrenceNs6) {σ : ℂ ≃+* ℂ}
theorem artin_galois_iff_lem_346 (M0 : 0 < M) (LinearRecurrenceNs110 : 3 ∣ M) : C.ζ M ∈ AlgebraicNumbers := mem_algebraicClosure_iff.2 (C.base M M0 LinearRecurrenceNs110).2
theorem artin_galois_eq_zero_lem_948 {θ : IsPolynomialRingsEqPred490 D.n ℝ → ι → ℂ} (h : MatrixLinearNs2372.F.ArtinGaloisNs4 D.X θ σ x y) (a : ι) : θ y a ≠ 0 ↔ θ x a ≠ 0 :=
  (core_arithmetic_ne_zero_lem_678 h.2.2 a).trans (map_ne_zero σ)
theorem artin_galois_exists_lem_230 {θ : IsPolynomialRingsEqPred490 D.n ℝ → ι → ℂ} (h : MatrixLinearNs2372.F.ArtinGaloisNs4 D.X θ σ x y) (a b : ι) : σ (linear_recurrence_le_lem θ a x b) = linear_recurrence_le_lem θ a y b :=
  (map_div₀ σ _ _).trans (core_arithmetic_eq_lem_20128 h.2.2 a b).symm
theorem core_arithmetic_eq_zero_lem_426 (M0 : 0 < M) (LinearRecurrenceNs110 : 3 ∣ M) (matrix_linear_mem_lem_616 : σ (C.ζ 3) = C.ζ 3) (IsMatrixLinearExistsPred624 : σ (C.ζ M) = C.ζ M) (m : x ∈ D.X) {c₁}
    (n : C.θ 3 x c₁ ≠ 0) (h : ∀ i, σ (linear_recurrence_le_lem (C.θ 3) c₁ x i) = linear_recurrence_le_lem (C.θ 3) c₁ x i) :
    ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∃ u, C.SchemesCurvesNs244 σ x (arithmeticAction γ x) u ∧ MatrixLinearNs774 M (u M) 1 := by
  obtain ⟨x', u, a, b⟩ := (C.ex M σ M0 LinearRecurrenceNs110 IsMatrixLinearExistsPred624).1 x m
  have j := (C.ex 3 σ three_pos dvd_rfl matrix_linear_mem_lem_616).2 _ _ _ a (C.wf _ _ _ _ a).2.2.1
  obtain ⟨γ, g, rfl⟩ := ((polynomial_rings_eq_lem_3516 C).sep _ m _ j.2.1).1 (matrix_linear_prop_lem_1048 n ((artin_galois_eq_zero_lem_948 j _).2 n) fun i => (artin_galois_exists_lem_230 j _ i).symm.trans (h i))
  exact ⟨γ, g, u, a, b⟩

theorem core_arithmetic_eq_of_matrix_lem_476 (cn : IsDiffAbsExistsPred) (ch : ComplexAnalyticNs6.IsDiffExistsPred10) (artinGaloisDef_260 : MatrixLinearNs2372.F.IsAbsExistsPred170) (val_lt_lem_128 : ComplexAnalyticStruct6) (ga : CoreArithmeticNs4000) : CoreArithmeticNs2850 := by
  intro D C M a 𝒜 c₀ L p m n
  obtain ⟨c, -⟩ := ch D
  have LinearRecurrenceNs110 := primeCardDef L
  refine ⟨fun y hy t => ?_, fun c₁ j n1 => ?_⟩
  · have z : MatrixLinearNs332 {e | ∃ x ∈ D.X, C.θ M x c₀ ≠ 0 ∧ e = IsConvexMeasureLePred C M 𝒜 c₀ x} y := fun P h => hy P (val_lt_lem_128 _ _ P fun σ s => by
      have IsMatrixLinearExistsPred624 := s _ (artin_galois_iff_lem_346 C L.1 LinearRecurrenceNs110)
      obtain ⟨x, u, a1, a2⟩ := (C.ex M σ L.1 LinearRecurrenceNs110 IsMatrixLinearExistsPred624).1 p m
      have j := (C.ex M σ L.1 LinearRecurrenceNs110 IsMatrixLinearExistsPred624).2 _ _ _ a1 a2
      exact h _ ⟨x, j.2.1, (artin_galois_eq_zero_lem_948 j _).2 n, _root_.funext
        (ga D C M a 𝒜 σ p x u L (s _ (artin_galois_iff_lem_346 C three_pos dvd_rfl)) IsMatrixLinearExistsPred624 a1 a2 c₀)⟩)
    obtain ⟨x, a1, a2, a3⟩ := artin_galois_exists_of_abs_prod_lem (C.base M L.1 LinearRecurrenceNs110).1 (z.map .inl (by
      rintro _ ⟨x, a1, a2, rfl⟩; exact ⟨x, a1, a2, rfl⟩)) t
    refine ⟨x, a1, a2, _root_.funext ?_⟩
    rintro (j | ⟨i, s, b⟩)
    · exact (congrFun a3 j).symm
    · exact (congrFun (artin_galois_eq_of_abs_lem_20 cn c (L.2.1.choose_spec.2 i).1.1 (L.2.2 i) C L.1 LinearRecurrenceNs110 (a := s)
        (z.map (Sum.map id fun b => (i, s, b)) (by rintro _ ⟨x, a1, a2, rfl⟩; exact ⟨x, a1, a2, rfl, rfl⟩)) a1 a2 a3) b).symm
  · rw [← IntermediateField.isAlgebraic_adjoin_iff]
    have k : ∀ i, linear_recurrence_le_lem (C.θ 3) c₁ p i ∈ IntermediateField.adjoin ℚ (Set.range (linear_recurrence_le_lem (C.θ 3) c₁ p)) := fun i =>
      IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
    haveI : Countable (IntermediateField.adjoin ℚ (Set.range (linear_recurrence_le_lem (C.θ 3) c₁ p))) := Cardinal.mk_le_aleph0_iff.1
      ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans (max_le (max_le Cardinal.mk_le_aleph0
        (Set.finite_range _).countable.le_aleph0) le_rfl))
    generalize IntermediateField.adjoin ℚ (Set.range (linear_recurrence_le_lem (C.θ 3) c₁ p)) = F at *
    haveI : Countable (CoreArithmeticNs1920 D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
    haveI : Countable (matrixLinearDef_768 D.n) := Units.val_injective.countable
    have z : ∀ M, 0 < M → 3 ∣ M → C.ζ M ∈ algebraicClosure F ℂ := fun M a b =>
      mem_algebraicClosure_iff.2 ((C.base M a b).2.tower_top F)
    have : IsAlgebraic (algebraicClosure F ℂ) (IsConvexMeasureLePred C M 𝒜 c₀ p j) := (artinGaloisDef_260 (algebraicClosure F ℂ).toSubfield
      ((Algebraic.countable F ℂ).mono fun a h => mem_algebraicClosure_iff.1 h).to_subtype).2.1 _
        ((Set.countable_range fun γ : matrixLinearDef_768 D.n => IsConvexMeasureLePred C M 𝒜 c₀ (arithmeticAction γ p) j).mono (by
          rintro _ ⟨σ, s, rfl⟩
          have matrix_linear_mem_lem_616 := s _ (z 3 three_pos dvd_rfl)
          have IsMatrixLinearExistsPred624 := s _ (z M L.1 LinearRecurrenceNs110)
          obtain ⟨γ, -, u, a1, a2⟩ := core_arithmetic_eq_zero_lem_426 C L.1 LinearRecurrenceNs110 matrix_linear_mem_lem_616 IsMatrixLinearExistsPred624 m n1 fun i =>
            s _ ((algebraicClosure F ℂ).algebraMap_mem ⟨_, k i⟩)
          exact ⟨γ, (ga D C M a 𝒜 σ p _ u L matrix_linear_mem_lem_616 IsMatrixLinearExistsPred624 a1 a2 c₀ j).symm⟩))
    exact this.restrictScalars F

end PureShimura.Z.ConvexMeasureSitesNs
