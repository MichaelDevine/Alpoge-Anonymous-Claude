import Proofs.ComplexAnalytic.MixedShimuraNormMatrixDet
import Proofs.MatrixLinear.LMatrixLinearMemPart2
import Proofs.PolynomialRings.PolynomialRingsNs1144LinearRecurrenceIff

set_option autoImplicit false
noncomputable section
namespace MixedShimura.AbelianHeightsNs16
open Matrix Complex PureShimura PureShimura.L Set
open CoreArithmeticNs192.PolynomialRingsNs1144 (linear_recurrence_iff_lem_94 CombinatoricsGraphNs30)
open MatrixLinearNs2372.F (IsAbsExistsPred10)

variable {n : ℕ} {D : SchemesCurvesNs262 n} {μ₀ μ s : IsPolynomialRingsEqPred490 n ℂ} {Γ Λ : Subgroup (matrixLinearDef_768 n)} {γ : matrixLinearDef_768 n} {W : Set (IsPolynomialRingsEqPred490 n ℂ)} {U : MatrixLinearNs1520 n}
section
variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {L : MatrixMatrixSumStruct n} {g : CoreArithmeticNs1920 n R}
theorem matrix_sum_eq_lem_132 (x : IsPolynomialRingsEqPred490 n R) : (ad L R x).map φ = ad L S (φ ∘ x) := by ext; simp [ad, Matrix.sum_apply]
theorem linear_recurrence_eq_lem_50 (g : CoreArithmeticNs1920 n R) (x : IsPolynomialRingsEqPred490 n R) : φ ∘ (g *ᵥ x) = g.map φ *ᵥ (φ ∘ x) := funext fun i => RingHom.map_mulVec φ g x i
theorem core_arithmetic_eq_of_inj_lem_58 (i : Function.Injective φ) (h : MatrixLinearNs2814 L (g.map φ)) : MatrixLinearNs2814 L g := fun x => Matrix.map_injective i (by
  simp only [Matrix.map_mul, matrix_sum_eq_lem_132, linear_recurrence_eq_lem_50]; exact h _)
theorem artin_galois_eq_lem_5362 (h : MatrixLinearNs2814 L g) : MatrixLinearNs2814 L (g.map φ) := LinearMap.congr_fun (f := LinearMap.mulLeft S (g.map φ) ∘ₗ matrixDef_478 L S)
    (g := LinearMap.mulRight S (g.map φ) ∘ₗ matrixDef_478 L S ∘ₗ toLin' (g.map φ)) ((Pi.basisFun S _).ext fun i => by
  have := congrArg (·.map φ) (h (Pi.single i 1))
  simp only [Matrix.map_mul, matrix_sum_eq_lem_132, linear_recurrence_eq_lem_50] at this
  rwa [show φ ∘ Pi.single i 1 = Pi.basisFun S _ i by ext j; simp [Pi.single_apply]] at this)
end
variable (D μ₀ γ) in
abbrev LinearRecurrenceNs94 : Prop := IsMatrixLinearEqPred634 D μ₀ (artinGaloisDef_1108 ℝ γ)
def ac (γ : matrixLinearDef_768 n) (μ : IsPolynomialRingsEqPred490 n ℂ) : IsPolynomialRingsEqPred490 n ℂ := artinGaloisDef_1108 ℂ γ *ᵥ μ
theorem matrix_eq_lem_1366 (γ : matrixLinearDef_768 n) : (artinGaloisDef_1108 ℝ γ).map ofReal = artinGaloisDef_1108 ℂ γ := Matrix.ext fun _ _ => ofReal_intCast _
theorem matrix_linear_eq_lem_6616 (γ δ : matrixLinearDef_768 n) (μ) : ac (γ * δ) μ = ac γ (ac δ μ) := by rw [ac, matrix_eq_lem_940, ← mulVec_mulVec]; rfl
theorem core_arithmetic_eq_lem_3796 (μ : IsPolynomialRingsEqPred490 n ℂ) : ac 1 μ = μ := by rw [ac, matrix_eq_lem_1670, one_mulVec]
theorem matrix_linear_eq_lem_13912 (γ : matrixLinearDef_768 n) (μ) : ac γ⁻¹ (ac γ μ) = μ := by rw [← matrix_linear_eq_lem_6616, inv_mul_cancel, core_arithmetic_eq_lem_3796]
theorem linear_recurrence_exists_lem_4 (x y : IsPolynomialRingsEqPred490 n ℚ) : ad D.L ℂ (matrix_det_eq_lem_2 ℂ x) *ᵥ matrix_det_eq_lem_2 ℂ y = matrix_det_eq_lem_2 ℂ (ad D.L ℚ x *ᵥ y) :=
  ((linear_recurrence_eq_lem_50 (Rat.castHom ℂ) _ y).trans (congrArg (· *ᵥ _) (matrix_sum_eq_lem_132 _ x))).symm
theorem matrix_mem_lem_10 (x : IsPolynomialRingsEqPred490 n ℚ) : artinGaloisDef_1108 ℂ γ *ᵥ matrix_det_eq_lem_2 ℂ x = matrix_det_eq_lem_2 ℂ (artinGaloisDef_1108 ℚ γ *ᵥ x) :=
  ((linear_recurrence_eq_lem_50 (Rat.castHom ℂ) _ x).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => Rat.cast_intCast _))).symm
theorem submodule_mem_lem_122 (u : s ∈ OptimalSubvarieties.submoduleDef_192 ℂ (D.u : Set (IsPolynomialRingsEqPred490 n ℚ))) : s ∈ matrixLinearDef_1292 D.L D.w ℂ 2 :=
  ((Submodule.span_le (p := LinearMap.eqLocus (toLin' (ad D.L ℂ (matrix_det_eq_lem_2 ℂ D.w))) (((2 : ℕ) : ℂ) • LinearMap.id))).2 (by
    rintro _ ⟨x, m, rfl⟩
    exact (linear_recurrence_exists_lem_4 D.w x).trans ((congrArg (matrix_det_eq_lem_2 ℂ) (D.low m)).trans (funext fun i => by simp [matrix_det_eq_lem_2]))) u :)
namespace LinearRecurrenceNs94
variable (h : LinearRecurrenceNs94 D μ₀ γ)
include h
theorem artinGaloisDef_8 (R : Type) [CommRing R] : MatrixLinearNs2814 D.L (artinGaloisDef_1108 R γ) := artin_galois_eq_lem_5362 (Int.castRingHom R) (core_arithmetic_eq_of_inj_lem_58 (Int.castRingHom ℝ) Int.cast_injective h.2.1)
theorem IsAbsExistsPred156 : ac γ '' matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ = matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ := by have := h.2.2.2; rwa [matrix_eq_lem_1366] at this
theorem convex_measure_mem_lem_12 (u : μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) : ac γ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ := h.IsAbsExistsPred156.le ⟨μ, u, rfl⟩
theorem mem' (u : μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) : ac γ⁻¹ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ := by obtain ⟨x, v, rfl⟩ := h.IsAbsExistsPred156.ge u; rwa [matrix_linear_eq_lem_13912]
theorem polynomial_rings_exists_lem (u : s ∈ matrixLinearDef_1292 D.L D.w ℂ 2) : artinGaloisDef_1108 ℂ γ *ᵥ s = s := by
  have p : ∀ (φ : ℂ →ₗ[ℝ] ℝ) (A : CoreArithmeticNs1920 n ℝ), φ ∘ (A.map ofReal *ᵥ s) = A *ᵥ (φ ∘ s) := fun φ A => funext fun i => by
    simp only [Function.comp, mulVec, dotProduct, map_sum, Matrix.map_apply, ← real_smul, map_smul, smul_eq_mul]
  have q : ∀ φ : ℂ →ₗ[ℝ] ℝ, φ ∘ (artinGaloisDef_1108 ℂ γ *ᵥ s) = φ ∘ s := fun φ => by
    rw [← matrix_eq_lem_1366, p]
    refine h.2.2.1 _ ((p φ _).symm.trans ?_)
    rw [← matrix_eq_lem_400, show mvpoly_poly_eq_lem_10 (matrix_det_eq_lem_2 ℝ D.w) = matrix_det_eq_lem_2 ℂ D.w from funext fun _ => ofReal_ratCast _, show _ *ᵥ s = _ from u]
    exact funext fun i => by simp [two_mul]
  exact funext fun i => Complex.ext (congrFun (q reLm) i) (congrFun (q imLm) i)
theorem nu_2 (u : s ∈ matrixLinearDef_1292 D.L D.w ℂ 2) : artinGaloisDef_1108 ℂ γ * (1 + ad D.L ℂ s) = (1 + ad D.L ℂ s) * artinGaloisDef_1108 ℂ γ := by
  rw [mul_add, add_mul, h.artinGaloisDef_8 ℂ s, h.polynomial_rings_exists_lem u, mul_one, one_mul]
theorem matrix_linear_exists_lem {B} (f : IsFrame D μ₀ μ B) : IsFrame D μ₀ (ac γ⁻¹ μ) ((artinGaloisDef_1108 ℂ γ)ᵀ * of B :) := ⟨h.mem' f.1, by
  change _ * ((artinGaloisDef_1108 ℂ γ)ᵀ * of B) = -((artinGaloisDef_1108 ℂ γ)ᵀ * of B)
  rw [← Matrix.mul_assoc, ← transpose_mul, h.artinGaloisDef_8 ℂ, show artinGaloisDef_1108 ℂ γ *ᵥ _ = μ from matrix_linear_eq_lem_13912 γ⁻¹ μ, transpose_mul, Matrix.mul_assoc, f.2.1,
    Matrix.mul_neg], (rank_mul_eq_right_of_isUnit_det _ _ (det_transpose (artinGaloisDef_1108 ℂ γ) ▸ isUnit_det_of_right_inverse (matrix_linear_eq_lem_8980 γ).1)).trans f.2.2⟩
theorem forms (m : ∀ a, IsMatrixLinearEqPred634 D μ₀ a → IsMatrixLinearEqPred634 D μ₀ (a * artinGaloisDef_1108 ℝ γ)) (nm : ∀ s ∈ Λ, γ⁻¹ * s * γ ∈ Λ) {F} (u : F ∈ forms D μ₀ Λ) :
    F ∘ ac γ⁻¹ ∈ MixedShimura.forms D μ₀ Λ := by
  obtain ⟨k, σ, f, a, b⟩ := u
  have e : ∀ (g : CoreArithmeticNs1920 n ℂ) (B : MatrixLinearNs718 D μ₀), (artinGaloisDef_1108 ℂ γ)ᵀ * of (gᵀ * of B :) = (g * artinGaloisDef_1108 ℂ γ)ᵀ * of B := fun g B => by
    rw [transpose_mul, Matrix.mul_assoc]; rfl
  refine ⟨k, σ, fun χ B => f χ ((artinGaloisDef_1108 ℂ γ)ᵀ * of B :), fun χ c => ⟨?_, (a χ c).2⟩, fun μ B v => b _ _ (h.matrix_linear_exists_lem v)⟩
  have a := (a χ c).1
  refine ⟨a.holo.comp (fun B _ => AnalyticAt.analyticWithinAt (AnalyticAt.pi fun i => AnalyticAt.pi fun j => by
    simp only [mul_apply, of_apply]
    exact Finset.analyticAt_fun_sum _ fun l _ => analyticAt_const.mul (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) j).comp
      (ContinuousLinearMap.proj (φ := fun _ => Fin (matrixLinearDef_510 D μ₀) → ℂ) l)).analyticAt B :)))
    fun B ⟨μ, v⟩ => ⟨_, h.matrix_linear_exists_lem v⟩, fun μ B v g d => ?_, fun t c μ B v => ?_, fun s u μ B v => ?_, fun μ B v => ?_⟩
  · exact (congrArg (f χ · * _) (Matrix.mul_assoc _ (of B) g).symm).trans (a.wt _ _ (h.matrix_linear_exists_lem v) g d)
  · refine (congrArg (f χ) ((e _ B).trans ?_)).trans (a.inv _ (nm t c) _ _ (h.matrix_linear_exists_lem v))
    rw [← matrix_eq_lem_940, show t * γ = γ * (γ⁻¹ * t * γ) by group, matrix_eq_lem_940, transpose_mul, Matrix.mul_assoc]; rfl
  · refine (congrArg (f χ) ((e _ B).trans ?_)).trans (a.index s u _ _ (h.matrix_linear_exists_lem v))
    rw [← h.nu_2 u, transpose_mul, Matrix.mul_assoc]; rfl
  · exact (a.bdd μ B v).imp fun C c b t => by
      have := c _ (m b t)
      rwa [show (b * artinGaloisDef_1108 ℝ γ).map ofReal = b.map ofReal * (artinGaloisDef_1108 ℝ γ).map ofReal from Matrix.map_mul (f := ofRealHom), matrix_eq_lem_1366, ← e] at this
end LinearRecurrenceNs94
theorem sum_mem_lem_1086 {ι : Type} {k χ} (t : Finset ι) {f : ι → MatrixLinearNs718 D μ₀ → ℂ} (h : ∀ i ∈ t, IsForm D μ₀ Γ k χ (f i)) :
    IsForm D μ₀ Γ k χ fun B => ∑ i ∈ t, f i B :=
  ⟨Finset.analyticOn_fun_sum _ fun i m => (h i m).holo, fun μ B v g d => (Finset.sum_mul _ _ _).trans
    (Finset.sum_congr rfl fun i m => (h i m).wt μ B v g d), fun γ c μ B v => Finset.sum_congr rfl fun i m => (h i m).inv γ c μ B v,
    fun s u μ B v => (Finset.sum_congr rfl fun i m => (h i m).index s u μ B v).trans (Finset.mul_sum _ _ _).symm, fun μ B v => by
      choose! C c using fun i m => (h i m).bdd μ B v
      exact ⟨_, fun a b => norm_sum_le_of_le t fun i m => c i m a b⟩⟩
theorem matrix_linear_mem_lem_708 {F F'} (u : F ∈ forms D μ₀ Γ) (u' : F' ∈ forms D μ₀ Γ) : F * F' ∈ forms D μ₀ Γ := by
  classical
  obtain ⟨k, σ, f, a, b⟩ := u
  obtain ⟨k', σ', f', a', b'⟩ := u'
  refine ⟨k + k', (σ ×ˢ σ').image fun p => p.1 + p.2, fun χ B => ∑ p ∈ σ ×ˢ σ' with p.1 + p.2 = χ, f p.1 B * f' p.2 B,
    fun χ c => ⟨sum_mem_lem_1086 _ fun p m => ?_, fun χ' c' x v => ?_⟩, fun μ B v => ?_⟩
  · obtain ⟨t, rfl⟩ := Finset.mem_filter.1 m
    have g := (a _ (Finset.mem_product.1 t).1).1
    have g' := (a' _ (Finset.mem_product.1 t).2).1
    refine ⟨g.holo.mul g'.holo, fun μ B v q d => by rw [← g.wt μ B v q d, ← g'.wt μ B v q d]; ring,
      fun γ c μ B v => congrArg₂ _ (g.inv γ c μ B v) (g'.inv γ c μ B v), fun s u μ B v => ?_, fun μ B v => ?_⟩
    · rw [g.index s u μ B v, g'.index s u μ B v, show matrix_det_eq_lem_2 ℂ (p.1 + p.2) = matrix_det_eq_lem_2 ℂ p.1 + matrix_det_eq_lem_2 ℂ p.2 from funext fun _ => Rat.cast_add _ _]
      simp only [add_dotProduct, OptimalSubvarieties.complexAnalyticDef_42, mul_add, exp_add]; ring
    · obtain ⟨C, c⟩ := g.bdd μ B v
      obtain ⟨C', c'⟩ := g'.bdd μ B v
      exact ⟨_, fun q t => norm_mul_le_of_le (c q t) (c' q t)⟩
  · obtain ⟨p, m, rfl⟩ := Finset.mem_image.1 c
    obtain ⟨q, m', rfl⟩ := Finset.mem_image.1 c'
    rw [Finset.mem_product] at m m'
    rw [add_dotProduct, add_dotProduct, (a _ m.1).2 _ m'.1 x v, (a' _ m.2).2 _ m'.2 x v]
  · rw [Finset.sum_fiberwise_of_maps_to fun p m => Finset.mem_image_of_mem _ m, Finset.sum_product' _ _ fun x y => f x B * f' y B,
      ← Finset.sum_mul_sum, Pi.mul_apply, mul_eq_zero, mul_eq_zero, b μ B v, b' μ B v]

variable (D W) in
def IsComplexAnalyticMemPred2 : Prop := ∀ s ∈ OptimalSubvarieties.submoduleDef_192 ℂ (D.u : Set (IsPolynomialRingsEqPred490 n ℚ)), ∀ x ∈ W, (1 + ad D.L ℂ s) *ᵥ x ∈ W
theorem sum_eq_lem_4 (c : γ ∈ Γ) (μ) : Eqv D Γ μ (ac γ μ) := ⟨γ, c, 0, zero_mem _, by rw [sum_eq_zero_lem_176, add_zero, mul_one]; rfl⟩
theorem matrix_linear_subset_lem_6 (μ) : Eqv D Γ μ μ := by have := sum_eq_lem_4 (D := D) Γ.one_mem μ; rwa [core_arithmetic_eq_lem_3796] at this
theorem matrix_linear_subset_lem_86 : W ⊆ IsAbsExistsPred10 ac Γ W := fun x m => ⟨1, one_mem _, x, m, (core_arithmetic_eq_lem_3796 x).symm⟩
theorem matrix_linear_eq_lem_8342 (h : IsComplexAnalyticMemPred2 D W) : OptimalSubvarieties.IsAbsExistsPred14 (Eqv D Γ) W = IsAbsExistsPred10 ac Γ W := Set.ext fun _ =>
  ⟨fun ⟨x, m, γ, c, s, u, e⟩ => ⟨γ, c, _, h s u x m, e.trans (mulVec_mulVec _ _ _).symm⟩, fun ⟨_, c, x, m, e⟩ => ⟨x, m, e ▸ sum_eq_lem_4 c x⟩⟩
theorem matrix_eq_lem_84 (h : OptimalSubvarieties.IsAbsExistsPred14 (Eqv D Γ) W = W) : IsComplexAnalyticMemPred2 D W := fun s u x m =>
  h.le ⟨x, m, 1, one_mem _, s, u, by rw [show Matrix.map _ _ = _ from matrix_eq_lem_1670, one_mul]⟩
theorem matrix_linear_le_lem_1054 : IsAbsExistsPred10 (fun γ : Γ => ac γ.1) ⊤ W = IsAbsExistsPred10 ac Γ W := Set.ext fun _ =>
  ⟨fun ⟨γ, _, e⟩ => ⟨γ, γ.2, e⟩, fun ⟨γ, c, e⟩ => ⟨⟨γ, c⟩, trivial, e⟩⟩
theorem core_arithmetic_eq_lem_5028 (l : Λ ≤ Γ) : IsAbsExistsPred10 ac Γ (IsAbsExistsPred10 ac Λ W) = IsAbsExistsPred10 ac Γ W := Subset.antisymm (by
  rintro _ ⟨γ, c, _, ⟨δ, d, x, m, rfl⟩, rfl⟩
  exact ⟨γ * δ, mul_mem c (l d), x, m, (matrix_linear_eq_lem_6616 _ _ _).symm⟩) fun _ ⟨γ, c, x, m, e⟩ => ⟨γ, c, x, matrix_linear_subset_lem_86 m, e⟩
variable (D U) in
def CoreArithmeticNs1540 : Prop := (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) ∧ D.u ≤ U
theorem matrix_linear_exists_lem_714 (h : LinearRecurrenceNs94 D μ₀ γ) (u : CoreArithmeticNs1540 D U) : ∃ U', CoreArithmeticNs1540 D U' ∧ ac γ '' IsAbsExistsPred6 D μ₀ U = IsAbsExistsPred6 D μ₀ U' := by
  have e : OptimalSubvarieties.submoduleDef_192 ℂ (U.map (artinGaloisDef_1108 ℚ γ).mulVecLin : Set (IsPolynomialRingsEqPred490 n ℚ)) = (OptimalSubvarieties.submoduleDef_192 ℂ (U : Set (IsPolynomialRingsEqPred490 n ℚ))).map (artinGaloisDef_1108 ℂ γ).mulVecLin := by
    rw [OptimalSubvarieties.submoduleDef_192, OptimalSubvarieties.submoduleDef_192, Submodule.map_span, Submodule.map_coe, image_image, image_image]
    exact congrArg (fun f => Submodule.span ℂ (f '' _)) (funext fun x => (matrix_mem_lem_10 x).symm)
  refine ⟨U.map (artinGaloisDef_1108 ℚ γ).mulVecLin, ⟨?_, fun x m => ⟨x, u.2 m, funext fun i => Rat.cast_injective (α := ℂ) (congrFun
    ((matrix_mem_lem_10 x).symm.trans (h.polynomial_rings_exists_lem (submodule_mem_lem_122 (Submodule.subset_span ⟨x, m, rfl⟩)))) i)⟩⟩, Subset.antisymm ?_ fun μ m => ?_⟩
  · rintro _ ⟨x, a, rfl⟩ _ ⟨y, b, rfl⟩
    exact ⟨_, u.1 x a y b, (h.artinGaloisDef_8 ℚ).matrix_linear_le_of_matrix_lem_2 x y⟩
  · rintro _ ⟨x, m, rfl⟩
    exact ⟨h.convex_measure_mem_lem_12 m.1, e.ge ⟨x, m.2, rfl⟩⟩
  · obtain ⟨x, a, rfl⟩ := e.le m.2
    exact ⟨x, ⟨matrix_linear_eq_lem_13912 γ x ▸ h.mem' m.1, a⟩, rfl⟩
theorem card_le_of_mvpoly_poly_lem_20 : Countable (MatrixLinearNs1520 n) := Function.Surjective.countable
  (f := fun s : Finset (IsPolynomialRingsEqPred490 n ℚ) => Submodule.span ℚ (s : Set (IsPolynomialRingsEqPred490 n ℚ))) fun U => IsNoetherian.noetherian U
variable (aut : IsArtinGaloisExistsPred448) (mvpolyPolyIdealDef_138 : IsComplexAnalyticIffPred12) (p : μ₀ ∈ matrix_linear_nonempty_lem_12 D)
include aut p
theorem submodule_eq_lem_310 (u : CoreArithmeticNs1540 D U) : IsComplexAnalyticMemPred2 D (IsAbsExistsPred6 D μ₀ U) := fun s c x m => ⟨((aut _ D μ₀ p).2.1 x m.1).1 s (submodule_mem_lem_122 c), by
  rw [add_mulVec, one_mulVec]
  refine add_mem m.2 ((Submodule.span_le (p := Submodule.comap (toLin' (ad D.L ℂ s)) (OptimalSubvarieties.submoduleDef_192 ℂ (U : Set (IsPolynomialRingsEqPred490 n ℚ))))).2 ?_ m.2 :)
  rintro _ ⟨y, b, rfl⟩
  refine ((Submodule.span_le (p := Submodule.comap ((mulVecBilin ℂ ℂ).flip (matrix_det_eq_lem_2 ℂ y) ∘ₗ matrixDef_478 D.L ℂ)
    (OptimalSubvarieties.submoduleDef_192 ℂ (U : Set (IsPolynomialRingsEqPred490 n ℚ))))).2 ?_ c :)
  rintro _ ⟨z, d, rfl⟩
  exact Submodule.subset_span ⟨_, u.1 z (u.2 d) y b, (linear_recurrence_exists_lem_4 z y).symm⟩⟩
theorem matrix_linear_iff_lem_374 {S} : WittSubspaceNs904 D μ₀ Γ S ↔ ∃ U, CoreArithmeticNs1540 D U ∧ (IsAbsExistsPred6 D μ₀ U).Nonempty ∧ S = IsAbsExistsPred10 ac Γ (IsAbsExistsPred6 D μ₀ U) :=
  exists_congr fun _ => and_assoc.symm.trans (and_congr_right fun u => by rw [matrix_linear_eq_lem_8342 (submodule_eq_lem_310 aut p u)])
include mvpolyPolyIdealDef_138
theorem SchemesCurvesNs32 (a : SchemesCurvesGaloisNs D μ₀ Γ) (b : SchemesCurvesGaloisNs D μ₀ Λ) (l : Λ ≤ Γ) (nm : ∀ γ, LinearRecurrenceNs94 D μ₀ γ → ∀ s ∈ Λ, γ * s * γ⁻¹ ∈ Λ) :
    CombinatoricsGraphNs30 (fun γ : Γ => ac γ.1) (Λ.subgroupOf Γ) (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (forms D μ₀ Λ) (forms D μ₀ Γ) := by
  classical
  have cl := (mvpolyPolyIdealDef_138 _ D μ₀ p Λ b).1
  refine ⟨fun x u => ⟨core_arithmetic_eq_lem_3796 x, fun γ _ => ⟨LinearRecurrenceNs94.convex_measure_mem_lem_12 (a.1 _ γ.2) u, fun δ _ => matrix_linear_eq_lem_6616 _ _ x⟩⟩, ?_, linear_recurrence_iff_lem_94.2 ⟨empty_subset _, fun x u _ =>
    ((mvpolyPolyIdealDef_138 _ D μ₀ p Λ b).2 x u ∅ (empty_subset _) finite_empty fun ⟨_, m, _⟩ => m)⟩, fun Y Z y z =>
      linear_recurrence_iff_lem_94.2 ⟨union_subset (linear_recurrence_iff_lem_94.1 y).1 (linear_recurrence_iff_lem_94.1 z).1, fun x u n =>
        let ⟨_, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := (linear_recurrence_iff_lem_94.1 y).2 x u fun v => n (.inl v)
        let ⟨_, c1, c2, matrix_linear_eq_lem_12938⟩ := (linear_recurrence_iff_lem_94.1 z).2 x u fun v => n (.inr v)
        ⟨_, matrix_linear_mem_lem_708 mvpoly_poly_eq_lem_1986 c1, mul_ne_zero polynomial_rings_eq_lem_4406 c2, fun σ v => mul_eq_zero.2 (v.imp (polynomial_rings_eq_lem_3516 σ) (matrix_linear_eq_lem_12938 σ))⟩⟩, fun W h γ => ?_,
    fun W h s c x m => ((cl W).1 h).2.le ⟨x, m, sum_eq_lem_4 c x⟩, fun W => ?_⟩
  · obtain ⟨T, f, t⟩ := b.2
    have := f.to_subtype
    have : Finite (Γ ⧸ Λ.subgroupOf Γ) := .of_surjective (fun t : T => if h : ∃ g : Γ, t.1⁻¹ * g ∈ Λ then h.choose else (1 : Γ)) fun q => by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨r, m, e⟩ := t g (a.1 _ g.2)
      have h : ∃ g : Γ, r⁻¹ * g ∈ Λ := ⟨g, e⟩
      exact ⟨⟨r, m⟩, (dif_pos h).trans (QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (by
        simpa [mul_assoc] using mul_mem (inv_mem h.choose_spec) e)))⟩
    exact Subgroup.finiteIndex_of_finite_quotient
  · have g : LinearRecurrenceNs94 D μ₀ γ := a.1 _ γ.2
    obtain ⟨h1, h2⟩ := linear_recurrence_iff_lem_94.1 h
    refine linear_recurrence_iff_lem_94.2 ⟨forall_mem_image.2 fun x u => g.convex_measure_mem_lem_12 (h1 u), fun x u n => ?_⟩
    obtain ⟨f, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := h2 _ (g.mem' u) fun v => n ⟨_, v, matrix_linear_eq_lem_13912 γ.1⁻¹ x⟩
    exact ⟨_, g.forms (fun c d => ((aut _ D μ₀ p).1 _ _ d g).1) (nm _ (a.1 _ γ⁻¹.2)) mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, forall_mem_image.2 fun y v =>
      (congrArg f (matrix_linear_eq_lem_13912 _ y)).trans (polynomial_rings_eq_lem_3516 y v)⟩
  · rw [(mvpolyPolyIdealDef_138 _ D μ₀ p Γ a).1, cl, matrix_linear_le_lem_1054, and_assoc]
    refine and_congr_right fun _ => ⟨fun e => ?_, fun e => (matrix_linear_eq_lem_8342 (matrix_eq_lem_84 e.1)).trans e.2⟩
    have u := matrix_eq_lem_84 e
    rw [matrix_linear_eq_lem_8342 u] at e ⊢
    exact ⟨Subset.antisymm (matrix_linear_subset_lem_86.trans ((core_arithmetic_eq_lem_5028 l).trans e).le) matrix_linear_subset_lem_86, e⟩
theorem fin (n1 : MatrixLinearNs2372.F.WittSubspaceWeightNs10) (polynomial_rings_not_lem_24 : MatrixLinearNs2372.F.ArtinGaloisNs32) (artin_galois_le_lem_2710 : MatrixLinearNs2372.F.AbsStruct64) (sp : IsComplexAnalyticEqPred336) {Γ₀ N} (a₀ : SchemesCurvesGaloisNs D μ₀ Γ₀) (a : SchemesCurvesGaloisNs D μ₀ Γ)
    (n0 : MatrixLinearNs2372.F.ArtinGaloisStruct628 (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (forms D μ₀ Γ₀)) (matrixLinearDef_936 : CoreArithmeticNs192.PolynomialRingsNs1144.GeneralPosition (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (forms D μ₀ Γ₀))
    (o : MatrixLinearNs2372.F.IsAbsEqPred30 (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (forms D μ₀ Γ₀) (WittSubspaceNs904 D μ₀ Γ₀))
    (d : IsGreatest (MatrixLinearNs2372.F.chains_2 (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (forms D μ₀ Γ₀) (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀)) N) :
    OptimalSubvarieties.ZilberPinkHolds (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (forms D μ₀ Γ) (WittSubspaceNs904 D μ₀ Γ) (Eqv D Γ) N := by
  obtain ⟨Λ, l, b, nm⟩ := (aut _ D μ₀ p).2.2 Γ Γ₀ a a₀
  have c := SchemesCurvesNs32 aut mvpolyPolyIdealDef_138 p a₀ b (l.trans inf_le_right) nm
  have c' := SchemesCurvesNs32 aut mvpolyPolyIdealDef_138 p a b (l.trans inf_le_left) nm
  have no := c.polynomial_rings_prop_lem_686 n0.wf n0.bdd
  have mv : ∀ {G}, SchemesCurvesGaloisNs D μ₀ G → ∀ S, WittSubspaceNs904 D μ₀ Λ S → ∀ γ ∈ (⊤ : Subgroup G), WittSubspaceNs904 D μ₀ Λ (ac γ.1 '' S) := fun g S h γ _ => by
    obtain ⟨U, u, t, rfl⟩ := (matrix_linear_iff_lem_374 aut p).1 h
    obtain ⟨U', u', e⟩ := matrix_linear_exists_lem_714 (g.1 _ γ.2) u
    refine (matrix_linear_iff_lem_374 aut p).2 ⟨U', u', e ▸ t.image _, e ▸ Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨_, ⟨δ, v, x, m, rfl⟩, rfl⟩
      exact ⟨_, nm _ (g.1 _ γ.2) δ v, _, ⟨x, m, rfl⟩, by rw [matrix_linear_eq_lem_6616, matrix_linear_eq_lem_13912, matrix_linear_eq_lem_6616]⟩
    · rintro _ ⟨δ, v, _, ⟨x, m, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, nm _ (g.1 _ γ⁻¹.2) δ v, x, m, rfl⟩, by simp only [← matrix_linear_eq_lem_6616]; simp [mul_assoc]⟩
  have up : ∀ {G}, Λ ≤ G → ∀ S', WittSubspaceNs904 D μ₀ G S' ↔ ∃ S, WittSubspaceNs904 D μ₀ Λ S ∧ S' = IsAbsExistsPred10 (fun γ : G => ac γ.1) ⊤ S := fun l S' => by
    simp only [matrix_linear_iff_lem_374 aut p, matrix_linear_le_lem_1054]
    exact ⟨fun ⟨U, u, t, e⟩ => ⟨_, ⟨U, u, t, rfl⟩, e.trans (core_arithmetic_eq_lem_5028 l).symm⟩, fun ⟨_, ⟨U, u, t, e⟩, e'⟩ => ⟨U, u, t, by
      rw [e', e, core_arithmetic_eq_lem_5028 l]⟩⟩
  have := card_le_of_mvpoly_poly_lem_20 (n := n)
  have witt_subspace_eq_lem_2272 := CoreArithmeticNs192.PolynomialRingsNs1144.submodule_lt_lem (c.gen n1 no matrixLinearDef_936) ((countable_range fun U => OptimalSubvarieties.IsAbsExistsPred14 (Eqv D Λ) (IsAbsExistsPred6 D μ₀ U)).mono
      fun _ h => h.imp fun _ e => e.2.2.2.symm) (fun S => sp _ D μ₀ p Λ S b) fun x u => by
    let 𝒰 := {U | CoreArithmeticNs1540 D U ∧ x ∈ OptimalSubvarieties.submoduleDef_192 ℂ (U : Set (IsPolynomialRingsEqPred490 n ℚ))}
    have m : x ∈ IsAbsExistsPred6 D μ₀ (sInf 𝒰) := ⟨u, matrix_linear_mem_of_submodule_lem_112.2 fun φ => Submodule.mem_sInf.2 fun U h => matrix_linear_mem_of_submodule_lem_112.1 h.2 φ⟩
    refine ⟨_, ⟨(matrix_linear_iff_lem_374 aut p).2 ⟨sInf 𝒰, ⟨fun y v z w => Submodule.mem_sInf.2 fun U h => h.1.1 y (sInf_le h v) z (sInf_le h w),
      le_sInf fun U h => h.1.2⟩, ⟨x, m⟩, rfl⟩, matrix_linear_subset_lem_86 m⟩, fun S ⟨h, v⟩ => ?_⟩
    obtain ⟨U, a, -, rfl⟩ := (matrix_linear_iff_lem_374 aut p).1 h
    obtain ⟨γ, v, y, t, e⟩ := v
    rintro _ ⟨δ, v', z, t', rfl⟩
    obtain ⟨U', a', e'⟩ := matrix_linear_exists_lem_714 (b.1 _ v) a
    obtain ⟨z, w, rfl⟩ := e'.ge ⟨t'.1, Submodule.span_mono (image_mono (show sInf 𝒰 ≤ U' from sInf_le ⟨a', (e'.le ⟨y, t, e.symm⟩).2⟩)) t'.2⟩
    exact ⟨δ * γ, mul_mem v' v, z, w, (matrix_linear_eq_lem_6616 _ _ z).symm⟩
  obtain ⟨witt_subspace_eq_lem_336, -, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208, polynomial_rings_eq_lem_2634⟩ := artin_galois_le_lem_2710 _ _ (fun γ : Γ => ac γ.1) ⊤ _ _ _ _ (WittSubspaceNs904 D μ₀ Γ) no c'.act c'.polynomial_rings_eq_lem_4466 c'.cl (mv a)
    (up (l.trans inf_le_left)) witt_subspace_eq_lem_2272
  have op := polynomial_rings_eq_lem_2634 (c.opt n1 no (mv a₀) (up (l.trans inf_le_right)) witt_subspace_eq_lem_2272 o)
  have hl := fun W h => (((mvpolyPolyIdealDef_138 _ D μ₀ p Γ a).1 W).1 h).2
  have k : ∀ {x Y}, MatrixLinearNs2372.F.Closed2 (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (forms D μ₀ Γ) Y → x ∈ Y → OptimalSubvarieties.IsAbsExistsPred14 (Eqv D Γ) {x} ⊆ Y := fun c h q ⟨t, y, e⟩ =>
    (hl _ c).le ⟨t, y ▸ h, e⟩
  rw [CoreArithmeticNs192.PolynomialRingsNs1144.core_arithmetic_eq_lem_6090 c.cl n1 no c.act c.polynomial_rings_eq_lem_4466 (CoreArithmeticNs192.PolynomialRingsNs1144.core_arithmetic_subset_lem_18 c.act subset_rfl), ← matrix_linear_ne_zero_lem_334] at d
  refine ⟨⟨fun x u => ⟨linear_recurrence_iff_lem_94.2 ⟨k ⟨∅, empty_subset _, by simp⟩ u, fun y v z => ?_⟩, ⟨_, x, rfl, sum_eq_lem_4 (one_mem _) x⟩, fun Y Z y z h =>
    (h ⟨x, rfl, matrix_linear_subset_lem_6 x⟩).imp (k y) (k z)⟩, hl, core_arithmetic_exists_lem_1208.1, d, core_arithmetic_exists_lem_1208.2⟩, op, polynomial_rings_not_lem_24 _ _ _ _ witt_subspace_eq_lem_336 core_arithmetic_exists_lem_1208 op⟩
  obtain ⟨F, f1, f2, linear_recurrence_eq_lem_228⟩ := (mvpolyPolyIdealDef_138 _ D μ₀ p Γ a).2 y v {x} (singleton_subset_iff.2 u) (finite_singleton x) z
  exact ⟨F, f1, f2, fun t m => (k ⟨{F}, singleton_subset_iff.2 f1, rfl⟩ ⟨u, fun _ e => e ▸ linear_recurrence_eq_lem_228 x rfl⟩ m).2 F rfl⟩

end MixedShimura.AbelianHeightsNs16
