import Proofs.MatrixLinear.MatrixLinearNs2150Indicator

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura.MatrixLinearNs2150
open Matrix Complex PureShimura PureShimura.L MixedShimura.S CoreArithmeticNs3622
open MatrixLinearNs2372 (artinGaloisDef_1040 AbelianHeightsNs14 ArtinGaloisNs1088 PolynomialRingsNs660 matrixDef_792 matrixDef_106)
open OptimalSubvarieties (linearRecurrenceDef matrixLinearDef_962 MatrixLinearNs2262 MatrixLinearNs1734 IsMatrixLinearIffPred110 IsMatrixLinearIffPred122 IsMatrixLinearIffPred138 IsDetIffPred6 matrix_linear_eq_lem_9940 matrixMatrixDef_14)
variable {n g r k : ℕ} {D : SchemesCurvesNs262 n} {μ₀ μ x y s s' : IsPolynomialRingsEqPred490 n ℂ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r} (e : CoreArithmeticNs40 D μ₀ r B 𝔲)

section
variable {q d : ℕ} (ε : Fin r → Fin q)
def suppSumDef : (Fin q → IsPolynomialRingsEqPred490 n ℂ) →ₗ[ℂ] artinGaloisDef_1040 g → ℂ where
  toFun x i := ∑ j, matrix_linear_eq_lem_5424 e (x (ε j)) (matrix_linear_eq_lem_9940 g r (.inl i)) (matrix_linear_eq_lem_9940 g r (.inr (.inr j)))
  map_add' x y := by ext; simp [Finset.sum_add_distrib]
  map_smul' t x := by ext; simp [Finset.mul_sum]
theorem sum_eq_of_matrix_lem_158 {x : Fin q → IsPolynomialRingsEqPred490 n ℂ} {v : Fin q → MatrixLinearNs2262 g r ℂ} {S : Fin q → MatrixLinearNs1734 r ℂ}
    (h : ∀ t, matrix_linear_eq_lem_5424 e (x t) = linearRecurrenceDef 0 0 (v t) (S t)) {κ : Type} (A : Matrix κ (artinGaloisDef_1040 g) ℂ) (i : κ) :
    (A *ᵥ suppSumDef e ε x) i = ∑ j, (A * v (ε j)) i j := by
  simp only [suppSumDef, LinearMap.coe_mk, AddHom.coe_mk, h, matrix_linear_eq_zero_lem_1672, mulVec, dotProduct, mul_apply, Finset.mul_sum]
  exact Finset.sum_comm
theorem matrix_linear_mem_of_inj_lem (h : Function.Injective ε) : ∃ CoreArithmeticNs782 : IsPolynomialRingsEqPred490 g ℂ →ₗ[ℂ] Fin q → IsPolynomialRingsEqPred490 n ℂ, ∀ b, (∀ t, CoreArithmeticNs782 b t ∈ G D ℂ 1) ∧
    suppSumDef e ε (CoreArithmeticNs782 b) = fromRows (1 : ArtinGaloisNs1088 g) (0 : ArtinGaloisNs1088 g) *ᵥ b := by
  choose v core_arithmetic_eq_lem_15176 ev using fun i : Fin g => e.col.surjOn (Set.mem_univ (Pi.single (.inl i) 1))
  refine ⟨Fintype.linearCombination ℂ fun i => Function.extend ε (fun j => matrix_det_eq_lem_2 ℂ (v i j)) 0, fun b => ⟨fun t => ?_, ?_⟩⟩
  · rw [Fintype.linearCombination_apply, Finset.sum_apply]
    refine sum_mem fun i _ => Submodule.smul_mem _ _ ?_
    by_cases c : ∃ j, ε j = t
    · obtain ⟨j, rfl⟩ := c
      rw [h.extend_apply]; exact matrix_linear_mem_lem_1398 (Rat.castHom ℂ) (core_arithmetic_eq_lem_15176 i j)
    · rw [Function.extend_apply' _ _ _ c]; exact zero_mem _
  have : ∀ i, suppSumDef e ε (Function.extend ε (fun j => matrix_det_eq_lem_2 ℂ (v i j)) 0) = Pi.single (.inl i) 1 := fun i => funext fun k => by
    have := congrArg (Rat.cast : ℚ → ℂ) (congrFun (ev i) k)
    simp only [suppSumDef, LinearMap.coe_mk, AddHom.coe_mk, h.extend_apply, matrix_eq_lem_2662, mvpolyPolyMvpolyDef_106, map_apply]
    rw [← Rat.cast_sum, this, Pi.single_apply, Pi.single_apply]; split_ifs <;> simp
  rw [Fintype.linearCombination_apply, map_sum]
  ext (k | k) <;> simp [this, Pi.single_apply]
theorem matrix_linear_eq_lem_12378 (M : IsMatrixLinearIffPred110) : ∃ lam : ArtinGaloisNs1088 (g + r) →ₗ[ℂ] G D ℂ 2, ∀ T (s : G D ℂ 2), lam (Y e T s) = s := by
  let artin_galois_le_lem_2234 : ArtinGaloisNs1088 (g + r) →ₗ[ℂ] MatrixLinearNs1734 r ℂ :=
    { toFun X := X.submatrix (Fin.natAdd g) (Fin.natAdd g), map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have : ∀ s : G D ℂ 2, ∃ S, matrix_linear_eq_lem_5424 e s = linearRecurrenceDef 0 0 0 S ∧ ∀ T, artin_galois_le_lem_2234 (Y e T s) = S := fun s => (coreArithmeticDef_14 e M s.2).imp fun S h =>
    ⟨h, fun T => Matrix.ext fun i j => by rw [← matrix_linear_eq_lem_1122 S T, witt_subspace_eq_lem_2884, h]; rfl⟩
  obtain ⟨l, h⟩ := (artin_galois_le_lem_2234 ∘ₗ Y e 0 ∘ₗ (G D ℂ 2).subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun s z => by
    obtain ⟨S, a, b⟩ := this s
    exact Subtype.ext (matrix_linear_eq_zero_lem_1580 e (by rw [a, ← b 0, show artin_galois_le_lem_2234 (Y e 0 s) = 0 from z, matrix_linear_eq_zero_lem_224]) (matrix_linear_eq_zero_lem_890 e s.2)))
  refine ⟨l ∘ₗ artin_galois_le_lem_2234, fun T s => ?_⟩
  obtain ⟨S, -, b⟩ := this s
  rw [LinearMap.comp_apply, b, ← b 0]; exact LinearMap.congr_fun h s
abbrev ComplexAnalyticNs62 (D : SchemesCurvesNs262 n) (g q d : ℕ) := (Fin q → IsPolynomialRingsEqPred490 d ℂ) × IsPolynomialRingsEqPred490 g ℂ × (Fin q → G D ℂ 2)
def PolynomialRingsNs1822 (lam : ArtinGaloisNs1088 (g + r) →ₗ[ℂ] G D ℂ 2) (K : Matrix (Fin d) (Fin n) ℂ) (T : ArtinGaloisNs1088 (g + r)) : (Fin q → IsPolynomialRingsEqPred490 n ℂ) →ₗ[ℂ] ComplexAnalyticNs62 D g q d where
  toFun x := (computable_eq_lem_48 q K x, fun i => ∑ j, Y e T (x (ε j)) (Fin.castAdd r i) (Fin.natAdd g j), fun t => lam (Y e T (x t)))
  map_add' x y := by ext <;> simp [Finset.sum_add_distrib]
  map_smul' t x := by ext <;> simp [Finset.mul_sum]
def IsLogSqrtSumLePred (C₁ : Matrix (Fin n) (Fin d) ℂ) (CoreArithmeticNs782 : IsPolynomialRingsEqPred490 g ℂ →ₗ[ℂ] Fin q → IsPolynomialRingsEqPred490 n ℂ) : ComplexAnalyticNs62 D g q d →ₗ[ℂ] Fin q → IsPolynomialRingsEqPred490 n ℂ where
  toFun p t := C₁ *ᵥ p.1 t + (CoreArithmeticNs782 p.2.1 t + p.2.2 t)
  map_add' x y := by ext; simp [mulVec_add]; ring
  map_smul' t x := by ext; simp [mulVec_smul]; ring
variable (M : IsMatrixLinearIffPred110) {lam : ArtinGaloisNs1088 (g + r) →ₗ[ℂ] G D ℂ 2} (hl : ∀ T (s : G D ℂ 2), lam (Y e T s) = s)
include M hl
theorem matrix_linear_prop_of_matrix_lem_254 {CoreArithmeticNs782 : IsPolynomialRingsEqPred490 g ℂ →ₗ[ℂ] Fin q → IsPolynomialRingsEqPred490 n ℂ} (hm : ∀ b, (∀ t, CoreArithmeticNs782 b t ∈ G D ℂ 1) ∧
      suppSumDef e ε (CoreArithmeticNs782 b) = fromRows (1 : ArtinGaloisNs1088 g) (0 : ArtinGaloisNs1088 g) *ᵥ b) (K : Matrix (Fin d) (Fin B.D.n) ℂ) (C₁ : Matrix (Fin n) (Fin d) ℂ)
    (T : ArtinGaloisNs1088 (g + r)) {Γ : CoreArithmeticNs1920 n ℂ} {δ : CoreArithmeticNs1920 B.D.n ℂ} {γ : AbelianHeightsNs14 g ℂ} {b₀ : MatrixLinearNs2262 g r ℂ} (ha : mvpolyPolyMvpolyDef_106 ℂ e.α * Γ = δ * mvpolyPolyMvpolyDef_106 ℂ e.α)
    (hr : ∀ x v S, matrix_linear_eq_lem_5424 e x = linearRecurrenceDef 0 0 v S → matrix_linear_eq_lem_5424 e (Γ *ᵥ x) = linearRecurrenceDef 0 0 (γ * v) (S + matrixLinearDef_962 b₀ (γ * v))) :
    LinearMap.det (PolynomialRingsNs1822 e ε lam (K * mvpolyPolyMvpolyDef_106 ℂ e.α) T ∘ₗ computable_eq_lem_48 q Γ ∘ₗ IsLogSqrtSumLePred C₁ CoreArithmeticNs782) =
      (K * δ * (mvpolyPolyMvpolyDef_106 ℂ e.α * C₁)).det ^ q * (matrixDef_792 (OptimalSubvarieties.tau_2 T) * γ * fromRows (1 : ArtinGaloisNs1088 g) (0 : ArtinGaloisNs1088 g)).det := by
  rw [det_prod_exists_of_matrix_lem _ (computable_eq_lem_48 q (K * δ * (mvpolyPolyMvpolyDef_106 ℂ e.α * C₁))), matrix_det_eq_lem_154, det_prod_exists_of_matrix_lem _ (toLin' (matrixDef_792 (OptimalSubvarieties.tau_2 T) * γ * fromRows (1 : ArtinGaloisNs1088 g) (0 : ArtinGaloisNs1088 g))),
    LinearMap.det_toLin', (LinearMap.ext fun c => funext fun t => ?_ : LinearMap.snd ℂ (IsPolynomialRingsEqPred490 g ℂ) _ ∘ₗ _ = LinearMap.id),
    LinearMap.det_id, mul_one]
  · change lam (Y e T (Γ *ᵥ (C₁ *ᵥ 0 + (CoreArithmeticNs782 0 t + c t)))) = c t
    obtain ⟨S, h⟩ := coreArithmeticDef_14 e M (c t).2
    rw [mulVec_zero, map_zero, Pi.zero_apply, zero_add, zero_add, witt_subspace_eq_lem_2884, hr _ _ _ h, ← hl T (c t), witt_subspace_eq_lem_2884, h]
    simp [matrixLinearDef_962]
  · refine fun b c => funext fun i => ?_
    change ∑ j, Y e T (Γ *ᵥ (C₁ *ᵥ 0 + (CoreArithmeticNs782 b (ε j) + c (ε j)))) _ _ = (_ *ᵥ b) i
    choose v S core_arithmetic_eq_lem_15176 using fun t => sum_eq_lem_26 e M ((hm b).1 t)
    choose S' hS using fun t => coreArithmeticDef_14 e M (c t).2
    rw [← mulVec_mulVec, ← (hm b).2, sum_eq_of_matrix_lem_158 e ε core_arithmetic_eq_lem_15176]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mulVec_zero, zero_add, witt_subspace_eq_lem_2884, hr _ (v (ε j)) (S (ε j) + S' (ε j)) (by rw [map_add, core_arithmetic_eq_lem_15176, hS, matrix_linear_eq_lem_13358 _ _ _ _ M]; simp), matrix_linear_eq_lem_5152,
      Matrix.mul_assoc]
  · refine fun x y => funext fun t => ?_
    change (K * mvpolyPolyMvpolyDef_106 ℂ e.α) *ᵥ Γ *ᵥ (C₁ *ᵥ x t + (CoreArithmeticNs782 y.1 t + y.2 t)) = _ *ᵥ x t
    rw [mulVec_mulVec, Matrix.mul_assoc, ha]
    simp only [← mulVec_mulVec, mulVec_add, matrix_linear_eq_zero_lem_890 e ((hm _).1 _), matrix_linear_eq_zero_lem_890 e (y.2 t).2, mulVec_zero, add_zero]
theorem matrix_linear_iff_lem_202 (MatrixLinearNs2616 : IsDetIffPred6) (l1 : MatrixLinearNs2372.coefficientNorm) (hc : Lie.IsFinrankClosedConvexExistsPred) (artinGaloisDef_260 : IsArtinGaloisExistsPred448) (h₀ : μ₀ ∈ matrix_linear_nonempty_lem_12 D) (hs : ∀ t, (∃ j, ε j = t) ∨ IsEmpty (Fin r))
    {F : MatrixLinearNs718 D μ₀} (f : IsFrame D μ₀ μ F) {CoreArithmeticNs2796 : PureShimura.MatrixLinearNs718 B.D.L B.D.y₀} (f' : PureShimura.IsFrame B.D.L B.D.y₀ (e.σ μ).2 CoreArithmeticNs2796) (x : Fin q → IsPolynomialRingsEqPred490 n ℂ) :
    PolynomialRingsNs1822 e ε lam ((of CoreArithmeticNs2796)ᵀ * matrix_linear_mem_lem_2370 B.D.L ℂ * mvpolyPolyMvpolyDef_106 ℂ e.α) (e.σ μ).1 x = 0 ↔ computable_eq_lem_48 q (of F)ᵀ x = 0 := by
  have h := f.1
  have z0 : ∀ z : Fin q → IsPolynomialRingsEqPred490 n ℂ, PolynomialRingsNs1822 e ε lam ((of CoreArithmeticNs2796)ᵀ * matrix_linear_mem_lem_2370 B.D.L ℂ * mvpolyPolyMvpolyDef_106 ℂ e.α) (e.σ μ).1 (fun t => (ad D.L ℂ μ + 1) *ᵥ z t) = 0 :=
    fun z => by
      simp only [PolynomialRingsNs1822, LinearMap.coe_mk, AddHom.coe_mk, matrix_linear_eq_zero_lem_1250 e MatrixLinearNs2616 h, map_zero]
      exact Prod.mk_eq_zero.2 ⟨funext fun t => by rw [matrix_det_eq_lem_44, mulVec_mulVec, matrix_linear_eq_zero_lem_776 e h f', zero_mulVec]; rfl,
        Prod.mk_eq_zero.2 ⟨funext fun i => by simp, rfl⟩⟩
  refine ⟨fun N => funext fun t => (matrix_linear_iff_lem_736 (x := x t) artinGaloisDef_260 h₀ f).2 ?_, fun N => ?_⟩
  swap
  · choose z a using fun t => (matrix_linear_iff_lem_736 (x := x t) artinGaloisDef_260 h₀ f).1 (congrFun N t)
    exact (congrArg _ (funext a).symm).trans (z0 z)
  choose x' z a b using fun t => split e MatrixLinearNs2616 h (x t)
  rw [show x = x' + fun t => (ad D.L ℂ μ + 1) *ᵥ z t from funext b, map_add, z0, add_zero] at N
  suffices x' t = 0 from ⟨z t, by rw [b t, this, zero_add]⟩
  have p : ∀ t, x' t = PolynomialRingsNs244 D ℂ *ᵥ x' t + BinaryPolynomial D ℂ *ᵥ x' t := fun t => by
    conv_lhs => rw [← matrix_linear_exists_lem_22 (D := D) (x' t), tensorLiouvilleDef_20 e (a t) (matrix_linear_eq_zero_lem_1346 e h f' hc (a t) (congrFun (congrArg Prod.fst N) t)), zero_add]
  choose v S core_arithmetic_eq_lem_15176 using fun t => sum_eq_lem_26 e M (prod_eq_lem_6 (x' t))
  choose S' hS using fun t => coreArithmeticDef_14 e M (log_sum_prod_exists_lem (x' t))
  have hx : ∀ t, matrix_linear_eq_lem_5424 e (x' t) = linearRecurrenceDef 0 0 (v t) (S t + S' t) := fun t => by rw [p t, map_add, core_arithmetic_eq_lem_15176, hS, matrix_linear_eq_lem_13358 _ _ _ _ M]; simp
  have IsNormLePred22 : ∀ t, matrixMatrixDef_14 (MatrixLinearNs2372.artinGaloisDef_132 (OptimalSubvarieties.tau_2 (e.σ μ).1)) * v t = -I • v t := fun t => Matrix.ext fun i j => by
    have := core_arithmetic_mem_lem_848 e h (x' t)
    rw [(MatrixLinearNs2616 g r _ (matrix_linear_mem_lem_804 e h).1).2.2.1, a, map_neg, hx, ((M g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2 (matrix_linear_ne_zero_lem_456 e l1 h) abs_prod_exists_lem_2] at this
    replace this := congrFun (congrFun this (matrix_linear_eq_lem_9940 g r (.inl i))) (matrix_linear_eq_lem_9940 g r (.inr (.inr j)))
    rw [matrix_linear_eq_zero_lem_1672, Matrix.smul_apply, Matrix.neg_apply, matrix_linear_eq_zero_lem_1672] at this
    simp at this ⊢
    linear_combination this
  have c0 : suppSumDef e ε (fun t => PolynomialRingsNs244 D ℂ *ᵥ x' t) = 0 := by
    refine matrix_linear_eq_zero_lem_1406 (X := matrixMatrixDef_14 (MatrixLinearNs2372.artinGaloisDef_132 (OptimalSubvarieties.tau_2 (e.σ μ).1))) (T := OptimalSubvarieties.tau_2 (e.σ μ).1) ((((l1 g).1 _ (matrix_linear_mem_lem_804 e h).1.2).2.2.2.2 _).2 rfl)
      (funext fun i => ?_) (funext fun i => ?_)
    · rw [sum_eq_of_matrix_lem_158 e ε core_arithmetic_eq_lem_15176, ← one_mulVec (suppSumDef _ _ _), Pi.smul_apply, sum_eq_of_matrix_lem_158 e ε core_arithmetic_eq_lem_15176]
      simp [IsNormLePred22, Finset.mul_sum]
    · rw [sum_eq_of_matrix_lem_158 e ε core_arithmetic_eq_lem_15176]
      exact Eq.trans (Finset.sum_congr rfl fun j _ => by rw [witt_subspace_eq_lem_2884, hx, matrix_linear_eq_lem_5152]) (congrFun (congrArg (·.2.1) N) i)
  have p1 : PolynomialRingsNs244 D ℂ *ᵥ x' t = 0 := by
    obtain ⟨j, rfl⟩ | c := hs t
    · have o := e.col.injOn
      refine matrix_eq_zero_lem_294 fun φ => congrFun (@o (fun j => φ ∘ (PolynomialRingsNs244 D ℂ *ᵥ x' (ε j)))
        (fun j => by beta_reduce; rw [← matrix_linear_eq_lem_3710, matrix_linear_eq_zero_lem_1356]; exact prod_eq_lem_6 _) 0 (fun _ => zero_mem (G D ℚ 1)) (funext fun i => ?_)) j
      have := congrArg φ (congrFun c0 i)
      simp only [← matrix_eq_lem_2660, map_apply, ← map_sum]
      simpa [suppSumDef] using this
    · exact matrix_linear_eq_zero_lem_1580 e (by rw [core_arithmetic_eq_lem_15176, show v t = 0 from Matrix.ext fun _ j => isEmptyElim j,
                               show S t = 0 from  Matrix.ext fun _ j => isEmptyElim j, matrix_linear_eq_zero_lem_224]) (matrix_linear_eq_zero_lem_890 e (prod_eq_lem_6 _))
  exact congrArg Subtype.val ((hl _ ⟨x' t, by rw [p t, p1, zero_add]; exact log_sum_prod_exists_lem _⟩).symm.trans (congrFun (congrArg (·.2.2) N) t))
end
theorem matrixMatrixDef_106 {a b : Type} (A : Matrix a b ℤ) : mvpolyPolyMvpolyDef_106 ℂ (A.map Int.cast) = A.map Int.cast := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem matrix_linear_mem_lem_1160 (τ : ArtinGaloisNs1088 g) (v : MatrixLinearNs2262 g r ℝ) (s : ArtinGaloisNs1088 r) : OptimalSubvarieties.tau_2 (OptimalSubvarieties.IsConvexMeasureExistsPred2 τ v s) = τ := by ext; simp [OptimalSubvarieties.tau_2, OptimalSubvarieties.IsConvexMeasureExistsPred2]
theorem matrix_eq_lem_1512 {m : ℕ} (δ : matrixLinearDef_768 m) (y : IsPolynomialRingsEqPred490 m ℝ) : mvpoly_poly_eq_lem_10 (arithmeticAction δ y) = artinGaloisDef_1108 ℂ δ *ᵥ mvpoly_poly_eq_lem_10 y :=
  (matrix_linear_eq_of_matrix_lem_1158 _ _).trans (congrArg (· *ᵥ mvpoly_poly_eq_lem_10 y) (Matrix.ext fun _ _ => ofReal_intCast _))
theorem polynomial_rings_eq_lem_5700 (M2 : IsMatrixLinearIffPred122) (LinearRecurrenceNs110 : IsMatrixLinearIffPred138) (MatrixLinearNs2616 : IsDetIffPred6) (sqrtNormIntegralDef : MatrixLinearNs2372.ArtinGaloisNs94) {γ : matrixLinearDef_768 n} {β : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint (g + r)} {δ : matrixLinearDef_768 B.D.n} (tensorLiouvilleDef_126 : OptimalSubvarieties.MatrixLinearNs1276 β)
    (hδ : PureShimura.IsMatrixLinearEqPred634 B.D.L B.D.y₀ δ) (ha : e.α * artinGaloisDef_1108 ℚ γ = artinGaloisDef_1108 ℚ δ * e.α)
    (hr : ∀ x, e.ρ (artinGaloisDef_1108 ℚ γ *ᵥ x) * MatrixLinearNs2372.combinatoricsGraphDef_32 β.1 = MatrixLinearNs2372.combinatoricsGraphDef_32 β.1 * e.ρ x) (h : μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) :
    e.σ (artinGaloisDef_1108 ℂ γ *ᵥ μ) = matrix_linear_eq_lem_120 β δ (e.σ μ) ∧ mvpolyPolyMvpolyDef_106 ℂ e.α * artinGaloisDef_1108 ℂ γ = artinGaloisDef_1108 ℂ δ * mvpolyPolyMvpolyDef_106 ℂ e.α ∧ ∃ (γ₀ : AbelianHeightsNs14 g ℂ) (b₀ : MatrixLinearNs2262 g r ℂ),
      (∀ x v S, matrix_linear_eq_lem_5424 e x = linearRecurrenceDef 0 0 v S → matrix_linear_eq_lem_5424 e (artinGaloisDef_1108 ℂ γ *ᵥ x) = linearRecurrenceDef 0 0 (γ₀ * v) (S + matrixLinearDef_962 b₀ (γ₀ * v))) ∧
      (matrixDef_792 (OptimalSubvarieties.tau_2 (MatrixLinearNs2372.arithmeticAction β.1 (e.σ μ).1)) * γ₀ * fromRows (1 : ArtinGaloisNs1088 g) (0 : ArtinGaloisNs1088 g)).det * (MatrixLinearNs2372.den β.1 (e.σ μ).1).det = 1 := by
  replace ha : mvpolyPolyMvpolyDef_106 ℂ e.α * artinGaloisDef_1108 ℂ γ = artinGaloisDef_1108 ℂ δ * mvpolyPolyMvpolyDef_106 ℂ e.α := by rw [artinGaloisDef_1108, artinGaloisDef_1108, ← matrixMatrixDef_106, ← matrixMatrixDef_106 δ.1, ← matrix_eq_lem_2100, ← matrix_eq_lem_2100]; exact congrArg _ ha
  replace hr : ∀ x, matrix_linear_eq_lem_5424 e (artinGaloisDef_1108 ℂ γ *ᵥ x) * β.1.map Int.cast = β.1.map Int.cast * matrix_linear_eq_lem_5424 e x := fun x => matrix_eq_zero_lem_182 fun φ => by
    rw [artinGaloisDef_1108, ← matrixMatrixDef_106, ← matrixMatrixDef_106 β.1, matrix_eq_lem_1770, matrix_eq_lem_744, matrix_eq_lem_2660, matrix_eq_lem_2660, matrix_linear_eq_zero_lem_1356]; exact hr _
  obtain ⟨IsMatrixLinearLePred76, my, -, artinGaloisDef_1138⟩ := matrix_linear_mem_lem_804 e h
  obtain ⟨polynomialRingsDef_1072, γ₀, -, -, pu, -⟩ := (M2 g r).2.2.1 β tensorLiouvilleDef_126
  have u := SymplecticGroup.symplectic_det (matrix_linear_mem_lem_2690 β)
  obtain ⟨m1, log_sum_prod_exists_lem, -⟩ := (MatrixLinearNs2616 g r _ IsMatrixLinearLePred76).2.2.2 _ polynomialRingsDef_1072
  rw [← (sqrtNormIntegralDef _).1] at m1 log_sum_prod_exists_lem
  refine ⟨((e.pt _ (matrix_linear_eq_lem_120 β δ (e.σ μ))).2 ⟨⟨m1, hδ.2.subset ⟨_, my, rfl⟩⟩, ?_, log_sum_prod_exists_lem.trans ?_⟩).2.symm, ha, ?_⟩
  · change mvpoly_poly_eq_lem_10 (arithmeticAction δ _) = I • mvpolyPolyMvpolyDef_106 ℂ e.α *ᵥ _
    rw [matrix_eq_lem_1512, ((e.pt μ _).1 ⟨h, rfl⟩).2.1, mulVec_smul, mulVec_mulVec, mulVec_mulVec, ha]; rfl
  · rw [show OptimalSubvarieties.toC (MatrixLinearNs2372.combinatoricsGraphDef_32 β.1) = _ from matrixMatrixDef_106 β.1, artinGaloisDef_1138, mul_smul_comm, ← hr, smul_mul_assoc, mul_nonsing_inv_cancel_right _ _ u]; rfl
  obtain ⟨γ', s', b, c, -, eg⟩ := (((M2 g r).1 ℂ).1 _).1 ⟨matrix_linear_mem_lem_2690 β, fun j => funext fun i => by
    have := congrFun (tensorLiouvilleDef_126 j) i
    simp [OptimalSubvarieties.low, Pi.single_apply] at this ⊢
    rw [this]; split_ifs <;> simp⟩
  obtain ⟨p1, -, p2⟩ := ((M2 g r).1 ℂ).2.2 γ' s' b c
  obtain ⟨h_step_hyp_58834, sq, sumProdDef_16, matrix_linear_prop_of_prime_lem_26, IsMatrixSumEqPred2, eq⟩ := (((M2 g r).1 ℚ).1 _).1 polynomialRingsDef_1072
  obtain rfl : MatrixLinearNs2372.combinatoricsGraphDef_32 γ₀.1 = h_step_hyp_58834 := by rw [← (((M2 g r).1 ℚ).2.2 h_step_hyp_58834 sq sumProdDef_16 matrix_linear_prop_of_prime_lem_26).1, ← eq, pu]; rfl
  obtain rfl : γ₀.1.map Int.cast = γ' := by rw [← p1, ← eg, pu]; rfl
  have ta : OptimalSubvarieties.tau_2 (MatrixLinearNs2372.arithmeticAction β.1 (e.σ μ).1) = MatrixLinearNs2372.arithmeticAction γ₀.1 (OptimalSubvarieties.tau_2 (e.σ μ).1) := by
    conv_lhs => rw [(sqrtNormIntegralDef _).1, eq, ← ((LinearRecurrenceNs110 g r).1 _ IsMatrixLinearLePred76).1,
      ((LinearRecurrenceNs110 g r).2.1 (OptimalSubvarieties.tau_2 _) IsMatrixLinearLePred76.2 _ _ ((LinearRecurrenceNs110 g r).1 _ IsMatrixLinearLePred76).2.1).2.2.2.2 _ sq sumProdDef_16 matrix_linear_prop_of_prime_lem_26 IsMatrixSumEqPred2, matrix_linear_mem_lem_1160, ← (sqrtNormIntegralDef _).1]
  refine ⟨γ₀.1.map Int.cast, b, fun x v S k => ((isUnit_iff_isUnit_det _).2 u).mul_right_cancel ?_, ?_⟩
  · rw [hr, k, eg, p2 0 0 v S abs_prod_exists_lem_2]; simp [matrixLinearDef_962]
  · rw [(LinearRecurrenceNs110 g r).2.2.1 β tensorLiouvilleDef_126, ← pu, ta]
    exact det_eq_lem_232 γ₀ (((sqrtNormIntegralDef g).2.1 γ₀).2 _ IsMatrixLinearLePred76.2).1 IsMatrixLinearLePred76.2.1 (ta ▸ m1.2.1)
def polynomial_rings_eq_lem_1228 {a b : Type} (s : MvPolynomial (a × b) ℂ) (F : Matrix a b ℂ) : ℂ := s.eval fun p => F p.1 p.2
theorem polynomial_rings_prop_of_submodule_sum_lem (MatrixLinearNs328 : IsMatrixLinearIffPred110) (M2 : IsMatrixLinearIffPred122) (LinearRecurrenceNs110 : IsMatrixLinearIffPred138) (MatrixLinearNs2616 : IsDetIffPred6) (l1 : MatrixLinearNs2372.coefficientNorm) (sqrtNormIntegralDef : MatrixLinearNs2372.ArtinGaloisNs94) (hc : Lie.IsFinrankClosedConvexExistsPred) (matrix_linear_prop_lem_1014 : AbelianHeightsNs16.IsMatrixLinearExistsPred404) (artinGaloisDef_260 : IsArtinGaloisExistsPred448)
    (h₀ : μ₀ ∈ matrix_linear_nonempty_lem_12 D) : ∃ (q : ℕ) (s : MvPolynomial (Fin n × Fin (matrixLinearDef_510 D μ₀)) ℂ), 0 < q ∧
      (∀ (F : Matrix (Fin n) _ ℂ) (u : CoreArithmeticNs1920 (matrixLinearDef_510 D μ₀) ℂ), polynomial_rings_eq_lem_1228 s (F * u) = u.det ^ q * polynomial_rings_eq_lem_1228 s F) ∧ ∀ μ F, IsFrame D μ₀ μ F → polynomial_rings_eq_lem_1228 s (of F) ≠ 0 ∧
        ∀ (γ : matrixLinearDef_768 n) (β : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint (g + r)) (δ : matrixLinearDef_768 B.D.n), OptimalSubvarieties.MatrixLinearNs1276 β → PureShimura.IsMatrixLinearEqPred634 B.D.L B.D.y₀ δ → e.α * artinGaloisDef_1108 ℚ γ = artinGaloisDef_1108 ℚ δ * e.α →
          (∀ x, e.ρ (artinGaloisDef_1108 ℚ γ *ᵥ x) * MatrixLinearNs2372.combinatoricsGraphDef_32 β.1 = MatrixLinearNs2372.combinatoricsGraphDef_32 β.1 * e.ρ x) → ∀ μ' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, μ = artinGaloisDef_1108 ℂ γ *ᵥ μ' →
            e.σ μ = matrix_linear_eq_lem_120 β δ (e.σ μ') ∧ polynomial_rings_eq_lem_1228 s ((artinGaloisDef_1108 ℂ γ)ᵀ * of F) * (MatrixLinearNs2372.den β.1 (e.σ μ').1).det *
              B.D.detDef_26 (artinGaloisDef_1108 ℂ δ) (e.σ μ').2 ^ q = polynomial_rings_eq_lem_1228 s (of F) := by
  obtain ⟨q, ε, q0, hε, hs⟩ : ∃ (q : ℕ) (ε : Fin r → Fin q), 0 < q ∧ Function.Injective ε ∧ ∀ t, (∃ j, ε j = t) ∨ IsEmpty (Fin r) := by
    cases r with
    | zero => exact ⟨1, isEmptyElim, one_pos, fun j => isEmptyElim j, fun _ => .inr inferInstance⟩
    | succ r => exact ⟨_, id, r.succ_pos, fun _ _ => id, fun t => .inl ⟨t, rfl⟩⟩
  obtain ⟨B₀, _, d, _, -, -, ⟨C, hC⟩, fr⟩ := matrix_linear_prop_lem_1014 B.D
  replace hC : ∀ F : Matrix _ _ ℂ, d F = (C * F).det := hC
  obtain ⟨β, hβ⟩ := matrix_card_eq_zero_lem_2 e
  obtain ⟨CoreArithmeticNs782, hm⟩ := matrix_linear_mem_of_inj_lem e ε hε
  obtain ⟨lam, hl⟩ := matrix_linear_eq_lem_12378 e MatrixLinearNs328
  have top : ∀ (F : Matrix (Fin B.D.n) (Fin (PureShimura.matrixLinearDef_510 B.D.L B.D.y₀)) ℂ) (δ δ' : CoreArithmeticNs1920 B.D.n ℂ), δᵀ * matrix_linear_mem_lem_2370 B.D.L ℂ * δ = matrix_linear_mem_lem_2370 B.D.L ℂ → δ * δ' = 1 →
      (Fᵀ * matrix_linear_mem_lem_2370 B.D.L ℂ * δ * (mvpolyPolyMvpolyDef_106 ℂ e.α * (β * ((matrix_linear_mem_lem_2370 B.D.L ℂ)⁻¹ * Cᵀ)))).det = (C * (δ' * F)).det := fun F δ δ' a b => by
    have : matrix_linear_mem_lem_2370 B.D.L ℂ * δ = δ'ᵀ * matrix_linear_mem_lem_2370 B.D.L ℂ := by
      conv_rhs => rw [← a, ← mul_assoc, ← mul_assoc, ← transpose_mul, b, transpose_one, one_mul]
    rw [← Matrix.mul_assoc (mvpolyPolyMvpolyDef_106 ℂ e.α), hβ, Matrix.one_mul, Matrix.mul_assoc Fᵀ, this, ← Matrix.mul_assoc Fᵀ, Matrix.mul_assoc,
      mul_nonsing_inv_cancel_left _ _ (det_ne_zero_lem_14 B.D.mem).isUnit, ← transpose_mul, ← transpose_mul, det_transpose]
  have d1 : ∀ y ∈ B.D.X, (C * AbelianHeightsNs16.matrix_norm_sum_eq_lem B.D B₀ y).det = 1 := fun y m => by
    obtain ⟨-, u, a, b, c⟩ := (fr y m).2.2.2.2.2 _ (fr y m).1
    replace b : AbelianHeightsNs16.matrix_norm_sum_eq_lem B.D B₀ y = AbelianHeightsNs16.matrix_norm_sum_eq_lem B.D B₀ y * u := b
    rw [hC] at c
    have := c
    rw [congrArg (C * ·) b, ← Matrix.mul_assoc, det_mul] at this
    exact mul_right_cancel₀ a (this.trans (one_mul _).symm)
  have d0 : ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, LinearMap.det (PolynomialRingsNs1822 e ε lam ((AbelianHeightsNs16.matrix_norm_sum_eq_lem B.D B₀ (e.σ μ).2)ᵀ * matrix_linear_mem_lem_2370 B.D.L ℂ * mvpolyPolyMvpolyDef_106 ℂ e.α) (e.σ μ).1 ∘ₗ
      IsLogSqrtSumLePred (β * ((matrix_linear_mem_lem_2370 B.D.L ℂ)⁻¹ * Cᵀ)) CoreArithmeticNs782) = 1 := fun μ h => by
    rw [← LinearMap.id_comp (IsLogSqrtSumLePred _ _), show LinearMap.id = computable_eq_lem_48 q (1 : CoreArithmeticNs1920 n ℂ) from
      LinearMap.ext fun _ => funext fun _ => (one_mulVec _).symm, matrix_linear_prop_of_matrix_lem_254 e ε MatrixLinearNs328 hl hm _ _ _ (δ := 1) (γ := 1) (b₀ := 0) (by simp)
      (fun x v S k => by simp [k, matrixLinearDef_962]), top _ 1 1 (by simp) (one_mul _), Matrix.one_mul, d1 _ (matrix_linear_mem_lem_804 e h).2.1, matrixDef_792]
    simp [fromCols_mul_fromRows]
  have A := fun μ F (f : IsFrame D μ₀ μ F) => det_eq_of_surj_lem (computable_eq_lem_48 q (of F)ᵀ) _ _ (fun p =>
    (artin_galois_eq_zero_lem_558 (((rank_transpose _).trans f.2.2).trans (Fintype.card_fin _).symm)).elim fun R a =>
      ⟨computable_eq_lem_48 q R p, funext fun t => by rw [matrix_det_eq_lem_44, matrix_det_eq_lem_44, mulVec_mulVec, a, one_mulVec]⟩)
    (matrix_linear_iff_lem_202 e ε MatrixLinearNs328 hl MatrixLinearNs2616 l1 hc artinGaloisDef_260 h₀ hs f (fr _ (matrix_linear_mem_lem_804 e f.1).2.1).1) ((d0 μ f.1).trans_ne one_ne_zero)
  by_cases ex : Nonempty ((Fin q → IsPolynomialRingsEqPred490 (matrixLinearDef_510 D μ₀) ℂ) ≃ₗ[ℂ] ComplexAnalyticNs62 D g q (PureShimura.matrixLinearDef_510 B.D.L B.D.y₀))
  swap
  · exact ⟨q, 0, q0, fun _ _ => by simp [polynomial_rings_eq_lem_1228], fun μ F f => (ex (A μ F f).1).elim⟩
  obtain ⟨κ⟩ := ex
  obtain ⟨s, ev⟩ := matrix_linear_eq_of_mvpoly_poly_lem_274 (κ := Fin n × Fin (matrixLinearDef_510 D μ₀))
    { toFun c := computable_eq_lem_48 q (of fun i j => c (i, j))ᵀ ∘ₗ IsLogSqrtSumLePred (β * ((matrix_linear_mem_lem_2370 B.D.L ℂ)⁻¹ * Cᵀ)) CoreArithmeticNs782 ∘ₗ κ.toLinearMap
      map_add' a b := LinearMap.ext fun _ => funext fun _ => add_mulVec (of fun i j => a (i, j))ᵀ (of fun i j => b (i, j))ᵀ _
      map_smul' t a := LinearMap.ext fun _ => funext fun _ => smul_mulVec t (of fun i j => a (i, j))ᵀ _ }
  replace ev : ∀ F, polynomial_rings_eq_lem_1228 s F = LinearMap.det (computable_eq_lem_48 q Fᵀ ∘ₗ IsLogSqrtSumLePred (β * ((matrix_linear_mem_lem_2370 B.D.L ℂ)⁻¹ * Cᵀ)) CoreArithmeticNs782 ∘ₗ κ.toLinearMap) := fun _ => ev _
  refine ⟨q, s, q0, fun F u => by
    rw [ev, ev, transpose_mul, matrix_linear_eq_lem_13306, LinearMap.comp_assoc, LinearMap.det_comp, matrix_det_eq_lem_154, det_transpose], fun μ F f => ?_⟩
  obtain ⟨c, k⟩ := (A μ F f).2 κ
  have h1 : 1 = c * polynomial_rings_eq_lem_1228 s (of F) := ((d0 μ f.1).symm.trans (k LinearMap.id)).trans (by rw [ev]; rfl)
  refine ⟨fun z => by simp [z] at h1, ?_⟩
  rintro γ β' δ tensorLiouvilleDef_126 hδ ha hr μ' h' rfl
  obtain ⟨mvpolyPolyDef_182, ha, γ₀, b₀, hr, h4⟩ := polynomial_rings_eq_lem_5700 e M2 LinearRecurrenceNs110 MatrixLinearNs2616 sqrtNormIntegralDef tensorLiouvilleDef_126 hδ ha hr h'
  have h2 := (matrix_linear_prop_of_matrix_lem_254 e ε MatrixLinearNs328 hl hm _ _ _ ha hr).symm.trans (k (computable_eq_lem_48 q (artinGaloisDef_1108 ℂ γ)))
  rw [← LinearMap.comp_assoc, ← matrix_linear_eq_lem_13306, ← transpose_transpose (artinGaloisDef_1108 ℂ γ), ← transpose_mul, ← ev, transpose_transpose,
    top _ _ _ (det_ne_zero_lem_166 hδ) (matrix_linear_eq_lem_8980 δ).1, mvpolyPolyDef_182] at h2
  have my := (matrix_linear_mem_lem_804 e h').2.1
  have h_measurable_hyp : arithmeticAction δ (e.σ μ').2 ∈ B.D.X := hδ.2.subset ⟨_, my, rfl⟩
  obtain ⟨-, u, -, b, du⟩ := (fr _ h_measurable_hyp).2.2.2.2.2 (artinGaloisDef_1108 ℂ δ * AbelianHeightsNs16.matrix_norm_sum_eq_lem B.D B₀ (e.σ μ').2 :) ⟨h_measurable_hyp, by
    change (ad B.D.L ℝ (arithmeticAction δ (e.σ μ').2)).map ofReal * (artinGaloisDef_1108 ℂ δ * AbelianHeightsNs16.matrix_norm_sum_eq_lem B.D B₀ (e.σ μ').2) = I • (artinGaloisDef_1108 ℂ δ * AbelianHeightsNs16.matrix_norm_sum_eq_lem B.D B₀ (e.σ μ').2)
    rw [← matrix_eq_lem_400, matrix_eq_lem_1512, ← Matrix.mul_assoc, ← matrix_linear_eq_lem_11240 hδ, Matrix.mul_assoc, matrix_eq_lem_400, ← Matrix.mul_smul]
    exact congrArg _ (fr _ my).1.2.1,
    (rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_of_right_inverse (matrix_linear_eq_lem_8980 δ).1)).trans (fr _ my).1.2.2⟩
  replace b : artinGaloisDef_1108 ℂ δ * AbelianHeightsNs16.matrix_norm_sum_eq_lem B.D B₀ (e.σ μ').2 = AbelianHeightsNs16.matrix_norm_sum_eq_lem B.D B₀ (arithmeticAction δ (e.σ μ').2) * u := b
  have h3 : (C * (artinGaloisDef_1108 ℂ δ⁻¹ * AbelianHeightsNs16.matrix_norm_sum_eq_lem B.D B₀ (arithmeticAction δ (e.σ μ').2))).det * B.D.detDef_26 (artinGaloisDef_1108 ℂ δ) (e.σ μ').2 = 1 := by
    rw [← (fr _ my).2.2.2.2.1, du, ← det_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← b, ← Matrix.mul_assoc (artinGaloisDef_1108 ℂ δ⁻¹), (matrix_linear_eq_lem_8980 δ).2,
      Matrix.one_mul, d1 _ my]
  have fin : ∀ s s' c X j m t : ℂ, 1 = c * s → X ^ q * m = c * s' → X * j = 1 → m * t = 1 → s' * t * j ^ q = s :=
    fun s s' c X j m t h1 h2 h3 h4 => by
      have : X ^ q * j ^ q = 1 := by rw [← mul_pow, h3, one_pow]
      linear_combination s' * t * j ^ q * h1 - s * t * j ^ q * h2 + s * m * t * this + s * h4
  exact ⟨mvpolyPolyDef_182, fin _ _ _ _ _ _ _ h1 h2 h3 h4⟩
end MixedShimura.MatrixLinearNs2150
