import Proofs.ArtinGalois.CoreArithmeticNs3718PolynomialRingsNs852
import Proofs.MatrixLinear.CoreArithmeticNs2366MatrixLinearMem
import Proofs.PolynomialRings.ArtinGaloisNs188PolynomialRingsEqPart2

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.CoreArithmeticNs3718.MatrixLinearNs1612
open PureShimura PureShimuraBounds.K MvPolynomial PureShimura.CombinatoricsGraphNs1064.P PureShimura.PolynomialRingsNs1568.K Function PolynomialRingsNs2102 PolynomialRingsNs2102.ArtinGaloisNs188
open PolynomialRingsNs2102.CoreArithmeticNs2366 (matrix_linear_mem_lem_518 matrix_linear_eq_lem_7006)
open TensorLiouvilleNs194 (ArtinGaloisNs2926)
open AbelianHeightsNs16 (CoreArithmeticNs1810)
open CombinatoricsGraphNs1064 (IsAbsPropPred2 idealIdealDef IsDiffAbsExistsPred IsTensorLiouvilleIffPred8)
open ComplexAnalyticNs6.WittSubspaceNs1056 (combinatorics_graph_le_lem_676)
variable {D : PolynomialRingsNs280} {M w N m b : ℕ} {Γ : Subgroup (matrixLinearDef_768 D.n)} {u : IsPolynomialRingsEqPred490 D.n ℝ → Fin N → Fin m → ℂ} {o : Fin N}

theorem sum_exists_lem_188 (h : ConvexMeasureNs1758 D M w u Γ o) (i) : (u · o i) ∈ D.IsNormAbsExistsPred8 ∧ CoreArithmeticNs1810 D Γ w (u · o i) :=
  ⟨h.1.1 o i, fun γ g y hy => congrFun ((h.2.2.2.1 γ (h.2.2.1 g)).1 g y hy) i⟩
theorem core_arithmetic_eq_lem_10184 {η η' : IsPolynomialRingsEqPred490 D.n ℝ → Fin m → ℂ} (h : PolynomialRingsNs1402.MatrixLinearNs1928 D η ∧ (∀ i, (η · i) ∈ D.IsNormAbsExistsPred8 ∧ CoreArithmeticNs1810 D Γ w (η · i)) ∧
    ∀ φ, φ ∈ D.IsNormAbsExistsPred8 ∧ CoreArithmeticNs1810 D Γ w φ → ∃ c : Fin m → ℂ, ∀ y ∈ D.X, φ y = ∑ i, c i * η y i) (l : PolynomialRingsNs1402.MatrixLinearNs1928 D η')
    (f : ∀ i, (η' · i) ∈ D.IsNormAbsExistsPred8 ∧ CoreArithmeticNs1810 D Γ w (η' · i)) : PolynomialRingsNs852 D Γ w η' := by
  have k (φ) (p : φ ∈ D.IsNormAbsExistsPred8 ∧ CoreArithmeticNs1810 D Γ w φ) : (fun y : D.X => φ y) ∈ Submodule.span ℂ (Set.range fun i (y : D.X) => η y i) :=
    (Submodule.mem_span_range_iff_exists_fun ℂ).2 ((h.2.2 φ p).imp fun c e => funext fun y => by simp [e y y.2])
  haveI := FiniteDimensional.span_of_finite ℂ (Set.finite_range fun i (y : D.X) => η y i)
  have e := Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => k _ (f i)))
    ((finrank_span_eq_card h.1).trans (finrank_span_eq_card l).symm).le
  refine ⟨l, f, fun φ p q => ((Submodule.mem_span_range_iff_exists_fun ℂ).1 (e.ge (k φ ⟨p, q⟩))).imp fun c e y hy => ?_⟩
  exact (congrFun e ⟨y, hy⟩).symm.trans (by simp [dotProduct])
theorem submodule_mem_lem_60 {A : Type} (Y : Set A) (S : (A → ℂ) → Prop) (d : ℕ)
    (h : ∀ n (f : A → Fin n → ℂ), (∀ i, S (f · i)) → (LinearIndependent ℂ fun i (y : Y) => f y i) → n ≤ d) :
    ∃ m ≤ d, ∃ f : A → Fin m → ℂ, (∀ i, S (f · i)) ∧ (LinearIndependent ℂ fun i (y : Y) => f y i) ∧
      ∀ φ, S φ → ∃ c : Fin m → ℂ, ∀ y ∈ Y, φ y = ∑ i, c i * f y i := by
  classical
  let T : ℕ → Prop := fun n => ∃ f : A → Fin n → ℂ, (∀ i, S (f · i)) ∧ LinearIndependent ℂ fun i (y : Y) => f y i
  obtain ⟨f, a, b⟩ : T (Nat.findGreatest T d) := Nat.findGreatest_spec d.zero_le ⟨fun _ => Fin.elim0, fun i => i.elim0, linearIndependent_empty_type⟩
  refine ⟨_, Nat.findGreatest_le d, f, a, b, fun φ p => ?_⟩
  have m : (fun y : Y => φ y) ∈ Submodule.span ℂ (Set.range fun i (y : Y) => f y i) := by
    by_contra n
    have t : T (Nat.findGreatest T d + 1) := ⟨fun y => Fin.cons (φ y) (f y), fun i => Fin.cases p a i, by
      convert linearIndependent_finCons.2 ⟨b, n⟩ using 1
      funext i
      refine Fin.cases rfl (fun _ => rfl) i⟩
    obtain ⟨f', a', b'⟩ := id t
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (h _ f' a' b') t
  obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 m
  exact ⟨c, fun y hy => (congrFun e ⟨y, hy⟩).symm.trans (by simp)⟩

theorem abs_mem_lem_350 (cn : IsDiffAbsExistsPred) (polynomialRingsDef_692 : IsTensorLiouvilleIffPred8) (lv : F.CanonicalHeights) : IsArtinGaloisExistsPred316 := fun D M w d Γ le _ primeDef_258 dim sep => by
  have artinGaloisDef_260 : ∀ g : D.core_arithmetic_eq_of_matrix_lem_476 M, IsMatrixLinearEqPred634 D.L D.y₀ g.1 := fun g => (((lv D M).1 g.1).1 g.2).1
  obtain ⟨m, finrankDef_12, f, a, li, b⟩ := submodule_mem_lem_60 D.X (fun φ => φ ∈ D.IsNormAbsExistsPred8 ∧ CoreArithmeticNs1810 D Γ w φ) d fun n f a b => dim n f (fun i =>
    let ⟨⟨p, B, c, q⟩, l⟩ := a i
    ⟨⟨p, B, c, fun y hy => q y hy.1⟩, fun γ hγ _ y hy => l γ hγ y hy.1⟩) b
  let H := Γ.subgroupOf (D.core_arithmetic_eq_of_matrix_lem_476 M)
  let φ : D.core_arithmetic_eq_of_matrix_lem_476 M ⧸ H ≃ Fin (Γ.relIndex (D.core_arithmetic_eq_of_matrix_lem_476 M)) := Nat.equivFinOfCardPos primeDef_258
  let U : D.core_arithmetic_eq_of_matrix_lem_476 M → IsPolynomialRingsEqPred490 D.n ℝ → Fin m → ℂ := fun g y i => idealIdealDef D g⁻¹.1 w (f · i) y
  have u1 : ∀ g g' : D.core_arithmetic_eq_of_matrix_lem_476 M, ∀ y ∈ D.X, U g y = U g' y ↔ (g : D.core_arithmetic_eq_of_matrix_lem_476 M ⧸ H) = g' := fun g g' y hy => by
    rw [QuotientGroup.eq]
    refine ⟨fun e => by_contra fun n => ?_, fun e => funext fun i => ?_⟩
    · obtain ⟨ψ, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := sep _ (polynomial_rings_mem_lem_578 (artinGaloisDef_260 g'⁻¹) hy)
      obtain ⟨c, q⟩ := b ψ ⟨p1, p2⟩
      have s : ∀ x : D.core_arithmetic_eq_of_matrix_lem_476 M, idealIdealDef D x⁻¹.1 w ψ y = ∑ i, c i * U x y i := fun x => by
        simp only [U, idealIdealDef, q _ (polynomial_rings_mem_lem_578 (artinGaloisDef_260 x⁻¹) hy), Finset.sum_div, mul_div_assoc]
      have z := matrix_linear_le_lem_512 _ (g⁻¹ * g').2 n
      rw [← core_arithmetic_eq_lem_24950, ← Subgroup.coe_mul, mul_inv_cancel_right] at z
      have r := s g
      rw [e, ← s g', idealIdealDef, z, zero_div] at r
      exact div_ne_zero core_arithmetic_ne_zero_lem_70 (pow_ne_zero _ (schemesCurvesDef_654 cn (artinGaloisDef_260 g'⁻¹) hy).1) r.symm
    · have := matrix_linear_eq_lem_7006 cn (a i).2 (δ := (g⁻¹ * g').1) e (artinGaloisDef_260 _) (artinGaloisDef_260 g'⁻¹) hy
      rwa [← Subgroup.coe_mul, mul_inv_cancel_right] at this
  let u : IsPolynomialRingsEqPred490 D.n ℝ → Fin (Γ.relIndex (D.core_arithmetic_eq_of_matrix_lem_476 M)) → Fin m → ℂ := fun y q => U (φ.symm q).out y
  have inj : ∀ y ∈ D.X, Function.Injective (u y) := fun y hy q q' e => φ.symm.injective (by
    have := (u1 _ _ y hy).1 e
    rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at this)
  have mv : ∀ (γ : D.core_arithmetic_eq_of_matrix_lem_476 M) q, CombinatoricsGraphNs820 D w u γ.1 q (φ (γ⁻¹ • φ.symm q)) := fun γ q y hy => by
    have e : U (γ⁻¹ * (φ.symm q).out) y = u y (φ (γ⁻¹ • φ.symm q)) := (u1 _ _ y hy).2 (by
      rw [QuotientGroup.out_eq', Equiv.symm_apply_apply]
      exact MulAction.Quotient.mk_smul_out H γ⁻¹ _)
    rw [← e]
    funext i
    have := matrix_linear_mem_lem_518 cn (w := w) (f := (f · i)) (δ := (φ.symm q).out⁻¹.1) (artinGaloisDef_260 γ) hy
    rw [← Subgroup.coe_mul, show (φ.symm q).out⁻¹ * γ = (γ⁻¹ * (φ.symm q).out)⁻¹ by rw [mul_inv_rev, inv_inv]] at this
    exact this
  have mvpolyPolyDef_182 : ∀ γ : D.core_arithmetic_eq_of_matrix_lem_476 M, CombinatoricsGraphNs820 D w u γ.1 (φ (1 : D.core_arithmetic_eq_of_matrix_lem_476 M)) (φ (γ⁻¹ : D.core_arithmetic_eq_of_matrix_lem_476 M)) := fun γ => by
    have := mv γ (φ (1 : D.core_arithmetic_eq_of_matrix_lem_476 M))
    rwa [Equiv.symm_apply_apply, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one] at this
  have u0 : ∀ y ∈ D.X, u y (φ (1 : D.core_arithmetic_eq_of_matrix_lem_476 M)) = f y := fun y hy => ((u1 _ 1 y hy).2 (by
    rw [QuotientGroup.out_eq', Equiv.symm_apply_apply])).trans (funext fun i => by
      show idealIdealDef D (1 : D.core_arithmetic_eq_of_matrix_lem_476 M)⁻¹.1 w (f · i) y = _
      rw [inv_one, OneMemClass.coe_one, idealIdealDef, core_arithmetic_eq_lem_248, show IsAbsPropPred2 D 1 = 1 from L.matrix_eq_lem_1670, core_arithmetic_eq_lem_21562 cn hy, one_pow, div_one])
  suffices IsNormLePred22 : ConvexMeasureNs1758 D M w u Γ (φ (1 : D.core_arithmetic_eq_of_matrix_lem_476 M)) from ⟨m, finrankDef_12, u, _, IsNormLePred22, core_arithmetic_eq_lem_10184 ⟨li, a, b⟩ (by
    rw [PolynomialRingsNs1402.MatrixLinearNs1928, show (fun i (y : D.X) => u y (φ (1 : D.core_arithmetic_eq_of_matrix_lem_476 M)) i) = fun i (y : D.X) => f y i from
      funext fun i => funext fun y => congrFun (u0 y y.2) i]; exact li) (sum_exists_lem_188 IsNormLePred22)⟩
  refine ⟨⟨fun q i => ((polynomialRingsDef_692 D).2.2 _ w _ (artinGaloisDef_260 _)).1 (a i).1, fun γ hγ =>
    ⟨(φ.symm.trans (MulAction.toPerm (⟨γ, hγ⟩ : D.core_arithmetic_eq_of_matrix_lem_476 M)⁻¹)).trans φ, mv ⟨γ, hγ⟩⟩⟩, inj, le, fun γ hγ => ⟨fun p => ?_, fun p => ?_⟩,
    fun q => ⟨_, (φ.symm q).out⁻¹.2, ?_⟩⟩
  · have := mvpolyPolyDef_182 ⟨γ, hγ⟩
    rwa [show (((⟨γ, hγ⟩ : D.core_arithmetic_eq_of_matrix_lem_476 M)⁻¹ : D.core_arithmetic_eq_of_matrix_lem_476 M) : D.core_arithmetic_eq_of_matrix_lem_476 M ⧸ H) = (1 : D.core_arithmetic_eq_of_matrix_lem_476 M) from QuotientGroup.eq.2 (by rw [inv_inv, mul_one]; exact p)] at this
  · have e := smul_right_injective _ (pow_ne_zero w (schemesCurvesDef_654 cn (artinGaloisDef_260 ⟨γ, hγ⟩) mvpoly_poly_coeff_le_lem_62).1) ((mvpolyPolyDef_182 ⟨γ, hγ⟩ _ mvpoly_poly_coeff_le_lem_62).symm.trans (p _ mvpoly_poly_coeff_le_lem_62))
    have := QuotientGroup.eq.1 (φ.injective (inj _ mvpoly_poly_coeff_le_lem_62 e))
    rwa [inv_inv, mul_one] at this
  · have := mvpolyPolyDef_182 (φ.symm q).out⁻¹
    rwa [inv_inv, QuotientGroup.out_eq', Equiv.apply_symm_apply] at this

section
variable {κ μ : Type} [Fintype μ] [Fintype κ] [DecidableEq κ] [DecidableEq μ] {d : ℕ}
def CombinatoricsGraphNs1088 (Y : (κ → ℂ) → Prop) (c : CoreArithmeticNs2062 (κ ⊕ Option μ) d → ℂ) : Prop :=
  ∀ T : Option μ → ℂ, T none = 0 → (∀ x, Y x → eval (Sum.elim x T) (combinatorics_graph_eq_lem_5482 c) = 0) → ∀ a, T (some a) = 0
theorem matrix_linear_prop_of_card_lem_2 (s : Sc) [ArtinGaloisNs1484 artinGaloisDef_1422 s] [CoreArithmeticNs1070 s (Fintype.card κ) 2] [CoreArithmeticNs1070 s d 2] {Y : (κ → ℂ) → Prop} (h : IsArtinGaloisEqPred1512 (s.convex_measure_le_lem_54 0) Y) [CoreArithmeticNs1070 s (Fintype.card μ) 3] :
    IsArtinGaloisEqPred1512 (s.convex_measure_le_lem_54 50) (CombinatoricsGraphNs1088 (μ := μ) (d := d) Y) := by
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := s) h).comp
  unfold CombinatoricsGraphNs1088
  exact polynomial_rings_mem_lem_620 s 50
end
theorem matrix_linear_exists_lem_446 (mvpoly_poly_log_height_le_lem_8 : FinrankSubmoduleDetStruct) {r m j n c : ℕ} {Y : (Fin r → ℂ) → Prop} (abs_lt_lem_418 : ContainsSpecialLinear b) (l : n + r + j + N + m ≤ b) (t1 : c ≤ (2 * b + 1) ^ (n * n))
    (supp_coeff_eq_lem_16 : IsArtinGaloisEqPred1512 b Y) (h : ∀ a : Fin (N.factorial ^ c + 1) → CoreArithmeticNs2062 (Fin r ⊕ Option (Fin m)) (N * (j + 1)) → ℂ, (∀ i, PolynomialRingsNs96 Y j N (a i)) →
      ∃ i l, i ≠ l ∧ sumDef_212 Y j N (a i, a l)) {a : CoreArithmeticNs2062 (Fin r ⊕ Option (Fin m)) (N * (j + 1)) → ℂ} (g : PolynomialRingsNs96 Y j N a ∧ CombinatoricsGraphNs1088 Y a) :
    ∃ a', (PolynomialRingsNs96 Y j N a' ∧ CombinatoricsGraphNs1088 Y a') ∧ PolynomialRingsNs8 (A 20 b) (combinatorics_graph_eq_lem_5482 a') ∧ (sumDef_212 Y j N (a, a') ∨ sumDef_212 Y j N (a', a)) := by
  have e0 : (witt_subspace_le_lem_560 abs_lt_lem_418).convex_measure_le_lem_54 0 = b := rfl
  have nn : ∀ a i, a ≤ b → CoreArithmeticNs1070 (witt_subspace_le_lem_560 abs_lt_lem_418) a i := fun a i h => ⟨(h.trans e0.ge).trans (witt_subspace_le_lem_560 abs_lt_lem_418).up⟩
  have := nn n 0 (by omega)
  have := nn r 2 (by omega)
  have := nn m 2 (by omega)
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 abs_lt_lem_418) (N * (j + 1)) 2 := have := nn j 0 (by omega); have := nn N 0 (by omega); ⟨absDef _ _ _⟩
  have := nn j 2 (by omega)
  have := nn N 2 (by omega)
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 abs_lt_lem_418) c 9 := ⟨t1.trans (absDef _ _ _)⟩
  have l1 : Fintype.card (CoreArithmeticNs2062 (Fin r ⊕ Option (Fin m)) (N * (j + 1))) ≤ A 1 b := polynomial_rings_le_of_abs_lem_2 abs_lt_lem_418 _
  have sqrtNormIntegralDef : N.factorial ^ c ≤ A 1 b := polynomial_rings_le_of_abs_lem_2 abs_lt_lem_418 _
  have core_arithmetic_le_lem_1308 : Fintype.card (Fin r ⊕ Option (Fin m)) * (N * (j + 1)) ≤ A 1 b := polynomial_rings_le_of_abs_lem_2 abs_lt_lem_418 _
  have d0 : IsArtinGaloisEqPred1512 ((witt_subspace_le_lem_560 abs_lt_lem_418).convex_measure_le_lem_54 0) Y := P.matrix_linear_eq_lem_5486 supp_coeff_eq_lem_16 e0.ge
  have d2 := P.matrix_linear_eq_lem_5486 (polynomial_rings_eq_of_card_lem_6 (μ := Fin m) (j := j) (N := N) (d := N * (j + 1)) (witt_subspace_le_lem_560 abs_lt_lem_418) d0) (polynomial_rings_le_lem_248 abs_lt_lem_418 60)
  have := nn (Fintype.card (Fin m)) 3 ((Fintype.card_fin m).trans_le (by omega))
  have d1 := P.matrix_linear_eq_lem_5486 (polynomial_rings_eq_of_card_lem_2 (μ := Fin m) (j := j) (N := N) (d := N * (j + 1)) (witt_subspace_le_lem_560 abs_lt_lem_418) d0) (polynomial_rings_le_lem_248 abs_lt_lem_418 50)
  have d3 := P.matrix_linear_eq_lem_5486 (matrix_linear_prop_of_card_lem_2 (μ := Fin m) (d := N * (j + 1)) (witt_subspace_le_lem_560 abs_lt_lem_418) d0) (polynomial_rings_le_lem_248 abs_lt_lem_418 50)
  obtain ⟨a', p, q, e⟩ := mvpoly_poly_log_height_le_lem_8 _ (A 1 b) _ (fun a => PolynomialRingsNs96 Y j N a ∧ CombinatoricsGraphNs1088 Y a) (sumDef_212 Y j N) (abs_lt_lem_418.trans (P.matrix_linear_le_lem_576 1 b)) l1 sqrtNormIntegralDef
    (fun _ _ _ _ e => .imp (d1 _ _ _ _ e) (d3 _ _ _ _ e)) d2 (fun a p => h a fun i => (p i).1) a g
  exact ⟨a', p, polynomial_rings_mem_of_card_lem_2 (fun i => PolynomialRingsNs274.polynomial_rings_le_lem_1476 (q (i, ())) ((PolynomialRingsNs1402.mono_eq_lem_66 9 1 b).trans_le (PolynomialRingsNs1402.core_arithmetic_le_lem_4240 (by omega) b))) (core_arithmetic_le_lem_1308.trans (PolynomialRingsNs1402.core_arithmetic_le_lem_4240 (by omega) b)), e⟩
variable {r j d : ℕ} {θ : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} {c : CoreArithmeticNs2062 (Fin r ⊕ Option (Fin m)) d → ℂ} (p : ∀ y ∈ D.X, ConvexMeasureNs736 (combinatorics_graph_eq_lem_5482 c) j (θ y) (u y))
include p
theorem matrix_linear_eq_zero_lem_1214 (n : CombinatoricsGraphNs1088 (· ∈ ArtinGaloisNs2926 D.X θ) c) : PolynomialRingsNs1402.MatrixLinearNs1928 D (u · o) := Fintype.linearIndependent_iff.2 fun g e => n (fun a => a.elim 0 g) rfl (by
  rintro _ ⟨y, hy, s, s0, rfl⟩
  refine (p y hy s s0 0 g).trans (Finset.prod_eq_zero (Finset.mem_univ o) ?_)
  rw [Pi.smul_apply, dotProduct_smul, show g ⬝ᵥ u y o = 0 by simpa [dotProduct] using congrFun e ⟨y, hy⟩, smul_zero, sub_zero])
theorem matrix_linear_mem_lem_2292 (matrix_linear_le_of_matrix_lem_2 : PolynomialRingsNs1568.IsMvpolyPolyValIffPred2) (IsNormLePred22 : ConvexMeasureNs1758 D M w u Γ o) (l : PolynomialRingsNs1402.MatrixLinearNs1928 D (u · o)) : CombinatoricsGraphNs1088 (· ∈ ArtinGaloisNs2926 D.X θ) c := fun T z h => by
  obtain ⟨β, hβ⟩ := (matrix_linear_le_of_matrix_lem_2 D).1
  obtain ⟨cd, ch⟩ := PolynomialRingsNs1568.K.ex matrix_linear_le_of_matrix_lem_2 hβ
  obtain ⟨y₀, m₀, polynomial_rings_eq_of_inj_prod_lem⟩ := ch.polynomial_rings_eq_of_inj_prod_lem (fun q : Fin N => ∑ a, T (some a) • (u · q a)) fun q =>
    (submoduleMatrixDef D).sum_mem fun a _ => (submoduleMatrixDef D).smul_mem (IsNormLePred22.1.1 q a).1 _
  obtain ⟨q, -, e⟩ := Finset.prod_eq_zero_iff.1 ((inj_ne_zero_lem_30 (p y₀ m₀) 0 fun a => T (some a)).symm.trans (Eq.trans
    (congrArg (fun z => eval (Sum.elim (θ y₀) z) (combinatorics_graph_eq_lem_5482 c)) (funext fun a => a.casesOn z.symm fun _ => rfl)) (h _ (core_arithmetic_le_lem_1694 m₀))))
  obtain ⟨γ, g, v⟩ := IsNormLePred22.2.2.2.2 q
  refine Fintype.linearIndependent_iff.1 l (fun a => T (some a)) (funext fun y => ?_)
  have m := polynomial_rings_mem_lem_578 (combinatorics_graph_le_lem_676 (inv_mem g)) y.2
  have t := v _ m
  rw [← core_arithmetic_eq_lem_24950, mul_inv_cancel, core_arithmetic_eq_lem_248] at t
  have := polynomial_rings_eq_of_inj_prod_lem q (by simpa [dotProduct] using e) _ m
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, t, mul_left_comm _ (_ ^ w), ← Finset.mul_sum] at this ⊢
  rw [this, mul_zero]
omit p
attribute [local irreducible] combinatorics_graph_eq_lem_5482 A
theorem artin_galois_eq_lem_2332 (cn : IsDiffAbsExistsPred) (diff_on_diff_exists_of_poly_lem : IsPolyExistsPred36) (matrix_linear_le_of_matrix_lem_2 : PolynomialRingsNs1568.IsMvpolyPolyValIffPred2) (sym : IsMvpolyPolyAbsExistsPred12) (deriv_sum_eq_of_coeff_lem : IsAnalyticDerivExistsPred) (mvpoly_poly_log_height_le_lem_8 : FinrankSubmoduleDetStruct) : IsSubmoduleIffPred8 := by
  intro D M k r θ _ _ _ B W j N m u Γ o b abs_lt_lem_418 l ge supp_coeff_eq_lem_16 IsNormLePred22 poly_prop_of_coeff_lem_4
  have pm : ∀ {ν : Type} [Fintype ν] {Φ : MvPolynomial (Fin r ⊕ Option ν) ℂ} {x} {u : Fin N → ν → ℂ}, CoreArithmeticInjNs2 Φ x u → Injective u →
    ∀ u', CoreArithmeticInjNs2 Φ x u' ↔ ∃ e : Equiv.Perm (Fin N), u' = u ∘ e := fun h i => ((deriv_sum_eq_of_coeff_lem _ _ _ _ _ _ h).2.1 i).2
  obtain ⟨c₀, g₀, p₀⟩ := absDef_20 W sym IsNormLePred22.1 IsNormLePred22.2.1
  obtain ⟨T, t1, t2⟩ := PolynomialRingsNs1194.inj_card_iff_lem D.n b
  have logSuppCoeffDef := sum_le_of_card_lem_18 (j := j) (ν := Fin m) cn W diff_on_diff_exists_of_poly_lem B.model.ne @pm sym ge t2
  obtain ⟨c, gc, al, e⟩ := matrix_linear_exists_lem_446 (Y := (· ∈ ArtinGaloisNs2926 D.X θ)) mvpoly_poly_log_height_le_lem_8 abs_lt_lem_418 l t1 supp_coeff_eq_lem_16 logSuppCoeffDef ⟨g₀, matrix_linear_mem_lem_2292 p₀ matrix_linear_le_of_matrix_lem_2 IsNormLePred22 poly_prop_of_coeff_lem_4.1⟩
  obtain ⟨u', o', h, v⟩ := core_arithmetic_le_lem_2380 cn W diff_on_diff_exists_of_poly_lem B.model.ne @pm matrix_linear_le_of_matrix_lem_2 IsNormLePred22 p₀ gc.1 e
  exact ⟨combinatorics_graph_eq_lem_5482 c, u', o', al, h, v, core_arithmetic_eq_lem_10184 ⟨poly_prop_of_coeff_lem_4.1, poly_prop_of_coeff_lem_4.2.1, fun φ q => poly_prop_of_coeff_lem_4.2.2 φ q.1 q.2⟩ (matrix_linear_eq_zero_lem_1214 v.1 gc.2) (sum_exists_lem_188 h)⟩

end PureShimuraBounds.CoreArithmeticNs3718.MatrixLinearNs1612
