import Proofs.ArtinGalois.PolynomialRingsNs2102CoreArithmeticInj
import Proofs.CoreArithmetic.PMatrixLinearLe

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs2102.CoreArithmeticNs2366
open PureShimura
open AbelianHeightsNs16 (CoreArithmeticNs1810)
open CombinatoricsGraphNs1064 (IsAbsPropPred2 idealIdealDef IsDiffAbsExistsPred IsTensorLiouvilleIffPred8)
open CombinatoricsGraphNs1064.P (polynomial_rings_mem_lem_578 core_arithmetic_eq_lem_24950 matrix_eq_lem_372 schemesCurvesDef_654 mvpoly_poly_coeff_le_lem_62)

section
variable {D : PolynomialRingsNs280} {w : ℕ} {f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {y : IsPolynomialRingsEqPred490 D.n ℝ} {γ δ : matrixLinearDef_768 D.n} (cn : IsDiffAbsExistsPred)
include cn
theorem matrix_linear_mem_lem_518 (h : IsMatrixLinearEqPred634 D.L D.y₀ γ) (hy : y ∈ D.X) : idealIdealDef D δ w f (arithmeticAction γ y) = D.detDef_26 (IsAbsPropPred2 D γ) y ^ w * idealIdealDef D (δ * γ) w f y := by
  rw [idealIdealDef, idealIdealDef, core_arithmetic_eq_lem_24950, matrix_eq_lem_372, (schemesCurvesDef_654 cn h hy).2.1, mul_pow, ← mul_div_assoc, mul_comm (D.detDef_26 (IsAbsPropPred2 D γ) y ^ w),
    mul_div_mul_right _ _ (pow_ne_zero _ (schemesCurvesDef_654 cn h hy).1)]
theorem matrix_linear_eq_lem_7006 {Γ : Subgroup (matrixLinearDef_768 D.n)} (l : CoreArithmeticNs1810 D Γ w f) (m : δ ∈ Γ) (d : IsMatrixLinearEqPred634 D.L D.y₀ δ) (h : IsMatrixLinearEqPred634 D.L D.y₀ γ) (hy : y ∈ D.X) :
    idealIdealDef D (δ * γ) w f y = idealIdealDef D γ w f y := by
  rw [idealIdealDef, idealIdealDef, core_arithmetic_eq_lem_24950, matrix_eq_lem_372, (schemesCurvesDef_654 cn h hy).2.1, mul_pow, l δ m _ (polynomial_rings_mem_lem_578 h hy),
    mul_div_mul_left _ _ (pow_ne_zero _ (schemesCurvesDef_654 cn d (polynomial_rings_mem_lem_578 h hy)).1)]
end

theorem submodule_abs_le_of_matrix_lem {A : Type} (Y : Set A) (S : (A → ℂ) → Prop) (d : ℕ)
    (h : ∀ n (f : A → Fin n → ℂ), (∀ i, S (f · i)) → (LinearIndependent ℂ fun i (y : Y) => f y i) → n ≤ d) :
    ∃ m ≤ d, ∃ f : A → Fin m → ℂ, (∀ i, S (f · i)) ∧ ∀ φ, S φ → ∃ c : Fin m → ℂ, ∀ y ∈ Y, φ y = ∑ i, c i * f y i := by
  classical
  let T : ℕ → Prop := fun n => ∃ f : A → Fin n → ℂ, (∀ i, S (f · i)) ∧ LinearIndependent ℂ fun i (y : Y) => f y i
  obtain ⟨f, a, b⟩ : T (Nat.findGreatest T d) := Nat.findGreatest_spec d.zero_le ⟨fun _ => Fin.elim0, fun i => i.elim0, linearIndependent_empty_type⟩
  refine ⟨_, Nat.findGreatest_le d, f, a, fun φ p => ?_⟩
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

theorem matrix_linear_eq_lem_3930 (cn : IsDiffAbsExistsPred) (polynomialRingsDef_692 : IsTensorLiouvilleIffPred8) (lv : F.CanonicalHeights) : IsArtinGaloisExistsPred272 := fun D M w d Γ le _ primeDef_258 dim sep => by
  have artinGaloisDef_260 : ∀ g : D.core_arithmetic_eq_of_matrix_lem_476 M, IsMatrixLinearEqPred634 D.L D.y₀ g.1 := fun g => (((lv D M).1 g.1).1 g.2).1
  obtain ⟨m, finrankDef_12, f, a, b⟩ := submodule_abs_le_of_matrix_lem D.X (fun φ => φ ∈ D.IsNormAbsExistsPred8 ∧ CoreArithmeticNs1810 D Γ w φ) d fun n f a b => dim n f (fun i =>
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
  refine ⟨m, finrankDef_12, u, φ (1 : D.core_arithmetic_eq_of_matrix_lem_476 M), ⟨fun q i => ((polynomialRingsDef_692 D).2.2 _ w _ (artinGaloisDef_260 _)).1 (a i).1, fun γ hγ =>
    ⟨(φ.symm.trans (MulAction.toPerm (⟨γ, hγ⟩ : D.core_arithmetic_eq_of_matrix_lem_476 M)⁻¹)).trans φ, mv ⟨γ, hγ⟩⟩⟩, inj, le, fun γ hγ => ⟨fun p => ?_, fun p => ?_⟩,
    fun q => ⟨_, (φ.symm q).out⁻¹.2, ?_⟩⟩
  · have := mvpolyPolyDef_182 ⟨γ, hγ⟩
    rwa [show (((⟨γ, hγ⟩ : D.core_arithmetic_eq_of_matrix_lem_476 M)⁻¹ : D.core_arithmetic_eq_of_matrix_lem_476 M) : D.core_arithmetic_eq_of_matrix_lem_476 M ⧸ H) = (1 : D.core_arithmetic_eq_of_matrix_lem_476 M) from QuotientGroup.eq.2 (by rw [inv_inv, mul_one]; exact p)] at this
  · have e := smul_right_injective _ (pow_ne_zero w (schemesCurvesDef_654 cn (artinGaloisDef_260 ⟨γ, hγ⟩) mvpoly_poly_coeff_le_lem_62).1) ((mvpolyPolyDef_182 ⟨γ, hγ⟩ _ mvpoly_poly_coeff_le_lem_62).symm.trans (p _ mvpoly_poly_coeff_le_lem_62))
    have := QuotientGroup.eq.1 (φ.injective (inj _ mvpoly_poly_coeff_le_lem_62 e))
    rwa [inv_inv, mul_one] at this
  · have := mvpolyPolyDef_182 (φ.symm q).out⁻¹
    rwa [inv_inv, QuotientGroup.out_eq', Equiv.apply_symm_apply] at this

end PureShimuraBounds.PolynomialRingsNs2102.CoreArithmeticNs2366
