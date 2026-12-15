import Proofs.MatrixLinear.PureShimuraLinIndepCard
import Proofs.MatrixLinear.MatrixLinearNs2372DiffOnDiff
import Proofs.MatrixLinear.MatrixLinearNs2372CoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace PureShimura
open Matrix Complex MvPolynomial
open MatrixLinearNs2372 (ConvexMeasureNs1122 ConvexMeasureNs412 IsMvpolyPolyMatrixExistsPred142 artinGaloisDef_934 ex)
namespace WittSubspaceNs26
open MatrixLinearNs2372.F
variable {A κ : Type} [Fintype κ] {X Y : Set A} {θ : A → κ → ℂ}

theorem polynomial_rings_eq_of_mvpoly_poly_lem_560 {P : MvPolynomial κ ℂ} {k : ℕ} (h : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) :
    eval (s • x) P = s ^ k * eval x P := MatrixLinearNs2372.PolynomialRingsNs244.artin_galois_le_of_mvpoly_poly_lem_74 h (RingHom.id ℂ) s x
theorem IsMvpolyPolySuppLePred16 (P : MvPolynomial κ ℂ) (c₀ : κ) {e : ℕ} (he : P.totalDegree ≤ e) : ∃ Q : MvPolynomial κ ℂ,
    Q.IsHomogeneous e ∧ ∀ x : κ → ℂ, x c₀ ≠ 0 → eval x Q = x c₀ ^ e * eval (fun c => x c / x c₀) P := by
  refine ⟨∑ k ∈ Finset.range (P.totalDegree + 1), MvPolynomial.X c₀ ^ (e - k) * homogeneousComponent k P,
    IsHomogeneous.sum _ _ _ fun k hk => ?_, fun x hx => ?_⟩
  · have := (isHomogeneous_X_pow (R := ℂ) c₀ (e - k)).mul (homogeneousComponent_isHomogeneous k P)
    rwa [Nat.sub_add_cancel ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)).trans he)] at this
  · conv_rhs => rw [← sum_homogeneousComponent P]
    rw [map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have e1 : x = x c₀ • fun c => x c / x c₀ := funext fun c => (mul_div_cancel₀ _ hx).symm
    have e2 := polynomial_rings_eq_of_mvpoly_poly_lem_560 (homogeneousComponent_isHomogeneous k P) (x c₀) fun c => x c / x c₀
    rw [← e1] at e2
    rw [map_mul, map_pow, eval_X, e2, ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)).trans he)]
omit [Fintype κ] in
theorem artin_galois_mem_of_mvpoly_poly_lem_104 {c₀ : κ} {P : MvPolynomial κ ℂ} :
    P ∈ mvpolyPolyIdealDef_66 θ c₀ Y ↔ ∀ y ∈ Y, θ y c₀ ≠ 0 → eval (linear_recurrence_le_lem θ c₀ y) P = 0 := by
  simp only [mvpolyPolyIdealDef_66, mem_vanishingIdeal_iff, Set.forall_mem_image, Set.mem_ofPred_eq, and_imp, aeval_eq_eval]

theorem polynomial_rings_mem_lem_68 (fill : MatrixLinearNs2372.MvpolyPolyIdealStruct116) (artin_galois_le_lem_2288 : MatrixLinearNs2372.MatrixLinearNs1014) (linear_recurrence_eq_lem_486 : CoreArithmeticNs124) (linear_recurrence_eq_lem_500 : CoreArithmeticNs234) (tensorKronecker : ArtinGaloisStruct496) {𝒯 : Finset (Finset κ)} (mvpolyPolyDef_182 : ArtinGaloisNs80 X θ 𝒯)
    {m : ℕ} (sub : Y ⊆ X) (ne : Y.Nonempty)
    (complex_analytic_eq_zero_of_mvpoly_poly_lem_12 : ∀ f ∈ polynomial_rings_iff_lem_218 θ, ∀ f' ∈ polynomial_rings_iff_lem_218 θ, (∀ y ∈ Y, f y * f' y = 0) → (∀ y ∈ Y, f y = 0) ∨ ∀ y ∈ Y, f' y = 0)
    (sat : ∀ y ∈ Y, ∀ x ∈ X, ConvexMeasureNs1122 (θ y) (θ x) → x ∈ Y)
    (rk : ∀ c₀ (q : Fin (m + 1) → MvPolynomial κ ℂ), ∃ R : MvPolynomial (Fin (m + 1)) ℂ, R ≠ 0 ∧ aeval q R ∈ mvpolyPolyIdealDef_66 θ c₀ Y)
    (cl : ∀ c₀, ∀ T ∈ 𝒯, ∀ x ∈ closure (linear_recurrence_le_lem θ c₀ '' {y ∈ Y | θ y c₀ ≠ 0}), ∏ i ∈ T, x i ≠ 0 →
      x ∈ linear_recurrence_le_lem θ c₀ '' {y ∈ Y | θ y c₀ ≠ 0})
    (core_arithmetic_eq_lem_19028 : ∀ c₀, ∀ x ∈ linear_recurrence_le_lem θ c₀ '' {y ∈ Y | θ y c₀ ≠ 0}, ∃ (Φ : (Fin m → ℂ) → κ → ℂ) (r : ℝ), 0 < r ∧ Φ 0 = x ∧
      DifferentiableOn ℂ Φ (Metric.ball 0 r) ∧ Function.Injective (fderiv ℂ Φ 0) ∧
      ∀ w ∈ Metric.ball (0 : Fin m → ℂ) r, Φ w ∈ linear_recurrence_le_lem θ c₀ '' {y ∈ Y | θ y c₀ ≠ 0}) :
    MatrixLinearNs2372.F.Subvariety X (polynomial_rings_iff_lem_218 θ) Y ∧ MatrixLinearNs2372.F.dim X (polynomial_rings_iff_lem_218 θ) Y = m := by
  have sz := (linear_recurrence_eq_lem_500 A κ X θ 𝒯 mvpolyPolyDef_182).1 Y sub ne complex_analytic_eq_zero_of_mvpoly_poly_lem_12
  have e : {τ ∈ X | ∀ f ∈ polynomial_rings_iff_lem_218 θ, (∀ y ∈ Y, f y = 0) → f τ = 0} = Y := by
    refine Set.Subset.antisymm (fun x hx => ?_) fun y hy => ⟨sub hy, fun f _ h => h y hy⟩
    obtain ⟨c₀, h0⟩ := Function.ne_iff.1 (mvpolyPolyDef_182.ne x hx.1)
    obtain ⟨T, hT, hc⟩ := mvpolyPolyDef_182.polynomial_rings_prop_of_mvpoly_poly_lem_412 x hx.1
    have matrix_linear_eq_lem_13958 : mvpolyPolyIdealDef_66 θ c₀ {τ ∈ X | ∀ f ∈ polynomial_rings_iff_lem_218 θ, (∀ y ∈ Y, f y = 0) → f τ = 0} = mvpolyPolyIdealDef_66 θ c₀ Y := by
      ext P
      rw [artin_galois_mem_of_mvpoly_poly_lem_104, artin_galois_mem_of_mvpoly_poly_lem_104]
      refine ⟨fun h y hy => h y ⟨sub hy, fun f _ h => h y hy⟩, fun h z hz z0 => ?_⟩
      obtain ⟨Q, hQ, coreArithmeticDef_482⟩ := IsMvpolyPolySuppLePred16 P c₀ le_rfl
      have := hz.2 _ ⟨_, _, (isHomogeneous_X ℂ c₀).mul hQ, fun _ => trivial, rfl⟩ fun y hy => by
        by_cases sumDef_200 : θ y c₀ = 0
        · simp [sumDef_200]
        · rw [map_mul, coreArithmeticDef_482 _ sumDef_200]; exact mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (h y hy sumDef_200))
      rw [map_mul, eval_X, coreArithmeticDef_482 _ z0] at this
      exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left z0)).resolve_left (pow_ne_zero _ z0)
    have pr := (((linear_recurrence_eq_lem_500 A κ X θ 𝒯 mvpolyPolyDef_182).2 c₀).1 _ sz ⟨x, hx, h0⟩).1
    rw [matrix_linear_eq_lem_13958] at pr
    have ev : ∀ z : κ → ℂ, eval z (∏ i ∈ T, MvPolynomial.X i) = ∏ i ∈ T, z i := fun z => by simp
    obtain ⟨y, hy, mvpolyPolyMvpolyDef_202⟩ := fill κ _ (∏ i ∈ T, MvPolynomial.X i) m _ pr rfl (rk c₀)
      (fun z hz h => cl c₀ T hT z hz (ev z ▸ h)) (fun z hz _ => core_arithmetic_eq_lem_19028 c₀ z hz) (linear_recurrence_le_lem θ c₀ x)
      (mem_zeroLocus_iff.2 fun P hP => by
        rw [aeval_eq_eval]; exact artin_galois_mem_of_mvpoly_poly_lem_104.1 (matrix_linear_eq_lem_13958.symm.le hP) x hx h0)
      (by rw [ev]; exact Finset.prod_ne_zero_iff.2 fun i hi => div_ne_zero (Finset.prod_ne_zero_iff.1 hc i hi) h0)
    have h1 : θ x c₀ ≠ 0 := h0
    refine sat y hy.1 x hx.1 ⟨θ x c₀ / θ y c₀, div_ne_zero h1 hy.2, funext fun c => ?_⟩
    have : θ y c / θ y c₀ = θ x c / θ x c₀ := congrFun mvpolyPolyMvpolyDef_202 c
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_div_assoc, this, mul_div_cancel₀ _ h1]
  rw [e] at sz
  obtain ⟨y, hy⟩ := ne
  obtain ⟨c₀, h0⟩ := Function.ne_iff.1 (mvpolyPolyDef_182.ne y (sub hy))
  have le := (linear_recurrence_eq_lem_486 κ _ (((linear_recurrence_eq_lem_500 A κ X θ 𝒯 mvpolyPolyDef_182).2 c₀).1 _ sz ⟨y, hy, h0⟩).1).1
  refine ⟨sz, ((tensorKronecker A κ X θ 𝒯 mvpolyPolyDef_182).2 Y c₀ sz ⟨y, hy, h0⟩).trans (le_antisymm (Nat.le_of_not_lt fun h => ?_) ?_)⟩
  · obtain ⟨j, hj⟩ := (le (m + 1)).1 h
    obtain ⟨R, a, b⟩ := rk c₀ fun i => MvPolynomial.X (j i)
    exact a (hj R (by rw [rename_eq]; exact b))
  · obtain ⟨Φ, r, a, -, b, c, d⟩ := core_arithmetic_eq_lem_19028 c₀ _ ⟨y, ⟨hy, h0⟩, rfl⟩
    obtain ⟨j, hj⟩ := artin_galois_le_lem_2288 m κ Φ r a b c
    refine (le m).2 ⟨j, fun R hR => hj R fun w hw => ?_⟩
    obtain ⟨z, hz, complexAnalyticDef_58⟩ := d w hw
    have := artin_galois_mem_of_mvpoly_poly_lem_104.1 hR z hz.1 hz.2
    rwa [eval_rename, complexAnalyticDef_58] at this

theorem matrix_linear_eq_lem_14130 (h : F.IsLinIndepCardExistsPred) : F.IsMvpolyPolyExistsPred100 := by
  intro D M κ _ θ 𝒯 m0 abelian_heights_eq_lem_2914 b U y c₀ n q
  obtain ⟨C, hC⟩ := h D M U y m0 abelian_heights_eq_lem_2914 n
  obtain ⟨k, -, matrixLinearDef_580⟩ := b.full
  generalize D.finrankDef_12 U y = m at q hC ⊢
  obtain ⟨e, he⟩ : ∃ e, ∀ i, (q i).totalDegree ≤ e :=
    ⟨∑ i, _, fun i => Finset.single_le_sum (f := fun i => (q i).totalDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)⟩
  obtain ⟨d, hd⟩ : ∃ d, d = C * (k * ((m + 1) * e) + 1) ^ m := ⟨_, rfl⟩
  choose Q hQ coreArithmeticDef_482 using fun α : Fin (m + 1) → Fin (d + 1) => IsMvpolyPolySuppLePred16 (∏ i, q i ^ (α i : ℕ)) c₀ (e := (m + 1) * (d * e))
    ((totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ (d * e) fun i _ =>
      (totalDegree_pow _ _).trans (Nat.mul_le_mul (Nat.lt_succ_iff.1 (α i).2) (he i))).trans (by simp)))
  have dep : ¬LinearIndependent ℂ fun α (x : D.submoduleAbsDef U y) => eval (θ x) (Q α) := fun li => by
    have := hC _ _ (fun α x => eval (θ x) (Q α)) (fun α => (matrixLinearDef_580 _ _).2 ⟨Q α, hQ α, fun _ _ => rfl⟩) li
    have a : k * ((m + 1) * (d * e)) + 1 ≤ (k * ((m + 1) * e) + 1) * (d + 1) := by nlinarith [Nat.zero_le (k * ((m + 1) * e))]
    have c := this.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left a m))
    rw [mul_pow, ← mul_assoc, ← hd, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_succ'] at c
    exact absurd (Nat.le_of_mul_le_mul_right c (by positivity)) (by omega)
  obtain ⟨c, hc, α₀, h0⟩ := Fintype.not_linearIndependent_iff.1 dep
  let t : (Fin (m + 1) → Fin (d + 1)) → Fin (m + 1) →₀ ℕ := fun α => Finsupp.equivFunOnFinite.symm fun i => α i
  have convexMeasureDef_126 : Function.Injective t := fun α β h => funext fun i =>
    Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective h) i)
  refine ⟨∑ α, monomial (t α) (c α), fun z => h0 ?_, fun x hx x0 => ?_⟩
  · have := congrArg (fun P => P.coeff (t α₀)) z
    simpa [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, convexMeasureDef_126.eq_iff] using this
  · have := congrFun hc ⟨x, hx⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, coreArithmeticDef_482 _ _ x0, mul_left_comm (c _),
      ← Finset.mul_sum] at this
    refine Eq.trans ?_ ((mul_eq_zero.1 this).resolve_left (pow_ne_zero _ x0))
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), map_mul, algebraMap_eq, eval_C]
    rfl
end WittSubspaceNs26

end PureShimura
