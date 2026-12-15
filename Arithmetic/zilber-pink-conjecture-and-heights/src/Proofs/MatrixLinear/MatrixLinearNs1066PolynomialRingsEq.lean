import Proofs.ArtinGalois.TopCoreArithmeticNs2402
import Proofs.MatrixLinear.ArtinGaloisNs1886MatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.Top.MatrixLinearNs1066
open MvPolynomial Module Matrix PureShimura.L PureShimura.MatrixLinearNs806 PureShimura.MatrixLinearNs806.ArtinGaloisNs1886
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open MatrixLinearNs2372.F (AlgebraicNumbers)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_856 {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (a : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) :
    eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [a.degree_eq_sum_deg_support hm, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring

def CoreArithmeticNs1650 {κ : Type} (k : CoreArithmeticNs2402) (η : ℝ) (x : κ → ℂ) : Prop := ∃ s : ℂ, s ≠ 0 ∧ ∀ i, s * x i ∈ k ∧ IsIntegral ℤ (s * x i) ∧
  ∀ σ : ℂ ≃+* ℂ, ‖σ (s * x i)‖ ≤ Real.exp η

section
variable {A A' B κ κ' : Type} {X₁ : Set A} {X₂ : Set A'} {θ : A → κ → ℂ} {θ' : A' → κ' → ℂ} {𝒯 : Finset (Finset κ)}
  {h_step_hyp_59978 : Finset (Finset κ')} {π : B → A} {π' : B → A'} {W : Set B}
def sumDef_8 (p : κ → ℂ) (q : κ' → ℂ) (i : κ × κ') : ℂ := p i.1 * q i.2
def ArtinGaloisNs2926 (φ : B → κ → ℂ) (W : Set B) (x : κ → ℂ) : Prop :=
  ∀ (k : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous k → (∀ τ ∈ W, eval (φ τ) P = 0) → eval x P = 0
theorem ArtinGaloisNs2926.smul {φ : B → κ → ℂ} {x : κ → ℂ} (h : ArtinGaloisNs2926 φ W x) (s : ℂ) : ArtinGaloisNs2926 φ W (s • x) := fun k P a b => by
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_856 a, h k P a b, mul_zero]
theorem matrix_linear_eq_lem_13994 (s s' : ℂ) (p : κ → ℂ) (q : κ' → ℂ) : sumDef_8 (s • p) (s' • q) = (s * s') • sumDef_8 p q :=
  funext fun _ => mul_mul_mul_comm _ _ _ _

theorem artin_galois_eq_lem_7100 (fib : MvpolyPolyIdealStruct148) [Fintype κ] [Fintype κ'] (m : MatrixLinearNs2372.F.ArtinGaloisNs80 X₁ θ 𝒯) (m' : MatrixLinearNs2372.F.ArtinGaloisNs80 X₂ θ' h_step_hyp_59978)
    (hW : ∀ τ ∈ W, π τ ∈ X₁ ∧ π' τ ∈ X₂) (polynomial_rings_prop_lem_664 : MatrixLinearNs2372.F.IsMvpolyPolySubmoduleEqZeroPred (fun τ => sumDef_8 (θ (π τ)) (θ' (π' τ))) AlgebraicNumbers W)
    (cn : ∀ x ∈ X₁, {x' ∈ X₂ | ArtinGaloisNs2926 (fun τ => sumDef_8 (θ (π τ)) (θ' (π' τ))) W (sumDef_8 (θ x) (θ' x'))}.Countable)
    (c₀ : κ) (c₁ : κ') (T : 𝒯) (T' : h_step_hyp_59978) : ∃ c : ℕ, ∀ τ ∈ W, ∀ (k : CoreArithmeticNs2402) η, θ (π τ) c₀ ≠ 0 → θ' (π' τ) c₁ ≠ 0 →
      ∏ i ∈ T.1, θ (π τ) i ≠ 0 → ∏ i ∈ T'.1, θ' (π' τ) i ≠ 0 → FiniteDimensional ℚ k → 0 ≤ η → CoreArithmeticNs1650 k η (θ (π τ)) →
      ∃ k' : CoreArithmeticNs2402, k ≤ k' ∧ FiniteDimensional ℚ k' ∧ finrank ℚ k' ≤ c * finrank ℚ k ∧ CoreArithmeticNs1650 k' (c * (η + 1)) (θ' (π' τ)) := by
  generalize hφ : (fun τ => sumDef_8 (θ (π τ)) (θ' (π' τ))) = φ at polynomial_rings_prop_lem_664 cn
  let Y : (κ → ℂ) → (Option κ' → ℂ) → Prop := fun p q => q (some c₁) = 1 ∧
    q none * (p c₀ * (∏ i ∈ T.1, p i) * ∏ j ∈ T'.1, q (some j)) = 1 ∧ ArtinGaloisNs2926 φ W (sumDef_8 p (q ∘ some))
  let F : (κ → ℂ) → A' → Option κ' → ℂ := fun p x' o =>
    o.elim (p c₀ * (∏ i ∈ T.1, p i) * ∏ j ∈ T'.1, θ' x' j / θ' x' c₁)⁻¹ fun j => θ' x' j / θ' x' c₁
  have ev : ∀ {τ : Type} (x : τ → ℂ) (g : MvPolynomial τ AlgebraicNumbers), eval x (map (algebraMap AlgebraicNumbers ℂ) g) = aeval x g :=
    fun x g => eval_map _ _ _
  have cl : ∀ p q, (∀ g : MvPolynomial (κ ⊕ Option κ') AlgebraicNumbers, (∀ p q, Y p q → aeval (Sum.elim p q) g = 0) →
      aeval (Sum.elim p q) g = 0) → Y p q := fun p q h => by
    refine ⟨?_, ?_, fun k P a b => ?_⟩
    · have := h (X (.inr (some c₁)) - 1)
      simp only [map_sub, aeval_X, map_one, sub_eq_zero] at this
      exact this fun p q y => y.1
    · have := h (X (.inr none) * (X (.inl c₀) * (∏ i ∈ T.1, X (.inl i)) * ∏ j ∈ T'.1, X (.inr (some j))) - 1)
      simp only [map_sub, map_mul, map_prod, aeval_X, map_one, sub_eq_zero] at this
      exact this fun p q y => y.2.1
    · refine (Submodule.span_le (p := LinearMap.ker (aeval (sumDef_8 p (q ∘ some))).toLinearMap)).2 ?_ (polynomial_rings_prop_lem_664 k P a b)
      rintro Q ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩
      obtain ⟨Q, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap AlgebraicNumbers ℂ) (x := Q)).2 fun c hc => by
        obtain ⟨μ, -, rfl⟩ := mem_coeffs_iff.1 hc
        exact ⟨⟨_, core_arithmetic_exists_lem_182 μ⟩, rfl⟩
      have e : ∀ (p : κ → ℂ) (q : Option κ' → ℂ), aeval (Sum.elim p q) (bind₁ (fun i : κ × κ' =>
          (X (.inl i.1) * X (.inr (some i.2)) : MvPolynomial (κ ⊕ Option κ') AlgebraicNumbers)) Q) =
            eval (sumDef_8 p (q ∘ some)) (map (algebraMap AlgebraicNumbers ℂ) Q) := fun p q => by
        rw [aeval_bind₁, ev]
        exact congrArg (aeval · Q) (funext fun i => by simp [sumDef_8])
      exact (e p q).symm.trans (h _ fun p q y => (e p q).trans (y.2.2 k _ witt_subspace_eq_lem_336 matrix_linear_ne_zero_lem_334))
  have im : ∀ p q, Y p q → (∃ x ∈ X₁, ConvexMeasureNs1122 (θ x) p) ∧ ∃ x' ∈ X₂, ConvexMeasureNs1122 (θ' x') (q ∘ some) := fun p q ⟨core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ => by
    obtain ⟨a, a3⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul_eq_one y2)
    obtain ⟨a1, a2⟩ := mul_ne_zero_iff.1 a
    refine ⟨m.image p (fun e => a1 (congrFun e c₀)) ⟨T, T.2, a2⟩ fun k P a b => ?_,
      m'.image _ (fun e => one_ne_zero (core_arithmetic_le_lem_1694.symm.trans (congrFun e c₁))) ⟨T', T'.2, a3⟩ fun k P a b => ?_⟩
    · have e : ∀ (p : κ → ℂ) (q : κ' → ℂ), eval (sumDef_8 p q) (rename (·, c₁) P) = q c₁ ^ k * eval p P := fun p q => by
        rw [eval_rename, ← polynomial_rings_eq_of_mvpoly_poly_lem_856 a]
        exact congrArg (eval · P) (funext fun i => mul_comm _ _)
      have := h_val_hyp_172 k _ (a.rename_isHomogeneous (f := (·, c₁))) fun τ h => by
        simp only [← hφ, e, b _ (hW τ h).1, mul_zero]
      rwa [e, Function.comp, core_arithmetic_le_lem_1694, one_pow, one_mul] at this
    · have e : ∀ (p : κ → ℂ) (q : κ' → ℂ), eval (sumDef_8 p q) (rename (c₀, ·) P) = p c₀ ^ k * eval q P := fun p q => by
        rw [eval_rename, ← polynomial_rings_eq_of_mvpoly_poly_lem_856 a]
        rfl
      have := h_val_hyp_172 k _ (a.rename_isHomogeneous (f := (c₀, ·))) fun τ h => by
        simp only [← hφ, e, b _ (hW τ h).2, mul_zero]
      rwa [e, mul_eq_zero_iff_left (pow_ne_zero k a1)] at this
  obtain ⟨c, hc⟩ := fib κ (Option κ') (map (algebraMap AlgebraicNumbers ℂ) '' {g | ∀ p q, Y p q → aeval (Sum.elim p q) g = 0})
    (by rintro _ ⟨g, -, rfl⟩ μ; rw [coeff_map]; exact mem_algebraicClosure_iff.1 (g.coeff μ).2) fun p => by
      refine Set.Countable.mono (s₂ := {q | Y p q}) (fun q h => cl p q fun g hg => (ev _ g).symm.trans (h _ ⟨g, hg, rfl⟩)) ?_
      obtain e | ⟨q₀, y₀⟩ := {q | Y p q}.eq_empty_or_nonempty
      · exact e ▸ Set.countable_empty
      obtain ⟨x, hx, s, s0, rfl⟩ := (im p q₀ y₀).1
      refine ((cn x hx).image (F (s • θ x))).mono fun q y => ?_
      obtain ⟨x', hx', b⟩ := (im _ q y).2
      have e : ∀ j, θ' x' j / θ' x' c₁ = q (some j) := fun j => (core_arithmetic_eq_lem_20128 b j c₁).symm.trans (by
        rw [Function.comp, Function.comp, y.1, div_one])
      obtain ⟨s', s1, b⟩ := b
      have := y.2.2.smul (s * s')⁻¹
      rw [b, matrix_linear_eq_lem_13994, inv_smul_smul₀ (mul_ne_zero s0 s1)] at this
      refine ⟨x', ⟨hx', this⟩, funext ?_⟩
      rintro (_ | j)
      · simp only [F, e, Option.elim]
        exact (eq_inv_of_mul_eq_one_left y.2.1).symm
      · exact e j
  refine ⟨c, fun τ h k η a1 a2 a3 polynomial_rings_le_lem_1128 matrix_linear_le_lem_842 h0 ⟨s, s0, hs⟩ => ?_⟩
  have y : Y (s • θ (π τ)) (F (s • θ (π τ)) (π' τ)) := by
    refine ⟨div_self a2, inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero s0 a1) (Finset.prod_ne_zero_iff.2 fun i hi =>
      mul_ne_zero s0 (Finset.prod_ne_zero_iff.1 a3 i hi))) (Finset.prod_ne_zero_iff.2 fun i hi =>
        div_ne_zero (Finset.prod_ne_zero_iff.1 polynomial_rings_le_lem_1128 i hi) a2)), ?_⟩
    rw [show F (s • θ (π τ)) (π' τ) ∘ some = (θ' (π' τ) c₁)⁻¹ • θ' (π' τ) from funext fun j => div_eq_inv_mul _ _, matrix_linear_eq_lem_13994]
    exact ArtinGaloisNs2926.smul (fun k P _ b => by simpa only [← hφ] using b τ h) _
  obtain ⟨k', s', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402⟩ := hc _ _ k 1 η (by rintro _ ⟨g, hg, rfl⟩; exact (ev _ g).trans (hg _ _ y)) matrix_linear_le_lem_842
    one_ne_zero h0 (by
      rintro (_ | i) <;> rw [one_mul]
      · exact ⟨one_mem k, isIntegral_one, fun σ => by simpa using h0⟩
      · exact hs i)
  refine ⟨k', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, s' / θ' (π' τ) c₁, div_ne_zero polynomial_rings_exists_lem_690 a2, fun j => ?_⟩
  rw [div_mul_comm, mul_comm]
  exact core_arithmetic_le_lem_4402 (some (some j))

theorem matrix_linear_prop_of_matrix_lem (fib : MvpolyPolyIdealStruct148) [Fintype κ] [Fintype κ'] (m : MatrixLinearNs2372.F.ArtinGaloisNs80 X₁ θ 𝒯) (m' : MatrixLinearNs2372.F.ArtinGaloisNs80 X₂ θ' h_step_hyp_59978)
    (hW : ∀ τ ∈ W, π τ ∈ X₁ ∧ π' τ ∈ X₂) (polynomial_rings_prop_lem_664 : MatrixLinearNs2372.F.IsMvpolyPolySubmoduleEqZeroPred (fun τ => sumDef_8 (θ (π τ)) (θ' (π' τ))) AlgebraicNumbers W)
    (cn : ∀ x ∈ X₁, {x' ∈ X₂ | ArtinGaloisNs2926 (fun τ => sumDef_8 (θ (π τ)) (θ' (π' τ))) W (sumDef_8 (θ x) (θ' x'))}.Countable) :
    ∃ c : ℕ, ∀ τ ∈ W, ∀ (k : CoreArithmeticNs2402) η, FiniteDimensional ℚ k → 0 ≤ η → CoreArithmeticNs1650 k η (θ (π τ)) →
      ∃ k' : CoreArithmeticNs2402, k ≤ k' ∧ FiniteDimensional ℚ k' ∧ finrank ℚ k' ≤ c * finrank ℚ k ∧ CoreArithmeticNs1650 k' (c * (η + 1)) (θ' (π' τ)) := by
  choose c hc using fun t : κ × κ' × 𝒯 × h_step_hyp_59978 => artin_galois_eq_lem_7100 fib m m' hW polynomial_rings_prop_lem_664 cn t.1 t.2.1 t.2.2.1 t.2.2.2
  refine ⟨Finset.univ.sup c, fun τ h k η matrix_linear_le_lem_842 h0 hs => ?_⟩
  obtain ⟨c₀, a1⟩ := Function.ne_iff.1 (m.ne _ (hW τ h).1)
  obtain ⟨c₁, a2⟩ := Function.ne_iff.1 (m'.ne _ (hW τ h).2)
  obtain ⟨T, t, a3⟩ := m.polynomial_rings_prop_of_mvpoly_poly_lem_412 _ (hW τ h).1
  obtain ⟨T', t', polynomial_rings_le_lem_1128⟩ := m'.polynomial_rings_prop_of_mvpoly_poly_lem_412 _ (hW τ h).2
  obtain ⟨k', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, s, s0, polynomial_rings_exists_lem_690⟩ := hc (c₀, c₁, ⟨T, t⟩, ⟨T', t'⟩) τ h k η a1 a2 a3 polynomial_rings_le_lem_1128 matrix_linear_le_lem_842 h0 hs
  have l := Finset.le_sup (f := c) (Finset.mem_univ (c₀, c₁, ⟨T, t⟩, ⟨T', t'⟩))
  exact ⟨k', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516.trans (Nat.mul_le_mul_right _ l), s, s0, fun i => ⟨(polynomial_rings_exists_lem_690 i).1, (polynomial_rings_exists_lem_690 i).2.1, fun σ =>
    ((polynomial_rings_exists_lem_690 i).2.2 σ).trans (by gcongr)⟩⟩
end

variable {D D' E : PolynomialRingsNs280} (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n)
theorem matrix_linear_mem_lem_2026 {y : IsPolynomialRingsEqPred490 D.n ℝ} {a : IsPolynomialRingsEqPred490 D.n ℚ} (e : CoreArithmeticNs3214 D y a) : a ∈ D.cen (D.submoduleDef_14 y) := matrix_linear_iff_lem_1120.2 fun x hx => by
  have s : D.Sub (LinearMap.ker (ad D.L ℚ a).mulVecLin) := fun z (b : ad D.L ℚ a *ᵥ z = 0) w (c : ad D.L ℚ a *ᵥ w = 0) =>
    show ad D.L ℚ a *ᵥ ad D.L ℚ z *ᵥ w = 0 by rw [matrix_linear_eq_lem_128, b, c, sum_eq_zero_lem_176, zero_mulVec, mulVec_zero, add_zero]
  have m : y ∈ matrixLinearDef_666 (LinearMap.ker (ad D.L ℚ a).mulVecLin) := matrix_linear_iff_lem_1258.2 fun φ => show ad D.L ℚ a *ᵥ (φ ∘ y) = 0 by
    rw [matrix_eq_lem_1910, ← submodule_mem_lem_92, show ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 a = 0 from e, neg_eq_zero]
    exact funext fun _ => φ.map_zero
  have l : D.submoduleDef_14 y ≤ LinearMap.ker (ad D.L ℚ a).mulVecLin := sInf_le ⟨s, m⟩
  rw [matrix_eq_lem_1910, show ad D.L ℚ a *ᵥ x = 0 from l hx, neg_zero]

theorem convex_measure_ne_of_zmod_lem_2 (x a : IsPolynomialRingsEqPred490 D.n ℝ) (x' a' : IsPolynomialRingsEqPred490 D'.n ℝ) : card_abs_prod_le_lem e x x' - card_abs_prod_le_lem e a a' = card_abs_prod_le_lem e (x - a) (x' - a') := funext fun i => by
  simp only [card_abs_prod_le_lem, Pi.sub_apply, Function.comp]
  cases e.symm i <;> rfl
theorem matrix_linear_eq_lem_8066 (x : IsPolynomialRingsEqPred490 D.n ℝ) (x' : IsPolynomialRingsEqPred490 D'.n ℝ) : (fun i => card_abs_prod_le_lem e x x' (e (.inl i))) = x := funext fun i => by simp [card_abs_prod_le_lem]
theorem matrix_linear_exists_lem_1056 (x : IsPolynomialRingsEqPred490 D.n ℝ) (x' : IsPolynomialRingsEqPred490 D'.n ℝ) : (fun i => card_abs_prod_le_lem e x x' (e (.inr i))) = x' := funext fun i => by simp [card_abs_prod_le_lem]
theorem abs_eq_lem_1460 (w : IsPolynomialRingsEqPred490 E.n ℝ) : card_abs_prod_le_lem e (fun i => w (e (.inl i))) (fun i => w (e (.inr i))) = w := funext fun i => by
  obtain ⟨i | i, rfl⟩ := e.surjective i <;> simp [card_abs_prod_le_lem]
theorem polynomial_rings_eq_lem_1488 {γ : matrixLinearDef_768 E.n} {a : matrixLinearDef_768 D.n} {b : matrixLinearDef_768 D'.n} (h : γ.1 = matrixLinearDef_486 e a.1 b.1) (x : IsPolynomialRingsEqPred490 D.n ℝ) (x' : IsPolynomialRingsEqPred490 D'.n ℝ) :
    arithmeticAction γ (card_abs_prod_le_lem e x x') = card_abs_prod_le_lem e (arithmeticAction a x) (arithmeticAction b x') := funext fun i => by
  obtain ⟨i | i, rfl⟩ := e.surjective i <;> simp [arithmeticAction, h, matrixLinearDef_486, card_abs_prod_le_lem, mulVec, dotProduct, ← e.sum_comp]

variable {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {z : IsPolynomialRingsEqPred490 D'.n ℝ}
theorem matrix_linear_prop_lem_2202 (lie : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α) (cen : ad D'.L ℝ z * submoduleMatrixMatrixDef_2 α = 0 ∧ D'.deriv_sum_eq_of_coeff_lem (D'.submoduleDef_14 z) = ⊥)
    {y₁ : IsPolynomialRingsEqPred490 D.n ℝ} (cm : D.CombinatoricsGraphNs366 y₁) (mem : submoduleMatrixMatrixDef_2 α *ᵥ y₁ + z ∈ D'.X) {U : MatrixLinearNs1520 D.n} (convexMeasureDef_126 : D.CoreArithmeticNs236 U y₁) :
    D'.CombinatoricsGraphNs366 (submoduleMatrixMatrixDef_2 α *ᵥ y₁ + z) ∧ PolynomialRingsNs756 D D' U α y₁ (submoduleMatrixMatrixDef_2 α *ᵥ y₁ + z) := by
  have matrix_linear_le_of_matrix_lem_2 : ∀ x x', α *ᵥ ad D.L ℚ x *ᵥ x' = ad D'.L ℚ (α *ᵥ x) *ᵥ α *ᵥ x' := fun x x' => by
    rw [mulVec_mulVec, lie, mulVec_mulVec]
  have hz : ∀ x, CoreArithmeticNs3214 D' z (α *ᵥ x) := fun x => by rw [CoreArithmeticNs3214, ← matrix_eq_lem_1592, mulVec_mulVec, cen.1, zero_mulVec]
  have matrixLinearDef_184 : ∀ a ∈ (D.submoduleDef_14 y₁).map α.mulVecLin ⊔ D'.submoduleDef_14 z, ∀ b ∈ (D.submoduleDef_14 y₁).map α.mulVecLin ⊔ D'.submoduleDef_14 z,
      ad D'.L ℚ a *ᵥ b = 0 := fun a ha b hb => by
    obtain ⟨_, ⟨a, a1, rfl⟩, a', a2, rfl⟩ := Submodule.mem_sup.1 ha
    obtain ⟨_, ⟨b, mvpoly_poly_eq_lem_1986, rfl⟩, b', polynomial_rings_eq_lem_4406, rfl⟩ := Submodule.mem_sup.1 hb
    rw [mulVecLin_apply, mulVecLin_apply, matrix_linear_eq_lem_7480, add_mulVec, mulVec_add, mulVec_add, ← matrix_linear_le_of_matrix_lem_2, matrix_linear_iff_lem_1120.1 (submodule_exists_lem_18.1 cm.2 mvpoly_poly_eq_lem_1986) a a1,
      matrix_eq_lem_1910 _ b', matrix_linear_iff_lem_1120.1 (matrix_linear_mem_lem_2026 (hz a)) b' polynomial_rings_eq_lem_4406, matrix_linear_iff_lem_1120.1 (matrix_linear_mem_lem_2026 (hz b)) a' a2, matrix_linear_iff_lem_1120.1 (submodule_exists_lem_18.1 cen.2 polynomial_rings_eq_lem_4406) a' a2]
    simp
  have l : D'.submoduleDef_14 (submoduleMatrixMatrixDef_2 α *ᵥ y₁ + z) ≤ (D.submoduleDef_14 y₁).map α.mulVecLin ⊔ D'.submoduleDef_14 z := by
    refine sInf_le ⟨fun a ha b hb => ?_, ?_⟩
    · rw [matrixLinearDef_184 a ha b hb]
      exact zero_mem _
    · rw [matrix_linear_eq_lem_5590, submodule_mem_lem_98]
      exact Submodule.add_mem_sup ⟨y₁, (matrix_linear_eq_lem_13516 cm.1).2.2, rfl⟩ (submodule_iff_lem_170.2 fun _ => And.right)
  refine ⟨⟨mem, submodule_exists_lem_18.2 fun b hb => matrix_linear_iff_lem_1120.2 fun a ha => matrixLinearDef_184 a (l ha) b (l hb)⟩, convexMeasureDef_126, mem, fun x _ => ⟨fun x' _ => matrix_linear_le_of_matrix_lem_2 x x', ?_⟩⟩
  rw [matrix_linear_eq_lem_7480, add_mulVec, show ad D'.L ℝ z *ᵥ _ = 0 from hz x, add_zero, matrix_eq_lem_1910, matrix_eq_lem_2154, mulVec_mulVec, ← matrix_eq_lem_2850, ← lie,
    matrix_eq_lem_2850, ← mulVec_mulVec, ← matrix_eq_lem_2154, matrix_eq_lem_1910 (matrix_linear_prop_of_prime_lem_26 x), mulVec_neg, neg_neg]

theorem abs_le_lem_6 (lp : IsMatrixLinearIffPred88) (combinatorics_graph_eq_lem_5482 : MatrixLinearStruct24 e) {U : MatrixLinearNs1520 D.n} {G : MatrixLinearNs1520 E.n} (h_eq_hyp_3632 : ∀ x x', card_abs_prod_le_lem e x x' ∈ matrixLinearDef_666 G ↔ x ∈ matrixLinearDef_666 U ∧ x' = submoduleMatrixMatrixDef_2 α *ᵥ x)
    (y₁ x : IsPolynomialRingsEqPred490 D.n ℝ) : {x' | card_abs_prod_le_lem e x x' ∈ abelian_heights_le_lem_94 (E.core_arithmetic_eq_of_matrix_lem_476 3) (E.submoduleAbsDef G (card_abs_prod_le_lem e y₁ (submoduleMatrixMatrixDef_2 α *ᵥ y₁ + z)))}.Countable := by
  have : ∀ n, Countable (matrixLinearDef_768 n) := fun n =>
    have : Countable (CoreArithmeticNs1920 n ℤ) := inferInstanceAs (Countable (Fin n → Fin n → ℤ))
    Units.val_injective.countable
  refine (Set.countable_range fun g : matrixLinearDef_768 D.n × matrixLinearDef_768 D'.n => arithmeticAction g.2 (submoduleMatrixMatrixDef_2 α *ᵥ arithmeticAction g.1 x + z)).mono ?_
  rintro x' ⟨γ, hγ, w, ⟨-, hw⟩, g⟩
  obtain ⟨a, -, b, -, g'⟩ := ((lp D D' E e combinatorics_graph_eq_lem_5482).1 3 γ dvd_rfl).1 hγ
  obtain ⟨w, w', rfl⟩ : ∃ a b, card_abs_prod_le_lem e a b = w := ⟨_, _, abs_eq_lem_1460 e w⟩
  rw [convex_measure_ne_of_zmod_lem_2, h_eq_hyp_3632, mulVec_sub, sub_eq_iff_eq_add, ← add_assoc, sub_add_cancel] at hw
  rw [polynomial_rings_eq_lem_1488 e g', hw.2] at g
  have g1 := congrArg (fun w i => w (e (.inl i))) g
  have g2 := congrArg (fun w i => w (e (.inr i))) g
  simp only [matrix_linear_eq_lem_8066, matrix_linear_exists_lem_1056] at g1 g2
  refine ⟨(a⁻¹, b), ?_⟩
  simp only [g1, g2, ← WittSubspaceNs26.core_arithmetic_eq_lem_24950, inv_mul_cancel, WittSubspaceNs26.core_arithmetic_eq_lem_248]

theorem matrix_linear_eq_lem_4058 {κ κ' : Type} (θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) (θ' : IsPolynomialRingsEqPred490 D'.n ℝ → κ' → ℂ) :
    artin_galois_exists_lem_240 e θ θ' = fun w => sumDef_8 (θ fun i => w (e (.inl i))) (θ' fun i => w (e (.inr i))) := rfl

end PureShimura.Top.MatrixLinearNs1066
