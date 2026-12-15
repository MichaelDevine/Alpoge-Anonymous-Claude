import Proofs.ArtinGalois.UniformBoundsSubmodule248
import Proofs.PolynomialRings.UniformBoundsCoreArithmeticNs812
import Proofs.MatrixLinear.PolynomialRingsNs818ExistsMvpolyPoly
import Proofs.PolynomialRings.WMatrixDetProd
set_option autoImplicit false
noncomputable section
namespace UniformPoints2.ArtinGaloisNs2448.C
open Set UniformBounds Filter
open ArtinGaloisNs3042 (Over)
open MatrixLinearNs2160.MatrixLinearNs718.J (IsDerivExistsPred14)
open MatrixLinearNs2160.Val (Top matrix_linear_iff_lem_1166)
open UniformPoints2.CoreArithmeticNs3826.W (val_iff_lem_160 polynomial_rings_ne_zero_lem_414)
variable {k K σ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ]

theorem IsMvpolyPolyCardExistsPred10 (z : σ → K) {a : K} (m : a ∈ Algebra.adjoin k (range z)) : ∀ᶠ c : ℕ in atTop, ∀ O, Over k O → O.valuation a ≤ ht z O ^ c := by
  induction m using Algebra.adjoin_induction with
  | mem x h =>
    obtain ⟨i, rfl⟩ := h
    exact (eventually_ne_atTop 0).mono fun c n O _ => (val_le_lem_190 z O i).trans (le_self_pow₀ (artin_galois_le_lem_100 z O) n)
  | algebraMap r => exact .of_forall fun c O o => ((O.valuation_le_one_iff _).2 (o r)).trans (one_le_pow₀ (artin_galois_le_lem_100 z O))
  | add x y _ _ p q => exact (p.and q).mono fun c h O o => O.valuation.map_add_le (h.1 O o) (h.2 O o)
  | mul x y _ _ p q =>
    obtain ⟨c, h⟩ := (p.and q).exists
    exact (eventually_ge_atTop (c + c)).mono fun c' l O o => by
      rw [map_mul]
      exact (mul_le_mul' (h.1 O o) (h.2 O o)).trans ((pow_add _ _ _).ge.trans (pow_le_pow_right₀ (artin_galois_le_lem_100 z O) l))

theorem matrixLinearDef_510 {z : σ → K} (b : IsTranscendenceBasis k z) (τ : K) : ∀ᶠ c : ℕ in atTop, ∃ φ ≠ (0 : K), ∀ O, Over k O → O.valuation φ * ht ![τ] O ≤ ht z O ^ c := by
  obtain ⟨p, p0, e⟩ := b.isAlgebraic.isAlgebraic τ
  filter_upwards [(eventually_all_finset (Finset.range (p.natDegree + 1))).2 fun i _ => IsMvpolyPolyCardExistsPred10 z (p.coeff i).2] with c h
  refine ⟨p.leadingCoeff, fun q => Polynomial.leadingCoeff_ne_zero.2 p0 (Subtype.ext q), fun O o => ?_⟩
  rcases le_total (O.valuation τ) 1 with l | l
  · exact (mul_le_of_le_one_right' (val_iff_lem_104 le_rfl (by simpa using l))).trans (h _ (Finset.self_mem_range_succ _) O o)
  refine (mul_le_mul' le_rfl (val_iff_lem_104 l (by simp))).trans (le_of_mul_le_mul_right ?_ (pow_pos (zero_lt_one.trans_le l) p.natDegree))
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, add_eq_zero_iff_eq_neg] at e
  rw [mul_right_comm, ← map_pow, ← map_mul, ← O.valuation.map_neg, ← map_mul]
  refine (congrArg (fun x => O.valuation (x * τ)) e).ge.trans ?_
  rw [Finset.sum_mul]
  refine O.valuation.map_sum_le fun i n => ?_
  rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc, ← pow_succ, map_mul, map_pow, map_pow]
  exact mul_le_mul' (h i (Finset.mem_range.2 ((Finset.mem_range.1 n).trans (Nat.lt_succ_self _))) O o) (pow_le_pow_right₀ l (Finset.mem_range.1 n))

theorem artin_galois_eventually_lem_134 {O : ValuationSubring K} {l : K} (t : Top O l) {h : σ → K} (n : ∀ i, h i ≠ 0) : ∃ B : ℕ, ∀ i, l ^ B * h i ∈ O ∧ l ^ B / h i ∈ O := by
  have : ∀ y ≠ (0 : K), ∀ᶠ B : ℕ in atTop, l ^ B / y ∈ O := fun y sumDef_200 => (t.2.2 y sumDef_200).elim fun m q => (eventually_ge_atTop m).mono fun B a =>
    (val_iff_lem_160 sumDef_200).2 ((map_pow _ _ _).trans_le ((pow_le_pow_of_le_one zero_le t.2.1.le a).trans q))
  exact (eventually_all.2 fun i => ((this _ (inv_ne_zero (n i))).mono fun B a => by rwa [div_inv_eq_mul] at a).and (this _ (n i))).exists

theorem artin_galois_exists_of_submodule_lem (δ : Derivation k K K) {O : ValuationSubring K} (o : Over k O) {S : Set K} (h : ∀ a ∈ S, a ∈ O ∧ δ a ∈ Algebra.adjoin k S) :
    ∀ a ∈ Algebra.adjoin k S, a ∈ O ∧ δ a ∈ Algebra.adjoin k S := fun a m => by
  induction m using Algebra.adjoin_induction with
  | mem x m => exact h x m
  | algebraMap r => exact ⟨o r, (δ.map_algebraMap r).symm ▸ zero_mem _⟩
  | add x y _ _ p q => exact ⟨add_mem p.1 q.1, map_add δ x y ▸ add_mem p.2 q.2⟩
  | mul x y a b p q => exact ⟨mul_mem p.1 q.1, δ.leibniz x y ▸ add_mem (mul_mem a q.2) (mul_mem b p.2)⟩

theorem has_deriv_eq_lem_26 (δ : Derivation k K K) (h x : K) : h * δ x⁻¹ = -(h * δ x) * x⁻¹ ^ 2 ∧ h * δ x⁻¹ = -(h * δ x / x) * x⁻¹ ^ 1 := by
  rw [δ.leibniz_inv, smul_eq_mul]
  exact ⟨by ring, by ring⟩

theorem core_arithmetic_prop_lem_2 {O : ValuationSubring K} {g π X : K} {m : ℕ} (p : π ≠ 0) (h : O.valuation (g * π ^ (m - m ⌈/⌉ 0) / X) ≤ O.valuation π ^ m) : g / X ∈ O := by
  rw [ceilDiv_zero, Nat.sub_zero, mul_div_right_comm, map_mul, map_pow, mul_le_iff_le_one_left (pow_pos (matrix_linear_iff_lem_1166 p) m)] at h
  exact (O.valuation_le_one_iff _).1 h

theorem flat {O : ValuationSubring K} {g J P : K} {m : ℕ} (j : J ≠ 0) (q : P ∈ O) (h : O.valuation g ≤ 1 * O.valuation J ^ m) : g / (J / P) ^ m ∈ O := by
  rw [div_pow, div_div_eq_mul_div, mul_div_right_comm]
  exact mul_mem ((val_iff_lem_160 (pow_ne_zero m j)).2 (by rwa [map_pow, ← one_mul (_ ^ m)])) (pow_mem q m)

theorem convexMeasureDef_102 {O : ValuationSubring K} {a f Θ X : K} {m : ℕ} (linear_recurrence_eq_lem_96 : f ≠ 0) (l : O.valuation a ≤ O.valuation f) (h : f * Θ ^ m / X ^ m ∈ O) : a / (X / Θ) ^ m ∈ O := by
  have := mul_mem ((val_iff_lem_160 linear_recurrence_eq_lem_96).2 l) h
  rwa [← mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ linear_recurrence_eq_lem_96, ← div_div_eq_mul_div, ← div_pow] at this

theorem matrix_linear_mem_of_mvpoly_poly_lem_134 {O : ValuationSubring K} {f : K} (linear_recurrence_eq_lem_96 : f ≠ 0) : f⁻¹ ∈ O ↔ 1 ≤ O.valuation f := by rw [← one_div, val_iff_lem_160 linear_recurrence_eq_lem_96, map_one]

variable [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K}
theorem tendstoDef_18 {u : σ → K} (h : IsDerivExistsPred14 D u ≠ 0) (j : σ) : u j ≠ 0 := fun e => h (Matrix.det_eq_zero_of_column_eq_zero j fun a => by simp [e])

variable [CharZero k] (fg : ArtinGaloisNs k K) (polynomial_rings_iff_lem_218 : ArtinGaloisNs1316 z D)
include polynomial_rings_iff_lem_218
theorem deriv_val_exists_of_mvpoly_poly_lem : ∃ (y : Fin (Fintype.card σ) → K) (θ : K), IsTranscendenceBasis k y ∧ IntermediateField.adjoin k (insert θ (range y)) = ⊤ := by
  have := polynomial_rings_iff_lem_218.fin
  have := polynomial_rings_iff_lem_218.sum_exists_lem_6
  obtain ⟨θ, h⟩ := Field.exists_primitive_element (IntermediateField.adjoin k (range z)) K
  refine ⟨z ∘ (Fintype.equivFin σ).symm, θ, (isTranscendenceBasis_equiv _).2 polynomial_rings_iff_lem_218.tb, ?_⟩
  rw [(Equiv.surjective _).range_comp, ← union_singleton, ← IntermediateField.adjoin_adjoin_left, h, IntermediateField.restrictScalars_top]
include fg
theorem prime_eventually_lem (val_exists_lem_172 : IsCardValIffPred) (matrixLinearDef_1116 : MvpolyPolyCoeffStruct60) (d2 : IsMatrixLinearExistsPred558) {h w : σ → K} {D' : σ → Derivation k K K} (f' : ArtinGaloisNs1316 h D') {O : ValuationSubring K} {i : σ} (d : IsMvpolyPolyValNeZeroPred k O w i)
    (matrixLinearDef_900 : ∀ a c, O.valuation (h a * D' a c) ≤ O.valuation c) : ∃ π, MatrixLinearNs1134 O π ∧ ∀ m g, ArtinGaloisNs1958 D O m g 1 → O.valuation (g / (IsDerivExistsPred14 D h / ∏ a, h a) ^ m) ≤ O.valuation π ^ m := by
  obtain ⟨IsConvexMeasureLePred102, -, ⟨π, un⟩, up, -⟩ := d2 k K fg σ O w i d
  refine ⟨π, un, fun m g a => ?_⟩
  obtain ⟨ideal_zmod_eventually_lem, ch⟩ := (matrixLinearDef_1116 k K fg σ h f'.tb).2 z D polynomial_rings_iff_lem_218
  rw [(val_exists_lem_172 k K fg σ z D polynomial_rings_iff_lem_218 O IsConvexMeasureLePred102).2.1 _ i m g 1 (up π un) (by rwa [Function.update_self]), one_mul, ch D' f'] at a
  have r := polynomial_rings_ne_zero_lem_414 O (Matrix.of fun a b => D' a (Function.update w i π b)) h _ i (d2 k K fg σ O _ i (up π un)).2.1 fun a b => matrixLinearDef_900 a _
  rw [Function.update_self] at r
  rw [div_eq_mul_inv, ← inv_pow, map_mul, map_pow]
  refine (mul_le_mul' a le_rfl).trans ?_
  rw [← mul_pow, ← map_mul, inv_div, mul_right_comm, mul_div_cancel₀ _ ideal_zmod_eventually_lem]
  exact pow_le_pow_left' r m

theorem matrixLinearDef_886 (artin_galois_eq_lem_7100 : IsPolynomialRingsExistsPred436) {O O₁ : ValuationSubring K} (o : Over k O) (le : O ≤ O₁) (submoduleDef_184 : ∀ b ≠ 0, O₁.valuation b < 1 → Top O b) {m : ℕ} (m0 : 0 < m) {g : K} (matrixLinearDef_936 : g ≠ 0)
    (reg : MatrixLinearRingNs4 k O₁ → ArtinGaloisNs1958 D O₁ m g 1) {h : σ → K} (ideal_zmod_eventually_lem : IsDerivExistsPred14 D h ≠ 0) (l : O₁.valuation (g / (IsDerivExistsPred14 D h / ∏ a, h a) ^ m) < 1) :
    ∃ (ε : K) (h : σ → K), IsDerivExistsPred14 D h ≠ 0 ∧ Top O ε ∧ g / (ε * (IsDerivExistsPred14 D h / ∏ a, h a)) ^ m ∈ O := by
  have nz : ∀ {h : σ → K}, IsDerivExistsPred14 D h ≠ 0 → IsDerivExistsPred14 D h / ∏ a, h a ≠ 0 := fun j => div_ne_zero j (Finset.prod_ne_zero_iff.2 fun a _ => tendstoDef_18 j a)
  by_cases q : ∃ π, MatrixLinearNs1134 O₁ π
  swap
  · obtain ⟨a, a0, a1, a2⟩ := MatrixLinearNs176.PolynomialRingsNs818.artin_galois_exists_lem_8 O₁ (fun π p0 p1 => by_contra fun n => q ⟨π, p0, p1, fun a b => not_lt.1 fun c => n ⟨a, b, c⟩⟩) (m + 1)
      (div_ne_zero matrixLinearDef_936 (pow_ne_zero _ (nz ideal_zmod_eventually_lem))) l
    refine ⟨a, h, ideal_zmod_eventually_lem, submoduleDef_184 a a0 a1, (O.valuation_le_one_iff _).1 (submoduleDef_184 _ (div_ne_zero matrixLinearDef_936 (pow_ne_zero _ (mul_ne_zero a0 (nz ideal_zmod_eventually_lem)))) (lt_of_le_of_lt ?_ a1)).2.1.le⟩
    rwa [mul_pow, mul_comm, ← div_div, map_div₀, map_pow, div_le_iff₀ (pow_pos (matrix_linear_iff_lem_1166 a0) m), ← pow_succ']
  obtain ⟨π, p0, p1, p2⟩ := q
  have o₁ : Over k O₁ := fun c => le (o c)
  obtain ⟨u, hu, b⟩ := reg ⟨MatrixLinearNs176.PolynomialRingsNs818.val_exists_of_mvpoly_poly_lem O₁ (π := ⟨π, (O₁.valuation_le_one_iff _).1 p1.le⟩) (fun e => p0 (congrArg Subtype.val e)) ((O₁.valuation_lt_one_iff _).2 p1) fun x x0 => by
    have x0 : (x : K) ≠ 0 := fun e => x0 (Subtype.ext e)
    obtain ⟨M, c⟩ := (submoduleDef_184 π p0 p1).2.2 x x0
    exact MatrixLinearNs176.PolynomialRingsNs818.tensorPower O₁ p0 p2 M x x.2 ((map_pow _ _ _).ge.trans ((val_iff_lem_160 x0).1 (le ((val_iff_lem_160 x0).2 ((map_pow _ _ _).trans_le c))))), o₁⟩
  obtain ⟨n, e, h, δ, c, he, ideal_zmod_eventually_lem, s⟩ := artin_galois_eq_lem_7100 k K fg σ z D polynomial_rings_iff_lem_218 O₁ o₁ π p0 u hu
  have e1 : ∀ j, O₁.valuation (e j) ≤ 1 := fun j => (O₁.valuation_le_one_iff _).2 (he j)
  have PolynomialRingsNs1206 : ∏ j, e j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => c.ne.2 j
  have CoreArithmeticNs3744 : O₁.valuation (∏ j, e j) < 1 := by
    rw [map_prod]
    refine (Finset.prod_le_one fun j _ => e1 j).lt_of_ne fun q => p1.ne ?_
    rw [c.mon.1, map_prod]
    exact Finset.prod_eq_one fun j a => by rw [map_zpow₀, (Finset.prod_eq_one_iff_of_le_one fun j _ => e1 j).1 q j a, one_zpow]
  rw [matrixLinearDef_900, mul_div_assoc, val_iff_lem_160 (mul_ne_zero PolynomialRingsNs1206 (nz ideal_zmod_eventually_lem))] at s
  have x0 := pow_ne_zero m (mul_ne_zero PolynomialRingsNs1206 (nz ideal_zmod_eventually_lem))
  have x1 := (O₁.valuation_le_one_iff _).2 ((val_iff_lem_160 x0).2 (b.trans (by rw [one_mul, map_pow]; exact pow_le_pow_left' s m)))
  rcases O.mem_or_inv_mem (g / ((∏ j, e j) * (IsDerivExistsPred14 D h / ∏ a, h a)) ^ m) with t | t
  · exact ⟨_, h, ideal_zmod_eventually_lem, submoduleDef_184 _ PolynomialRingsNs1206 CoreArithmeticNs3744, t⟩
  refine ⟨_, h, ideal_zmod_eventually_lem, submoduleDef_184 _ (mul_ne_zero PolynomialRingsNs1206 (div_ne_zero matrixLinearDef_936 x0)) (by rw [map_mul]; exact (mul_le_of_le_one_right' x1).trans_lt CoreArithmeticNs3744), ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero m0.ne'
  rw [mul_right_comm, mul_pow, ← div_div, pow_succ (_ / _), div_mul_cancel_right₀ (div_ne_zero matrixLinearDef_936 x0), ← inv_pow]
  exact pow_mem t m
end UniformPoints2.ArtinGaloisNs2448.C
