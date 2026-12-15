import Proofs.CombinatoricsGraph.MatrixLinearNs1270CombinatoricsGraphIff
import Proofs.MatrixLinear.MatrixLinearNs1270MatrixLinearEqPart3
import Proofs.MatrixLinear.MatrixLinearNs1270ArtinGaloisExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1270
open Matrix Complex PureShimura.L PureShimura.BinaryPolynomial Polynomial
open Lie (matrix_linear_le_of_matrix_lem_2)
open scoped ComplexOrder
def CoreArithmeticNs1070 (c c' : ℕ) (t : ℂ) : Prop := ∃ a : ℕ, a ≤ c' ∧ c * t = a
theorem matrix_linear_eq_lem_6506 {c c' d e : ℕ} {t : ℂ} (h : CoreArithmeticNs1070 c c' (t * d)) (d0 : 0 < d) (d1 : d ≤ e) : CoreArithmeticNs1070 (c * e.factorial) (c' * e.factorial) t := by
  obtain ⟨a, a1, a2⟩ := h
  obtain ⟨j, k⟩ := Nat.dvd_factorial d0 d1
  exact ⟨a * j, Nat.mul_le_mul a1 (k ▸ Nat.le_mul_of_pos_left j d0), by rw [k]; push_cast; linear_combination j * a2⟩
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {c c' : ℕ}
theorem card_prop_of_matrix_lem_4 {s : Matrix ι ι ℂ} (h : ∀ (t : ℂ) v, v ≠ 0 → s *ᵥ v = t • v → CoreArithmeticNs1070 c c' t) (c0 : 0 < c) :
    CoreArithmeticNs1070 c (Fintype.card ι * c') s.trace := by
  have k : ∀ (t : ℂ) v, v ≠ 0 → ((c : ℂ) • s) *ᵥ v = t • v → ∃ a : ℕ, a ≤ c' ∧ (a : ℂ) = t := fun t v v0 e => by
    have linear_recurrence_eq_lem_96 : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 c0.ne'
    obtain ⟨l, rfl⟩ : ∃ l, t = c * l := ⟨_, (mul_inv_cancel_left₀ linear_recurrence_eq_lem_96 t).symm⟩
    rw [smul_mulVec, mul_smul] at e
    exact (h l v v0 (smul_right_injective _ linear_recurrence_eq_lem_96 e)).imp fun a b => ⟨b.1, b.2.symm⟩
  obtain ⟨a, e⟩ := schemes_curves_prop_of_submodule_lem_2 (Nat.castRingHom ℂ).rangeS.toAddSubmonoid fun t v a b => (k t v a b).imp fun _ c => c.2
  have := artin_galois_le_lem_1308 (r := c') fun t v a b => by obtain ⟨a', b', rfl⟩ := k t v a b; simpa using b'
  replace e : (a : ℂ) = _ := e
  rw [← e, Complex.norm_natCast] at this
  exact ⟨a, by exact_mod_cast this, by rw [e, trace_smul, smul_eq_mul]⟩
theorem polynomial_rings_eventually_lem_74 {x : Matrix ι ι ℚ} (h : ∀ (t : ℂ) v, v ≠ 0 → injDef_100 ℂ x *ᵥ v = t • v → CoreArithmeticNs1070 c c' t) (c0 : 0 < c)
    (n : ∀ w : Matrix ι ι ℚ, x * (x * w) = 0 → x * w = 0) (Γ : Subring ℚ) (m : x ∈ Γ.matrix)
    (u : ∀ a : ℕ, a ≤ c' → (a : ℚ)⁻¹ ∈ Γ) : ∃ y ∈ Γ.matrix, y ∈ Algebra.adjoin ℚ {x} ∧ x * (1 - y * x) = 0 := by
  let S : Submonoid ℚ[X] :=
    { carrier := {p | ∃ y ∈ Γ.matrix, y ∈ Algebra.adjoin ℚ {x} ∧ aeval x p = 1 - y * x}
      one_mem' := ⟨0, zero_mem _, zero_mem _, by simp⟩
      mul_mem' := fun ⟨y, a, b, e⟩ ⟨y', a', b', e'⟩ => ⟨y + y' - y * x * y', sub_mem (add_mem a a') (mul_mem (mul_mem a m) a'),
        sub_mem (add_mem b b') (mul_mem (mul_mem b (Algebra.self_mem_adjoin_singleton _ _)) b'), by
          rw [map_mul, e, e']; noncomm_ring⟩ }
  obtain ⟨p, p1, p2⟩ : ∃ p ∈ S, ∀ t, CoreArithmeticNs1070 c c' t → aeval t (X * p) = 0 := by
    refine ⟨∏ a ∈ Finset.range (c' + 1), (1 - C ((c : ℚ) * (a : ℚ)⁻¹) * X), S.prod_mem fun a k =>
      ⟨algebraMap ℚ _ ((c : ℚ) * (a : ℚ)⁻¹), fun i j => ?_, algebraMap_mem _ _, by rw [map_sub, map_mul, aeval_C, aeval_X, map_one]⟩,
      fun t ⟨a, a1, a2⟩ => ?_⟩
    · rw [algebraMap_matrix_apply]; split_ifs
      exacts [Γ.mul_mem (natCast_mem Γ c) (u a (Nat.le_of_lt_succ (Finset.mem_range.1 k))), zero_mem _]
    rw [map_mul, aeval_X, map_prod]
    by_cases z : t = 0
    · rw [z, zero_mul]
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_range.2 (Nat.lt_succ_of_le a1)) ?_)
    have : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 c0.ne'
    simp only [map_sub, map_mul, aeval_C, aeval_X, map_one, map_inv₀, map_natCast, ← a2]; field_simp; ring
  obtain ⟨y, a, b, e⟩ := S.pow_mem p1 (Fintype.card ι)
  refine ⟨y, a, b, ?_⟩
  have := card_eq_zero_lem_26 (X := injDef_100 ℂ x) (p := (X * p).map (algebraMap ℚ ℂ)) fun t v v0 k => by rw [eval_map_algebraMap, p2 t (h t v v0 k)]
  rw [← Polynomial.map_pow, aeval_map_algebraMap] at this
  replace this := (map_eq_zero_iff _ (Matrix.map_injective (algebraMap ℚ ℂ).injective)).1
    ((aeval_algHom_apply (Algebra.ofId ℚ ℂ).mapMatrix x _).symm.trans this)
  rw [mul_pow, map_mul, e, aeval_X_pow] at this
  generalize 1 - y * x = w, Fintype.card ι = k at this
  induction k generalizing w with
  | zero => rw [pow_zero, one_mul] at this; rw [this, mul_zero]
  | succ k ih => exact n w (ih _ (by rw [← mul_assoc, ← pow_succ, this]))
end
variable {D : PolynomialRingsNs280} {y : IsPolynomialRingsEqPred490 D.n ℝ} {U : MatrixLinearNs1520 D.n}
structure SchemesCurvesNs286 (U : MatrixLinearNs1520 D.n) {κ : Type} [Fintype κ] (x x' : κ → IsPolynomialRingsEqPred490 D.n ℂ) : Prop where
  m : ∀ j, x j ∈ core_arithmetic_le_lem U ∧ x' j ∈ core_arithmetic_le_lem U
  e : ∀ a ∈ core_arithmetic_le_lem U, ∑ j, (a ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ x' j) • x j = a ∧ ∑ j, (a ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ x j) • x' j = a
theorem SchemesCurvesNs286.matrix_linear_eq_lem_2540 {κ κ' N : Type} [Fintype κ] [Fintype κ'] [AddCommGroup N] [Module ℂ N] {x x' : κ → IsPolynomialRingsEqPred490 D.n ℂ} {u u' : κ' → IsPolynomialRingsEqPred490 D.n ℂ}
    (f : SchemesCurvesNs286 U x x') (g : SchemesCurvesNs286 U u u') (φ : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] N) {A B : IsPolynomialRingsEqPred490 D.n ℂ → IsPolynomialRingsEqPred490 D.n ℂ}
    (h : ∀ a ∈ core_arithmetic_le_lem U, A a ∈ core_arithmetic_le_lem U ∧ B a ∈ core_arithmetic_le_lem U) (k : ∀ a b, A a ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ b = B b ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ a) :
    ∑ j, φ (A (x j)) (x' j) = ∑ j, φ (u j) (B (u' j)) := by
  have h1 : ∀ j, φ (A (x j)) (x' j) = ∑ l, (A (x j) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ u' l) • φ (u l) (x' j) := fun j => by
    conv_lhs => rw [← (g.e _ (h _ (f.m j).1).1).1]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  have h2 : ∀ l, φ (u l) (B (u' l)) = ∑ j, (A (x j) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ u' l) • φ (u l) (x' j) := fun l => by
    conv_lhs => rw [← (f.e _ (h _ (g.m l).2).2).2]
    simp only [map_sum, map_smul, k]
  simp only [h1, h2]; exact Finset.sum_comm
theorem core_arithmetic_mem_lem_444 (fx : ∀ c : ℂ, (∀ σ : ℂ ≃+* ℂ, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) (t : D.CoreArithmeticNs236 U y) {W : Submodule ℂ (IsPolynomialRingsEqPred490 D.n ℂ)}
    (w : Lie.Sub D.L W) (s : ∀ τ : ℂ ≃+* ℂ, ∀ x ∈ W, τ ∘ x ∈ W) (p : ∀ x ∈ matrixLinearDef_666 U ⊓ D.pp y, mvpoly_poly_eq_lem_10 x ∈ W) : core_arithmetic_le_lem U ≤ W := by
  obtain ⟨U', u⟩ : ∃ U' : MatrixLinearNs1520 D.n, ∀ x, x ∈ U' ↔ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 x) ∈ W :=
    ⟨(W.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _), fun x => by rw [matrix_eq_lem_1794]; rfl⟩
  have d : W ≤ core_arithmetic_le_lem U' := finrank_exists_of_card_abs_lem fx s fun q a => by rw [← matrix_eq_lem_1794] at a ⊢; exact matrix_linear_iff_lem_426.2 (submodule_iff_lem_144 ((u q).2 a))
  refine submodule_le_lem_38 fun x a => (u x).1 (t.2 U' (fun x a z b => (u _).2 ?_) (fun x a => matrix_linear_iff_lem_426.1 (d (p x a))) a)
  rw [← matrix_linear_eq_lem_6016, matrix_eq_lem_2468]; exact w _ ((u x).1 a) _ ((u z).1 b)
def matrixLinearDef_406 (n : ℕ) : IsPolynomialRingsEqPred490 n ℝ →ₗ[ℝ] IsPolynomialRingsEqPred490 n ℂ := ofRealAm.toLinearMap.compLeft _
theorem matrix_linear_mem_of_submodule_lem_202 (d : D.deriv_sum_eq_of_coeff_lem U = U) {M : Type} [AddCommGroup M] [Module ℂ M] (f : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] M) {W : Submodule ℂ M}
    (h : ∀ x ∈ core_arithmetic_le_lem U, ∀ z ∈ core_arithmetic_le_lem U, f (matrix_linear_le_of_matrix_lem_2 D.L ℂ x z) ∈ W) : ∀ x ∈ core_arithmetic_le_lem U, f x ∈ W := fun _ a =>
  submodule_le_lem_38 (W := W.comap f) (fun x b => schemes_curves_le_lem_428 d (matrixLinearDef_406 _) (W := W.comap f)
    (fun x b z c => (congrArg (f · ∈ W) (matrix_eq_lem_2468 x z)).mpr (h _ (matrix_linear_iff_lem_426.2 b) _ (matrix_linear_iff_lem_426.2 c))) _ (submodule_iff_lem_144 b)) a
theorem matrix_linear_eq_lem_844 (t : D.ArtinGaloisNs1668 U y) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] (R : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] Matrix ι κ ℂ)
    (R' : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] Matrix κ ι ℂ) {H : Matrix ι ι ℂ}
    (h : ∀ x ∈ matrixLinearDef_666 U, (R (mvpoly_poly_eq_lem_10 x))ᴴ * H = R' (mvpoly_poly_eq_lem_10 (matrixDef_210 D.L y *ᵥ x))) : ∀ x ∈ core_arithmetic_le_lem U, ∃ z ∈ core_arithmetic_le_lem U, (R x)ᴴ * H = R' z := fun x b => by
  induction b using Submodule.span_induction with
  | mem _ b => obtain ⟨x, b, rfl⟩ := b; exact ⟨_, matrix_linear_iff_lem_426.2 (submodule_ne_zero_lem_10 t _ (submodule_iff_lem_144 b)), h _ (submodule_iff_lem_144 b)⟩
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add _ _ _ _ p q =>
    obtain ⟨Y, p, p'⟩ := p
    obtain ⟨Z, q, q'⟩ := q
    exact ⟨Y + Z, add_mem p q, by rw [map_add, conjTranspose_add, Matrix.add_mul, p', q', map_add]⟩
  | smul c _ _ p =>
    obtain ⟨Y, p, p'⟩ := p
    exact ⟨star c • Y, Submodule.smul_mem _ _ p, by rw [map_smul, conjTranspose_smul, Matrix.smul_mul, p', map_smul]⟩
theorem matrix_linear_eq_lem_6966 (h : y ∈ D.X) (x : IsPolynomialRingsEqPred490 D.n ℝ) : (ad D.L ℝ x)ᵀ * D.exp_norm_exists_lem_6 y = -(D.exp_norm_exists_lem_6 y * ad D.L ℝ (matrixDef_210 D.L y *ᵥ x)) := by
  have h_val_hyp_172 := (complex_analytic_mem_lem_156 h).1
  change _ * -(_ * matrixDef_210 D.L y) = -(-(_ * matrixDef_210 D.L y) * _)
  rw [mul_neg, ← mul_assoc, matrix_linear_eq_lem_290, neg_mul, neg_mul, mul_assoc, mul_assoc, matrix_linear_eq_lem_8440 h_val_hyp_172, mulVec_mulVec, matrix_linear_eq_lem_4560 h_val_hyp_172, one_mulVec]
section
variable (t : D.ArtinGaloisNs1668 U y) (d : D.deriv_sum_eq_of_coeff_lem U = U) {κ : Type} [Fintype κ] {x x' : κ → IsPolynomialRingsEqPred490 D.n ℂ} (f : SchemesCurvesNs286 U x x')
include f
theorem SchemesCurvesNs286.polynomial_rings_dvd_of_mvpoly_poly_lem {a b : IsPolynomialRingsEqPred490 D.n ℂ} (m : a ∈ core_arithmetic_le_lem U) (m' : b ∈ core_arithmetic_le_lem U) (h : ∀ z ∈ core_arithmetic_le_lem U, a ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ z = b ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ z) :
    a = b := by
  rw [← (f.e a m).1, ← (f.e b m').1]; simp only [(f.e b m').1, h _ (f.m _).2]
include t d
theorem matrix_linear_eq_zero_lem_478 {I : Set (IsPolynomialRingsEqPred490 D.n ℂ)} (core_arithmetic_le_lem_4728 : I ⊆ core_arithmetic_le_lem U) (core_arithmetic_le_lem_2850 : ∀ z ∈ core_arithmetic_le_lem U, ∀ a ∈ I, ad D.L ℂ z *ᵥ a ∈ I)
    (core_arithmetic_le_lem_3670 : ∀ a ∈ I, ∀ b ∈ I, ad D.L ℂ a *ᵥ b = 0) {a : IsPolynomialRingsEqPred490 D.n ℂ} (m : a ∈ I) : a = 0 := by
  have p := matrix_linear_eq_of_matrix_lem_72 (complex_analytic_mem_lem_156 t.1).2
  obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := matrix_linear_eq_lem_844 t (matrixDef_478 D.L ℂ) (-LinearMap.mulLeft ℂ (matrixInjDef (D.exp_norm_exists_lem_6 y)) ∘ₗ matrixDef_478 D.L ℂ) (H := matrixInjDef (D.exp_norm_exists_lem_6 y)) (fun x _ => by
    change (ad D.L ℂ _)ᴴ * _ = -(_ * ad D.L ℂ _)
    rw [matrix_eq_lem_400, matrix_eq_lem_400]
    exact (congrArg (· * _) (matrix_eq_lem_2772 (ad D.L ℝ x))).trans (by rw [← map_mul, matrix_linear_eq_lem_6966 t.1, map_neg, map_mul]; rfl)) a (core_arithmetic_le_lem_4728 m)
  change (ad D.L ℂ a)ᴴ * _ = -(_ * ad D.L ℂ b) at polynomial_rings_eq_lem_4406
  change (matrixInjDef (D.exp_norm_exists_lem_6 y)).PosDef at p
  generalize matrixInjDef (D.exp_norm_exists_lem_6 y) = H at p polynomial_rings_eq_lem_4406
  have k : ∀ {A B : CoreArithmeticNs1920 D.n ℂ} {u}, Aᴴ * H = -(H * B) → B *ᵥ A *ᵥ u = 0 → A *ᵥ u = 0 := fun e z => by_contra fun n =>
    (p.dotProduct_mulVec_pos n).ne' (by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, e, neg_mulVec, ← mulVec_mulVec, z]; simp)
  have polynomial_rings_eq_lem_3516 : (ad D.L ℂ b)ᴴ * H = -(H * ad D.L ℂ a) := by
    simpa [p.1.eq, neg_eq_iff_eq_neg] using (congrArg conjTranspose polynomial_rings_eq_lem_4406).symm
  refine f.polynomial_rings_dvd_of_mvpoly_poly_lem (core_arithmetic_le_lem_4728 m) (zero_mem _) fun z c => ?_
  rw [zero_dotProduct]
  refine matrix_linear_mem_of_submodule_lem_202 d ((dotProductBilin ℂ ℂ a) ∘ₗ (matrix_linear_mem_lem_2370 D.L ℂ).mulVecLin) (W := ⊥) (fun z c w _ => ?_) z c
  have : ad D.L ℂ a *ᵥ z = 0 := k polynomial_rings_eq_lem_4406 (k polynomial_rings_eq_lem_3516 (by
    rw [matrix_eq_lem_1910 a z, mulVec_neg, mulVec_neg, core_arithmetic_le_lem_3670 a m _ (core_arithmetic_le_lem_2850 b mvpoly_poly_eq_lem_1986 _ (core_arithmetic_le_lem_2850 z c a m)), neg_zero]))
  change a ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ ad D.L ℂ z *ᵥ w = 0
  rw [← neg_eq_zero, ← matrix_eq_lem_1636, matrix_eq_lem_1910, this]; simp
end
variable (U) in
def MatrixLinearNs1998 : Subalgebra ℂ (CoreArithmeticNs1920 D.n ℂ) where
  carrier := {s | ∀ x ∈ core_arithmetic_le_lem U, s *ᵥ x ∈ core_arithmetic_le_lem U ∧ ∀ z ∈ core_arithmetic_le_lem U, s *ᵥ ad D.L ℂ z *ᵥ x = ad D.L ℂ z *ᵥ s *ᵥ x}
  mul_mem' a b x m := by
    simp only [← mulVec_mulVec]; exact ⟨(a _ (b x m).1).1, fun z c => by rw [(b x m).2 z c, (a _ (b x m).1).2 z c]⟩
  add_mem' a b x m := by
    simp only [add_mulVec, mulVec_add]; exact ⟨add_mem (a x m).1 (b x m).1, fun z c => by rw [(b x m).2 z c, (a x m).2 z c]⟩
  algebraMap_mem' c x m := by
    simp only [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, mulVec_smul]
    exact ⟨Submodule.smul_mem _ _ m, fun _ _ => trivial⟩
theorem matrix_linear_eq_lem_6568 {s : CoreArithmeticNs1920 D.n ℂ} (h : s ∈ MatrixLinearNs1998 U) {x z : IsPolynomialRingsEqPred490 D.n ℂ} (a : x ∈ core_arithmetic_le_lem U) (b : z ∈ core_arithmetic_le_lem U) :
    ad D.L ℂ (s *ᵥ x) *ᵥ z = s *ᵥ ad D.L ℂ x *ᵥ z := by rw [matrix_eq_lem_1910, ← (h x a).2 z b, matrix_eq_lem_1910 x, mulVec_neg]
def IsSubmoduleMatrixCardExistsPred (n : ℕ) := n ^ 5 * n.factorial ^ 2

variable (fx : ∀ c : ℂ, (∀ σ : ℂ ≃+* ℂ, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) (t : D.CoreArithmeticNs236 U y) (d : D.deriv_sum_eq_of_coeff_lem U = U) {a : IsPolynomialRingsEqPred490 D.n ℝ}
  (a1 : a ∈ matrixLinearDef_666 U) (a2 : ∀ x ∈ matrixLinearDef_666 U, ad D.L ℝ a *ᵥ x = ad D.L ℝ y *ᵥ x) {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq ι]
  {x x' : κ → IsPolynomialRingsEqPred490 D.n ℂ} (f : SchemesCurvesNs286 U x x') {R : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] Matrix ι ι ℂ}
  (r : ∀ x ∈ core_arithmetic_le_lem U, ∀ z ∈ core_arithmetic_le_lem U, R (matrix_linear_le_of_matrix_lem_2 D.L ℂ x z) = R x * R z - R z * R x)
include d t r in
theorem polyDef_8 {ν : IsPolynomialRingsEqPred490 D.n ℂ} (m : ν ∈ core_arithmetic_le_lem U) (h : ∀ x ∈ core_arithmetic_le_lem U, matrix_linear_le_of_matrix_lem_2 D.L ℂ ν (matrix_linear_le_of_matrix_lem_2 D.L ℂ ν (matrix_linear_le_of_matrix_lem_2 D.L ℂ ν x)) = matrix_linear_le_of_matrix_lem_2 D.L ℂ ν x) :
    ∃ k : ℕ, k ≤ IsSubmoduleMatrixCardExistsPred (Fintype.card ι) ∧ (Fintype.card ι).factorial ^ 2 * (R ν * R ν).trace = k ∧
      (k = 0 → ∀ (l : ℂ) v, v ≠ 0 → R ν *ᵥ v = l • v → l = 0) := by
  have s := submodule_eq_lem_98 t.1.2.1 ν m
  refine card_ne_zero_lem_32 (𝒴 := R '' core_arithmetic_le_lem U) (matrix_linear_mem_of_submodule_lem_202 d R (fun x b z c => Submodule.subset_span ?_) ν m) ?_
  · exact ⟨_, ⟨x, b, rfl⟩, _, ⟨z, c, rfl⟩, (r x b z c).symm⟩
  · rintro _ ⟨x, b, rfl⟩ _ _ rfl rfl
    rw [← r ν m x b, ← r ν m _ (s x b), ← r ν m _ (s _ (s x b)), h x b]
include fx t a1 a2 in
theorem nu_2 {e : CoreArithmeticNs1920 D.n ℂ} (e1 : e ∈ MatrixLinearNs1998 U) (e2 : e * e = e) {v : IsPolynomialRingsEqPred490 D.n ℂ} (v1 : v ∈ core_arithmetic_le_lem U) (v0 : e *ᵥ v ≠ 0) :
    ∃ ν ∈ core_arithmetic_le_lem U, e *ᵥ ν = ν ∧ (∀ x ∈ core_arithmetic_le_lem U, matrix_linear_le_of_matrix_lem_2 D.L ℂ ν (matrix_linear_le_of_matrix_lem_2 D.L ℂ ν (matrix_linear_le_of_matrix_lem_2 D.L ℂ ν x)) = matrix_linear_le_of_matrix_lem_2 D.L ℂ ν x) ∧
      ∃ x ∈ core_arithmetic_le_lem U, matrix_linear_le_of_matrix_lem_2 D.L ℂ ν x ≠ 0 := by
  have s := submodule_eq_lem_98 t.1.2.1
  have matrix_deriv_coeff_eq_lem := Submodule.smul_mem _ I (matrix_linear_iff_lem_426.2 a1)
  have a3 : ∀ z ∈ core_arithmetic_le_lem U, matrix_linear_le_of_matrix_lem_2 D.L ℂ (I • mvpoly_poly_eq_lem_10 a) z = I • D.artinGaloisDef_152 y *ᵥ z := fun z b => by
    rw [matrix_linear_le_of_matrix_lem_2, matrix_linear_eq_zero_lem_1314, smul_mulVec]
    exact congrArg _ (submodule_le_lem_38 (W := LinearMap.eqLocus (ad D.L ℂ (mvpoly_poly_eq_lem_10 a)).mulVecLin (D.artinGaloisDef_152 y).mulVecLin)
      (fun x b => (matrix_eq_lem_2468 _ _).symm.trans ((congrArg mvpoly_poly_eq_lem_10 (a2 _ (submodule_iff_lem_144 b))).trans (matrix_eq_lem_2468 _ _))) b)
  have matrix_linear_eq_lem_12938 : ∀ x ∈ core_arithmetic_le_lem U, matrix_linear_le_of_matrix_lem_2 D.L ℂ (I • mvpoly_poly_eq_lem_10 a) (matrix_linear_le_of_matrix_lem_2 D.L ℂ (I • mvpoly_poly_eq_lem_10 a) (matrix_linear_le_of_matrix_lem_2 D.L ℂ (I • mvpoly_poly_eq_lem_10 a) x)) = matrix_linear_le_of_matrix_lem_2 D.L ℂ (I • mvpoly_poly_eq_lem_10 a) x := fun x b => by
    rw [a3 _ (s _ matrix_deriv_coeff_eq_lem _ (s _ matrix_deriv_coeff_eq_lem x b)), a3 _ (s _ matrix_deriv_coeff_eq_lem x b), a3 x b, mulVec_smul, mulVec_smul, mulVec_smul, mulVec_mulVec,
      mulVec_mulVec, ← pow_three', PolynomialRingsNs280.artinGaloisDef_152, matrix_linear_eq_lem_2648 (complex_analytic_mem_lem_156 t.1.1), neg_mulVec]
    match_scalars; linear_combination -I * I_mul_I
  generalize I • mvpoly_poly_eq_lem_10 a = μ at matrix_deriv_coeff_eq_lem a3 matrix_linear_eq_lem_12938
  by_contra! z
  replace z : ∀ τ : ℂ ≃+* ℂ, ∀ x ∈ core_arithmetic_le_lem U, e *ᵥ (τ ∘ matrix_linear_le_of_matrix_lem_2 D.L ℂ μ x) = 0 := fun τ x b => by
    have m := matrix_linear_mem_lem_378 τ matrix_deriv_coeff_eq_lem
    rw [matrix_linear_eq_lem_9224, matrix_linear_le_of_matrix_lem_2, ← matrix_linear_eq_lem_6568 e1 m (matrix_linear_mem_lem_378 τ b)]
    refine z _ (e1 _ m).1 (by rw [mulVec_mulVec, e2]) (fun x b => ?_) _ (matrix_linear_mem_lem_378 τ b)
    have := congrArg (τ ∘ ·) (matrix_linear_eq_lem_12938 _ (matrix_linear_mem_lem_378 τ.symm b))
    simp only [matrix_linear_eq_lem_9224, show τ ∘ τ.symm ∘ x = x from funext fun _ => τ.apply_symm_apply _] at this
    have k : ∀ x ∈ core_arithmetic_le_lem U, matrix_linear_le_of_matrix_lem_2 D.L ℂ (e *ᵥ (τ ∘ μ)) (e *ᵥ x) = e *ᵥ matrix_linear_le_of_matrix_lem_2 D.L ℂ (τ ∘ μ) x := fun x b => by
      rw [matrix_linear_le_of_matrix_lem_2, matrix_linear_le_of_matrix_lem_2, matrix_linear_eq_lem_6568 e1 m (e1 x b).1, ← (e1 x b).2 _ m, mulVec_mulVec, e2]
    rw [show matrix_linear_le_of_matrix_lem_2 D.L ℂ _ x = e *ᵥ matrix_linear_le_of_matrix_lem_2 D.L ℂ (τ ∘ μ) x from matrix_linear_eq_lem_6568 e1 m b, k _ (s _ m x b), k _ (s _ m _ (s _ m x b)), this]
  let K : Submodule ℂ (IsPolynomialRingsEqPred490 D.n ℂ) :=
    { carrier := {x | x ∈ core_arithmetic_le_lem U ∧ ∀ τ : ℂ ≃+* ℂ, e *ᵥ (τ ∘ x) = 0}
      zero_mem' := ⟨zero_mem _, fun τ => by rw [show τ ∘ (0 : IsPolynomialRingsEqPred490 D.n ℂ) = 0 from funext fun _ => map_zero τ, mulVec_zero]⟩
      add_mem' := fun {x z} a b => ⟨add_mem a.1 b.1, fun τ => by
        rw [show τ ∘ (x + z) = τ ∘ x + τ ∘ z from funext fun _ => map_add τ _ _, mulVec_add, a.2, b.2, add_zero]⟩
      smul_mem' := fun c x a => ⟨Submodule.smul_mem _ _ a.1, fun τ => by
        rw [show τ ∘ (c • x) = τ c • τ ∘ x from funext fun _ => map_mul τ _ _, mulVec_smul, a.2, smul_zero]⟩ }
  refine v0 ((core_arithmetic_mem_lem_444 fx t (W := K) (fun x b w c => ⟨s x b.1 w c.1, fun τ => ?_⟩)
    (fun τ x b => ⟨matrix_linear_mem_lem_378 τ b.1, fun τ' => b.2 (τ.trans τ')⟩) (fun x b => ⟨matrix_linear_iff_lem_426.2 b.1, fun τ => ?_⟩) v1).2 (.refl ℂ))
  · rw [matrix_linear_eq_lem_9224, matrix_linear_le_of_matrix_lem_2, (e1 _ (matrix_linear_mem_lem_378 τ c.1)).2 _ (matrix_linear_mem_lem_378 τ b.1), c.2, mulVec_zero]
  · have o := Submodule.smul_mem _ I (matrix_linear_iff_lem_426.2 (matrix_linear_mem_of_submodule_lem_232 t.1.2.2 x b.1))
    rw [← z τ _ o, a3 _ o, mulVec_smul, PolynomialRingsNs280.artinGaloisDef_152, matrix_eq_lem_400, ← matrix_linear_eq_of_matrix_lem_1158, matrix_linear_eq_lem_10982 t.1.1 b.2, smul_smul, I_mul_I,
      show mvpoly_poly_eq_lem_10 (-x) = -mvpoly_poly_eq_lem_10 x from funext fun _ => ofReal_neg _, neg_smul_neg, one_smul]
include fx t d a1 a2 f r
theorem polynomial_rings_le_lem_176 : CoreArithmeticNs1070 ((Fintype.card ι).factorial ^ 2 * (IsSubmoduleMatrixCardExistsPred D.n).factorial)
    (D.n * (IsSubmoduleMatrixCardExistsPred (Fintype.card ι) * D.n.factorial ^ 2 * (IsSubmoduleMatrixCardExistsPred D.n).factorial)) (∑ j, R (x j) * R (x' j)).trace := by
  have artin_galois_le_lem_2234 := submodule_eq_lem_98 t.1.2.1
  obtain ⟨s, s1, s2⟩ : ∃ s : CoreArithmeticNs1920 D.n ℂ, (∀ v, s *ᵥ v = ∑ j, (R (x j) * R v).trace • x' j) ∧
      s.trace = (∑ j, R (x j) * R (x' j)).trace := ⟨LinearMap.toMatrix' (∑ j, (traceLinearMap ι ℂ ℂ ∘ₗ
        LinearMap.mulLeft ℂ (R (x j)) ∘ₗ R).smulRight (x' j)), fun v => by
      rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; simp, by
      rw [← Matrix.trace_toLin'_eq, Matrix.toLin'_toMatrix']; simp [LinearMap.trace_smulRight]⟩
  have matrix_linear_le_lem_2338 : ∀ v, s *ᵥ v ∈ core_arithmetic_le_lem U := fun v => s1 v ▸ sum_mem fun j _ => Submodule.smul_mem _ _ (f.m j).2
  have sk : ∀ v, ∀ z ∈ core_arithmetic_le_lem U, (s *ᵥ v) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ z = (R z * R v).trace := fun v z c => by
    conv_rhs => rw [← (f.e z c).1]
    simp only [s1, sum_dotProduct, smul_dotProduct, map_sum, map_smul, Finset.sum_mul, smul_mul_assoc, trace_sum, trace_smul,
      smul_eq_mul, matrix_linear_eq_lem_2948 z, mul_comm (trace _)]
  have sc : s ∈ MatrixLinearNs1998 U := fun v b => ⟨matrix_linear_le_lem_2338 v, fun z c => f.polynomial_rings_dvd_of_mvpoly_poly_lem (matrix_linear_le_lem_2338 _) (artin_galois_le_lem_2234 z c _ (matrix_linear_le_lem_2338 v)) fun w e => by
    rw [sk _ w e, matrix_eq_lem_1636, sk v (ad D.L ℂ z *ᵥ w) (artin_galois_le_lem_2234 z c w e), show R (_ *ᵥ v) = _ from r z c v b, show R (_ *ᵥ w) = _ from r z c w e,
      ← matrix_sum_eq_zero_lem, ← trace_neg, ← neg_mul, neg_sub]⟩
  rw [← s2]
  simpa only [Fintype.card_fin] using card_prop_of_matrix_lem_4 (s := s) (c := (Fintype.card ι).factorial ^ 2 * (IsSubmoduleMatrixCardExistsPred D.n).factorial)
    (c' := IsSubmoduleMatrixCardExistsPred (Fintype.card ι) * D.n.factorial ^ 2 * (IsSubmoduleMatrixCardExistsPred D.n).factorial) (fun l v v0 h => by
    by_cases convexMeasureDef_642 : l = 0
    · exact ⟨0, Nat.zero_le _, by simp [convexMeasureDef_642]⟩
    have v1 : v ∈ core_arithmetic_le_lem U := (Submodule.smul_mem_iff _ convexMeasureDef_642).1 (h ▸ matrix_linear_le_lem_2338 v)
    have n1 := sub_mem sc ((MatrixLinearNs1998 U).smul_mem (one_mem _) l)
    have polynomial_rings_not_lem_24 : ∀ v, (s - l • 1) *ᵥ v = 0 ↔ s *ᵥ v = l • v := fun v => by rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
    generalize s - l • 1 = n at n1 polynomial_rings_not_lem_24
    obtain ⟨e, e1, e2, matrix_linear_eq_lem_9940, w, -, matrix_linear_eq_lem_662⟩ := submoduleDef_50 n
    replace e1 : e ∈ MatrixLinearNs1998 U := Algebra.adjoin_le (Set.singleton_subset_iff.2 n1) e1
    obtain ⟨ν, m, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, u, u1, core_arithmetic_eq_lem_20322⟩ := nu_2 fx t a1 a2 e1 e2 v1 (by
      rwa [eq_sub_of_add_eq' (eq_sub_iff_add_eq.1 matrix_linear_eq_lem_662), sub_mulVec, one_mulVec, ← mulVec_mulVec, (polynomial_rings_not_lem_24 v).2 h, mulVec_zero, sub_zero])
    have convexMeasureDef_106 : ∀ k, (∀ v ∈ core_arithmetic_le_lem U, (n ^ (k + 1) * e) *ᵥ v = 0) → n *ᵥ ν = 0 := fun k => by
      induction k with
      | zero => exact fun z => by rw [← linear_recurrence_eq_lem_486, mulVec_mulVec, ← z ν m, zero_add, pow_one]
      | succ k ih =>
        have o := mul_mem (pow_mem n1 (k + 1)) e1
        refine fun z => ih fun v b => matrix_linear_eq_zero_lem_478 t.1 d f (I := (n ^ (k + 1) * e).mulVec '' core_arithmetic_le_lem U) ?_ ?_ ?_ ⟨v, b, rfl⟩
        · rintro _ ⟨v, b, rfl⟩; exact (o v b).1
        · rintro w c _ ⟨v, b, rfl⟩; exact ⟨_, artin_galois_le_lem_2234 w c v b, (o v b).2 w c⟩
        · rintro _ ⟨v, b, rfl⟩ _ ⟨w, c, rfl⟩
          have o' := (mul_mem (pow_mem n1 k) e1 v b).1
          nth_rw 1 [pow_succ']
          rw [mul_assoc, ← mulVec_mulVec v n, matrix_linear_eq_lem_6568 n1 o' (o w c).1, (n1 _ (o w c).1).2 _ o', mulVec_mulVec w n, ← mul_assoc,
            ← pow_succ', z w c, mulVec_zero]
    obtain ⟨i, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, -⟩ := polyDef_8 t d r m linear_recurrence_eq_lem_500
    obtain ⟨j, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68⟩ := polyDef_8 t d (R := matrixDef_478 D.L ℂ) (fun x _ z _ => matrix_linear_eq_lem_4996 x z) m linear_recurrence_eq_lem_500
    rw [Fintype.card_fin] at mvpolyPolyDef_950 core_arithmetic_eq_lem_9840
    refine matrix_linear_eq_lem_6506 ⟨i * D.n.factorial ^ 2, Nat.mul_le_mul_right _ core_arithmetic_le_lem_4728, ?_⟩ (Nat.pos_of_ne_zero fun ideal_zmod_eventually_lem => core_arithmetic_eq_lem_20322 ?_) mvpolyPolyDef_950
    · rw [← sk ν ν m, (polynomial_rings_not_lem_24 ν).1 (convexMeasureDef_106 _ fun v _ => by rw [pow_succ', mul_assoc, matrix_linear_eq_lem_9940, mul_zero, zero_mulVec]), smul_dotProduct, matrix_linear_eq_lem_12614,
        smul_eq_mul] at core_arithmetic_le_lem_2850
      rw [← matrix_linear_eq_lem_13338] at core_arithmetic_eq_lem_9840
      push_cast; linear_combination (D.n.factorial : ℂ) ^ 2 * core_arithmetic_le_lem_2850 - (Fintype.card ι).factorial ^ 2 * l * core_arithmetic_eq_lem_9840
    · have q := linear_recurrence_eq_lem_500 u u1
      generalize matrix_linear_le_of_matrix_lem_2 D.L ℂ ν u = Y at q
      have witt_subspace_eq_lem_336 : matrix_linear_le_of_matrix_lem_2 D.L ℂ ν Y + Y = 0 := by_contra fun o => one_ne_zero (prop_fld_68 ideal_zmod_eventually_lem 1 _ o (by
        rw [mulVec_add, one_smul, add_comm]; exact congrArg _ q))
      exact by_contra fun o => neg_ne_zero.2 one_ne_zero (prop_fld_68 ideal_zmod_eventually_lem (-1) Y o (by
        rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_left witt_subspace_eq_lem_336))) (by positivity)

end PureShimura.MatrixLinearNs1270
