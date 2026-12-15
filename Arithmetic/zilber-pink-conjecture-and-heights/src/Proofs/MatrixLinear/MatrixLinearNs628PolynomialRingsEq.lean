import Proofs.MatrixLinear.MatrixLinearNs1270MatrixLinearEqPart7
import Proofs.LinearRecurrence.MatrixLinearNs1270Submodule50

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1270.MatrixLinearNs628
open Matrix PureShimura.L BinaryPolynomial
open scoped Kronecker
variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : PolynomialRingsNs280} {y : IsPolynomialRingsEqPred490 D.n ℝ} {U : MatrixLinearNs1520 D.n} {Γ : Subring ℚ}

def polynomial_rings_eq_lem_2610 {K : Type} (T : Matrix ι ι K) : ι × ι → K := fun p => T p.1 p.2
theorem matrix_eq_lem_264 {K : Type} [Field K] (A B T : Matrix ι ι K) : (A ⊗ₖ B) *ᵥ polynomial_rings_eq_lem_2610 T = polynomial_rings_eq_lem_2610 (A * T * Bᵀ) := funext fun p => by
  simp only [polynomial_rings_eq_lem_2610, mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, mul_apply, transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem matrix_eq_lem_2034 {K : Type} [Field K] (S T : Matrix ι ι K) : polynomial_rings_eq_lem_2610 Sᵀ ⬝ᵥ polynomial_rings_eq_lem_2610 T = (S * T).trace := by
  simp only [polynomial_rings_eq_lem_2610, dotProduct, Fintype.sum_prod_type, trace, diag_apply, mul_apply, transpose_apply]
  rw [Finset.sum_comm]
theorem matrix_mem_lem_90 {K : Type} [Field K] {S T : Matrix ι ι K} (h : polynomial_rings_eq_lem_2610 S = polynomial_rings_eq_lem_2610 T) : S = T := Matrix.ext fun a b => congrFun h (a, b)
theorem matrix_linear_mem_lem_698 {K : Type} [Field K] {Γ : Subring K} {c : K} {x : Matrix ι ι K} (a : c ∈ Γ) (h : x ∈ Γ.matrix) : c • x ∈ Γ.matrix :=
  fun i j => Γ.mul_mem a (h i j)
theorem core_arithmetic_mem_lem_602 {K : Type} [Field K] {Γ : Subring K} {x : Matrix ι ι K} {v : ι → K} (h : x ∈ Γ.matrix) (a : ∀ j, v j ∈ Γ) (j : ι) :
    (x *ᵥ v) j ∈ Γ := sum_mem fun k _ => Γ.mul_mem (h j k) (a k)
theorem matrix_linear_mem_lem_2706 (j k : ι) : (Pi.single j 1 : ι → ℚ) k ∈ Γ := by
  rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]

theorem idealSumDef {N : ℕ} (h : D.SchemesCurvesNs30 U N) (u : (N : ℚ)⁻¹ ∈ Γ) : ∃ p ∈ Γ.matrix, MatrixLinearNs342 U p (matrix_linear_mem_lem_2370 D.L ℚ)⁻¹ := by
  choose b p q using fun j => h.2 (Pi.single j 1)
  have n : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h.1.ne'
  let P : CoreArithmeticNs1920 D.n ℚ := of fun i j => (N : ℚ)⁻¹ * b j i
  have e : ∀ z, P *ᵥ z = ∑ j, z j • (N : ℚ)⁻¹ • submoduleDef_248 (b j) := fun z => funext fun i => by
    simp [P, mulVec, dotProduct, submoduleDef_248, mul_comm]
  have m : ∀ z, P *ᵥ z ∈ U := fun z => e z ▸ sum_mem fun j _ => U.smul_mem _ (U.smul_mem _ (p j))
  have a : ∀ x ∈ U, ∀ z, x ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ P *ᵥ z = x ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ z := fun x hx z => by
    rw [matrix_linear_eq_lem_2948, matrix_linear_eq_lem_2948 x, e, sum_dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := q j x hx
    rw [sub_dotProduct, sub_eq_zero, smul_dotProduct, show submoduleDef_248 (Pi.single j 1) = Pi.single j 1 from
      funext fun i => by by_cases e : i = j <;> simp [submoduleDef_248, e], single_dotProduct] at this
    rw [smul_dotProduct, smul_dotProduct, ← this]; simp [n]
  refine ⟨P, fun i j => Γ.mul_mem u (intCast_mem Γ _), m, fun x hx => sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero
    (det_ne_zero_lem_14 D.mem) (funext fun i => ?_)), a, mul_nonsing_inv _ (det_ne_zero_lem_14 D.mem).isUnit⟩
  have : Pi.single i 1 ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ P *ᵥ x = Pi.single i 1 ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ x := by
    rw [matrix_linear_eq_lem_2948, ← a _ (m x), matrix_linear_eq_lem_2948, a _ (m _), matrix_linear_eq_lem_2948, a _ hx, matrix_linear_eq_lem_2948]
  rw [single_dotProduct, single_dotProduct, one_mul, one_mul] at this
  rw [mulVec_sub, Pi.sub_apply, this, sub_self]; rfl

def artinGaloisDef_8 {K : Type} [Field K] (A B : Matrix ι ι K) : Matrix (ι × ι) (ι × ι) K := A ⊗ₖ 1 - 1 ⊗ₖ Bᵀ
theorem matrix_eq_lem_2878 {K : Type} [Field K] (A B T : Matrix ι ι K) : artinGaloisDef_8 A B *ᵥ polynomial_rings_eq_lem_2610 T = polynomial_rings_eq_lem_2610 (A * T - T * B) := by
  rw [artinGaloisDef_8, sub_mulVec, matrix_eq_lem_264, matrix_eq_lem_264]; simp; rfl
theorem matrix_eq_lem_2526 {K : Type} [Field K] {A B : Matrix (ι × ι) (ι × ι) K} (h : ∀ T, A *ᵥ polynomial_rings_eq_lem_2610 T = B *ᵥ polynomial_rings_eq_lem_2610 T) : A = B :=
  toLin'.injective (LinearMap.ext fun v => h (of fun a b => v (a, b)))
theorem matrix_eq_lem_2458 {K : Type} [Field K] (S T : Matrix ι ι K) : polynomial_rings_eq_lem_2610 S - polynomial_rings_eq_lem_2610 T = polynomial_rings_eq_lem_2610 (S - T) := rfl
theorem matrix_eq_lem_2298 {K : Type} [Field K] (A B : Matrix ι ι K) : (artinGaloisDef_8 A B)ᵀ = artinGaloisDef_8 Aᵀ Bᵀ := by
  rw [artinGaloisDef_8, artinGaloisDef_8, transpose_sub, ← kroneckerMap_transpose, ← kroneckerMap_transpose, transpose_one]

structure CoreArithmeticNs3162 (y : IsPolynomialRingsEqPred490 D.n ℝ) (U : MatrixLinearNs1520 D.n) (Γ : Subring ℚ) (ρ : IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] Matrix ι ι ℚ) : Prop where
  r : ∀ x ∈ U, ∀ z ∈ U, ρ (ad D.L ℚ x *ᵥ z) = ρ x * ρ z - ρ z * ρ x
  q : ∃ Q : Matrix ι ι ℝ, Q.PosDef ∧ ∀ x ∈ matrixLinearDef_666 U, (coreArithmeticDef_1672 ρ ℝ x)ᵀ * Q = -(Q * coreArithmeticDef_1672 ρ ℝ (matrixDef_210 D.L y *ᵥ x))
  m : ∀ x ∈ U, (∀ j, x j ∈ Γ) → ρ x ∈ Γ.matrix

theorem det_eq_lem_278 (fx : ∀ c : ℂ, (∀ σ : ℂ ≃+* ℂ, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3346 : F.PolynomialRingsNs1912) (t : D.CoreArithmeticNs236 U y)
    {N : ℕ} (h : D.SchemesCurvesNs30 U N) (u : (N : ℚ)⁻¹ ∈ Γ) (k : (matrix_linear_mem_lem_2370 D.L ℚ)⁻¹ ∈ Γ.matrix)
    (u' : ∀ a : ℕ, a ≤ mvpoly_poly_coeff_le_lem_92 D.n (Fintype.card (ι × ι)) → (a : ℚ)⁻¹ ∈ Γ) {ρ₁ ρ₂ : IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] Matrix ι ι ℚ}
    (r₁ : CoreArithmeticNs3162 y U Γ ρ₁) (r₂ : CoreArithmeticNs3162 y U Γ ρ₂) : ∃ π : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ, ∀ T, (T ∈ Γ.matrix → π T ∈ Γ.matrix) ∧
      (∀ x ∈ U, π T * ρ₁ x = ρ₂ x * π T) ∧ ∀ ψ, (∀ x ∈ U, ψ * ρ₂ x = ρ₁ x * ψ) → (ψ * π T).trace = (ψ * T).trace := by
  obtain ⟨p, p1, p2⟩ := idealSumDef h u
  obtain ⟨a, a1, a2⟩ := (core_arithmetic_le_lem_6338 D U y t.1).2.2.1
  obtain ⟨Q₁, witt_subspace_eq_lem_336, h_step_hyp_16214⟩ := r₁.q
  obtain ⟨Q₂, core_arithmetic_exists_lem_182, h_step_hyp_21878⟩ := r₂.q
  let X : IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] Matrix (ι × ι) (ι × ι) ℚ :=
    { toFun := fun x => artinGaloisDef_8 (ρ₂ x) (ρ₁ x)
      map_add' := fun x z => by simp only [artinGaloisDef_8, map_add, add_kronecker, kronecker_add, transpose_add]; abel
      map_smul' := fun c x => by
        simp only [artinGaloisDef_8, map_smul, smul_kronecker, kronecker_smul, transpose_smul, smul_sub, RingHom.id_apply] }
  have coreArithmeticDef_1180 : ∀ x, X x = artinGaloisDef_8 (ρ₂ x) (ρ₁ x) := fun _ => rfl
  have matrixLinearDef_1328 : ∀ x, coreArithmeticDef_1672 X ℝ x = artinGaloisDef_8 (coreArithmeticDef_1672 ρ₂ ℝ x) (coreArithmeticDef_1672 ρ₁ ℝ x) := fun x => by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [coreArithmeticDef_1672, Fintype.linearCombination_apply, Matrix.sum_apply, coreArithmeticDef_1180, artinGaloisDef_8, Matrix.smul_apply, map_apply,
      Matrix.sub_apply,
      kroneckerMap_apply, transpose_apply, one_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [mul_sub]
  have wittSubspaceDef_836 : ∀ x, (∀ j, x j ∈ Γ) → X (p *ᵥ x) ∈ Γ.matrix := fun x hx i j =>
    Γ.sub_mem (Γ.mul_mem (r₂.m _ (p2.m x) (core_arithmetic_mem_lem_602 p1 hx) _ _) (Γ.matrix.one_mem _ _))
      (Γ.mul_mem (Γ.matrix.one_mem _ _) (r₁.m _ (p2.m x) (core_arithmetic_mem_lem_602 p1 hx) _ _))
  obtain ⟨π, h_step_hyp_35446, h_eq_hyp_3556, h_step_hyp_45752⟩ := core_arithmetic_eq_lem_20328 (X := X) fx t ((val_fld_3346 D U y).2 t).2.1 a1 (fun x e => by
      have := matrix_linear_iff_lem_1038.1 a2 x e
      rw [matrix_eq_lem_1910, neg_eq_zero, matrix_linear_eq_lem_7996, sub_mulVec, sub_eq_zero] at this
      exact this.symm) p2 (fun x e z f => matrix_eq_lem_2526 fun T => by
      rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
      simp only [coreArithmeticDef_1180, matrix_eq_lem_2878, matrix_eq_lem_2458, r₁.r x e z f, r₂.r x e z f]
      congr 1; noncomm_ring) (core_arithmetic_exists_lem_182.kronecker witt_subspace_eq_lem_336.inv) (fun x e => matrix_eq_lem_2526 fun T => by
      have s : Q₁ᵀ = Q₁ := witt_subspace_eq_lem_336.1
      have i : IsUnit Q₁.det := witt_subspace_eq_lem_336.det_pos.ne'.isUnit
      have : Q₁⁻¹ * (coreArithmeticDef_1672 ρ₁ ℝ x)ᵀ = -(coreArithmeticDef_1672 ρ₁ ℝ (matrixDef_210 D.L y *ᵥ x) * Q₁⁻¹) := by
        rw [← mul_nonsing_inv_cancel_right _ (coreArithmeticDef_1672 ρ₁ ℝ x)ᵀ i, h_step_hyp_16214 x e, neg_mul, mul_neg, mul_assoc,
          nonsing_inv_mul_cancel_left _ _ i]
      rw [neg_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, matrixLinearDef_1328, matrixLinearDef_1328, matrix_eq_lem_2298, matrix_eq_lem_264, matrix_eq_lem_2878, matrix_eq_lem_2878, matrix_eq_lem_264, transpose_nonsing_inv, s,
        mul_assoc _ Q₁⁻¹, this, ← mul_assoc, ← mul_assoc, h_step_hyp_21878 x e]
      refine congrArg polynomial_rings_eq_lem_2610 (a₂ := -_) ?_
      noncomm_ring) Γ u' fun j => ⟨wittSubspaceDef_836 _ (matrix_linear_mem_lem_2706 j), wittSubspaceDef_836 _ (core_arithmetic_mem_lem_602 k (matrix_linear_mem_lem_2706 j))⟩
  refine ⟨{ toFun := fun T => of fun a b => (π *ᵥ polynomial_rings_eq_lem_2610 T) (a, b)
            map_add' := fun S T => matrix_mem_lem_90 (mulVec_add π (polynomial_rings_eq_lem_2610 S) (polynomial_rings_eq_lem_2610 T))
            map_smul' := fun c T => matrix_mem_lem_90 (mulVec_smul π c (polynomial_rings_eq_lem_2610 T)) }, fun T => ⟨fun m a b => core_arithmetic_mem_lem_602 h_step_hyp_35446 (fun j => m _ _) _,
    fun x e => (sub_eq_zero.1 (matrix_mem_lem_90 ((matrix_eq_lem_2878 _ _ _).symm.trans ?_))).symm, fun ψ e => ?_⟩⟩
  · exact (mulVec_mulVec (polynomial_rings_eq_lem_2610 T) (X x) π).trans (by rw [h_eq_hyp_3556 x e, zero_mulVec]; rfl)
  · refine (matrix_eq_lem_2034 ψ _).symm.trans (((dotProduct_mulVec _ π (polynomial_rings_eq_lem_2610 T)).trans ?_).trans (matrix_eq_lem_2034 ψ T))
    rw [h_step_hyp_45752 _ fun x f => by
      rw [← mulVec_transpose, coreArithmeticDef_1180, matrix_eq_lem_2298, matrix_eq_lem_2878, ← transpose_mul, ← transpose_mul, e x f, sub_self]; rfl]

theorem matrixDef_10 {ρ : IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] Matrix ι ι ℚ} {i : Matrix ι ι ℚ} (core_arithmetic_le_lem_4728 : i * i = -1) (core_arithmetic_le_lem_2850 : ∀ x ∈ U, i * ρ x = ρ x * i)
    (IsPolynomialRingsIffPred36 : i ∈ Γ.matrix) (u : ((2 : ℕ) : ℚ)⁻¹ ∈ Γ) {B : Subalgebra ℚ (Matrix ι ι ℚ)}
    (hB : B = Subalgebra.centralizer ℚ (insert i (ρ '' U))) (n : ∀ a ∈ B, (∀ c ∈ B, (a * c).trace = 0) → a = 0)
    {π : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ} (p : ∀ T, (T ∈ Γ.matrix → π T ∈ Γ.matrix) ∧
      (∀ x ∈ U, π T * ρ x = ρ x * π T) ∧ ∀ ψ, (∀ x ∈ U, ψ * ρ x = ρ x * ψ) → (ψ * π T).trace = (ψ * T).trace) :
    ∃ b b' : ι × ι → Matrix ι ι ℚ, LinearRecurrenceNs14 B.toSubmodule b b' ∧ ∀ j, b j ∈ Γ.matrix ∧ b' j ∈ Γ.matrix := by
  let E : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ := ((2 : ℕ) : ℚ)⁻¹ • (π - LinearMap.mulLeft ℚ i ∘ₗ LinearMap.mulRight ℚ i ∘ₗ π)
  have e0 : ∀ T, E T = ((2 : ℕ) : ℚ)⁻¹ • (π T - i * (π T * i)) := fun _ => rfl
  have e1 : ∀ T, E T ∈ B := fun T => B.smul_mem (x := π T - i * (π T * i)) (by
    rw [hB]
    rintro a (e | ⟨x, e, rfl⟩)
    · rw [e, mul_sub, sub_mul, ← mul_assoc, core_arithmetic_le_lem_4728, mul_assoc, mul_assoc, core_arithmetic_le_lem_4728]; noncomm_ring
    · rw [mul_sub, sub_mul, ← mul_assoc, ← core_arithmetic_le_lem_2850 x e, mul_assoc, mul_assoc, mul_assoc, core_arithmetic_le_lem_2850 x e, ← mul_assoc (π T),
        (p T).2.1 x e, mul_assoc]) _
  have matrix_linear_eq_lem_9940 : ∀ a ∈ B, ∀ T, (a * E T).trace = (a * T).trace := fun a o T => by
    rw [hB] at o
    have k := (p T).2.2 a fun x e => (o _ (.inr ⟨x, e, rfl⟩)).symm
    rw [e0, mul_smul_comm, trace_smul, mul_sub, trace_sub, ← mul_assoc, ← mul_assoc, trace_mul_comm _ i, ← mul_assoc,
      ← o i (.inl rfl), ← mul_assoc, core_arithmetic_le_lem_4728, neg_one_mul, neg_mul, trace_neg, k, smul_eq_mul]
    push_cast; ring
  have complexAnalyticDef_58 : ∀ a b, E (single a b 1) ∈ Γ.matrix := fun a b => by
    have k := (p (single a b 1)).1 fun s t => by
      rw [single_apply]; split_ifs; exacts [Γ.one_mem, Γ.zero_mem]
    exact matrix_linear_mem_lem_698 u (sub_mem k (mul_mem IsPolynomialRingsIffPred36 (mul_mem k IsPolynomialRingsIffPred36)))
  exact ⟨_, _, linear_recurrence_eq_of_submodule_matrix_lem (A := B.toSubmodule) E e1 (fun a o => sub_eq_zero.1 (n _ (sub_mem (e1 a) o) fun c k => by
    rw [trace_mul_comm, mul_sub, trace_sub, matrix_linear_eq_lem_9940 c k, sub_self])) matrix_linear_eq_lem_9940, fun j => ⟨complexAnalyticDef_58 _ _, complexAnalyticDef_58 _ _⟩⟩

theorem integrable_integral_eq_of_tendsto_lem {B : Subalgebra ℚ (Matrix ι ι ℚ)} {κ : Type} [Fintype κ] {b b' : κ → Matrix ι ι ℚ} (d : LinearRecurrenceNs14 B.toSubmodule b b')
    {w : Matrix ι ι ℚ} (complexAnalyticDef_38 : w ∈ B) (complexAnalyticDef_128 : ∀ a ∈ B, a * w = w * a) (complexAnalyticDef_66 : w * ∑ j, b j * b' j = 1) (γ₁ γ₂ : (Matrix ι ι ℚ)ˣ)
    (S φ : Matrix ι ι ℚ) (f : φ = ∑ j, γ₂.1 * b j * γ₂⁻¹.1 * S * (γ₁.1 * (b' j * w) * γ₁⁻¹.1)) :
    (∀ a ∈ B, φ * (γ₁.1 * a * γ₁⁻¹.1) = γ₂.1 * a * γ₂⁻¹.1 * φ) ∧
      (∀ ψ, (∀ a ∈ B, ψ * (γ₂.1 * a * γ₂⁻¹.1) = γ₁.1 * a * γ₁⁻¹.1 * ψ) → (ψ * φ).trace = (ψ * S).trace) ∧
      ∀ x₁ x₂, S * x₁ = x₂ * S → (∀ a ∈ B, γ₁.1 * a * γ₁⁻¹.1 * x₁ = x₁ * (γ₁.1 * a * γ₁⁻¹.1)) →
        (∀ a ∈ B, γ₂.1 * a * γ₂⁻¹.1 * x₂ = x₂ * (γ₂.1 * a * γ₂⁻¹.1)) → φ * x₁ = x₂ * φ := by
  have f' : φ = γ₂.1 * ((∑ j, b j * (γ₂⁻¹.1 * S * γ₁.1) * b' j) * w) * γ₁⁻¹.1 := by
    simp only [f, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  refine ⟨fun a o => ?_, fun ψ k => ?_, fun x₁ x₂ q c₁ c₂ => ?_⟩
  · have k := d.cen o (γ₂⁻¹.1 * S * γ₁.1)
    generalize ∑ j, b j * (γ₂⁻¹.1 * S * γ₁.1) * b' j = R at k f'
    simp only [f', mul_assoc, Units.inv_mul_cancel_left]
    rw [← mul_assoc a, k, ← mul_assoc w, ← complexAnalyticDef_128 a o]
    simp only [mul_assoc]
  · have s : ∀ a ∈ B, a * (γ₁⁻¹.1 * ψ * γ₂.1) = γ₁⁻¹.1 * ψ * γ₂.1 * a := fun a o => by
      have := congrArg (γ₁⁻¹.1 * · * γ₂.1) (k a o)
      simpa only [mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one] using this.symm
    have t := d.artin_galois_eq_lem_7748 (γ₂⁻¹.1 * S * γ₁.1) (w * (γ₁⁻¹.1 * ψ * γ₂.1)) fun a o => by
      rw [← mul_assoc, complexAnalyticDef_128 a o, mul_assoc, s a o, mul_assoc w]
    generalize ∑ j, b j * (γ₂⁻¹.1 * S * γ₁.1) * b' j = R at t f'
    calc _ = (ψ * γ₂.1 * (R * (w * γ₁⁻¹.1))).trace := by simp only [f', mul_assoc]
      _ = (R * (w * (γ₁⁻¹.1 * ψ * γ₂.1))).trace := by rw [trace_mul_comm]; simp only [mul_assoc]
      _ = (γ₂⁻¹.1 * (S * ψ * γ₂.1)).trace := by
        rw [t, s w complexAnalyticDef_38, mul_assoc _ w, complexAnalyticDef_66, mul_one]; simp only [mul_assoc, Units.mul_inv_cancel_left]
      _ = _ := by rw [trace_mul_comm, Units.mul_inv_cancel_right, trace_mul_comm]
  · rw [f, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, c₁ _ (mul_mem (d.m' j).2 complexAnalyticDef_38), ← mul_assoc, mul_assoc _ S, q, ← mul_assoc _ x₂, c₂ _ (d.m' j).1]
    simp only [mul_assoc]

abbrev PolynomialRingsNs1146 (l : ℕ) [Fact l.Prime] : Subring ℚ := (PadicInt.subring l).comap (Rat.castHom ℚ_[l])
theorem matrix_prime_norm_le_lem {l : ℕ} [Fact l.Prime] {a : ℕ} (h : ¬l ∣ a) : (a : ℚ)⁻¹ ∈ PolynomialRingsNs1146 l := by
  show ‖(((a : ℚ)⁻¹ : ℚ) : ℚ_[l])‖ ≤ 1
  rw [Rat.cast_inv, Rat.cast_natCast, norm_inv, Padic.norm_natCast_eq_one_iff.2
    ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 h), inv_one]
theorem matrix_eq_lem_1448 (k : Matrix ι ι ℚ) (u : ∀ a ≤ ∑ p : ι × ι, (k p.1 p.2).den, (a : ℚ)⁻¹ ∈ Γ) : k ∈ Γ.matrix := fun a b => by
  rw [← Rat.num_div_den (k a b), div_eq_mul_inv]
  exact Γ.mul_mem (intCast_mem _ _) (u _ (Finset.single_le_sum (f := fun p : ι × ι => (k p.1 p.2).den)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (a, b))))

end PureShimura.MatrixLinearNs1270.MatrixLinearNs628
